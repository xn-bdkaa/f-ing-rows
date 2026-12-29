-- Turns a paper from docs/ into a web page: ids for sections, theorems and figures, links to
-- them from the text, a table of contents, and absolute links to other files in docs/.
local repo = "https://github.com/xn-bdkaa/f-ing-rows/blob/main/docs/"
local ids = {}
local text = pandoc.utils.stringify
local kinds = { Theorem = true, Lemma = true, Corollary = true, Proposition = true,
                Figure = true, Appendix = true }

-- "Theorem 5.2 (sealing)." -> "theorem-5.2"
local function label(s)
  local kind, num = s:match("^(%a+) ([%dA-Z][%d.]*)")
  if kind and kinds[kind] then return (kind .. "-" .. num:gsub("%.$", "")):lower() end
end

local function heading(h)
  local s = text(h)
  local num = s:match("^([%dA-Z][%d.]*%d)%.? ") or s:match("^(%d+)%. ")
  h.identifier = label(s) or (num and "s" .. num:lower()) or h.identifier
  ids[h.identifier] = true
  return h
end

local function para(p)
  local first = p.content[1]
  if first and (first.t == "Strong" or first.t == "Emph") then
    local id = label(text(first))
    if id and not ids[id] then
      ids[id] = true
      return pandoc.Div({ p }, pandoc.Attr(id, { id:match("^figure") and "caption" or "thm" }))
    end
  end
end

local function link(s, id) return pandoc.Link(s, "#" .. id) end

local function inlines(xs)
  local out, i = pandoc.List(), 1
  while i <= #xs do
    local x, prev = xs[i], xs[i - 2]
    local done = false
    if x.t == "Str" then
      local pre, num, post = x.text:match("^(.-)§([%dA-Z][%d.]*)(.*)$")
      if num then
        if num:sub(-1) == "." then num, post = num:sub(1, -2), "." .. post end
        -- "[Rossberg 2018, §7.2]" is a section of another paper
        local foreign = prev and prev.t == "Str" and prev.text:match("%d%d%d%d%a?,$")
        if ids["s" .. num:lower()] and not foreign then
          if pre ~= "" then out:insert(pandoc.Str(pre)) end
          out:insert(link("§" .. num, "s" .. num:lower()))
          if post ~= "" then out:insert(pandoc.Str(post)) end
          done = true
        end
      else
        local p, kind = x.text:match("^(%(?)(%a+)$")
        local y = xs[i + 2]
        if kind and kinds[kind] and y and y.t == "Str" and xs[i + 1].t ~= "Str" then
          local n, rest = y.text:match("^([%dA-Z][%d.]*)(.*)$")
          if n and n:sub(-1) == "." then n, rest = n:sub(1, -2), "." .. rest end
          local id = n and (kind .. "-" .. n):lower()
          if id and ids[id] then
            if p ~= "" then out:insert(pandoc.Str(p)) end
            out:insert(link(kind .. " " .. n, id))
            if rest ~= "" then out:insert(pandoc.Str(rest)) end
            i, done = i + 2, true
          end
        end
      end
    end
    if not done then out:insert(x) end
    i = i + 1
  end
  return out
end

local function contents(doc)
  local items = {}
  for _, b in ipairs(doc.blocks) do
    if b.t == "Header" and b.level == 2 then
      items[#items + 1] = { pandoc.Plain { pandoc.Link(b.content, "#" .. b.identifier) } }
    end
  end
  return pandoc.Div({ pandoc.RawBlock("html", '<details class="more"><summary>Contents</summary>'),
    pandoc.BulletList(items), pandoc.RawBlock("html", "</details>") }, pandoc.Attr("", { "toc" }))
end

function Pandoc(doc)
  local title = text(doc.blocks[1])
  doc.meta.pagetitle = title
  doc = doc:walk { Header = heading }
  doc = doc:walk { Para = para }
  doc = doc:walk { traverse = "topdown",
    -- not in headings, nor in the label of a theorem or figure itself
    Header = function(h) return h, false end,
    Strong = function(s) return s, false end,
    Link = function(l) return l, false end, -- else the links made here are walked again, forever
    Inlines = inlines }
  doc = doc:walk {
    Link = function(l)
      if l.target:match("^[%w-]+%.md$") then l.target = repo .. l.target; return l end
    end,
    Table = function(t) return pandoc.Div({ t }, pandoc.Attr("", { "table" })) end }
  doc.blocks:insert(3, contents(doc))
  return doc
end
