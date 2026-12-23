import VersoBlog
open Verso Genre Blog
open Verso.Output Html

/-! Collapsible blocks: a line that says it all, and the details behind it. -/

/-- `:::more "title"`: details for those who want them. -/
block_component +directive more (title : String) where
  toHtml _id _json _goI goB contents := do
    pure {{ <details class="more"><summary>{{title}}</summary>{{← contents.mapM goB}}</details> }}

/-- `:::claim "status" "claim"`: one result, its status, and its limits and theorems. -/
block_component +directive claim (status : String) (title : String) where
  toHtml _id _json _goI goB contents := do
    let kind := if status == "proved" then "yes" else if status == "open" then "no" else "part"
    pure {{ <details class="claim"><summary><span class={{"status " ++ kind}}>{{status}}</span>" "{{title}}</summary>{{← contents.mapM goB}}</details> }}
