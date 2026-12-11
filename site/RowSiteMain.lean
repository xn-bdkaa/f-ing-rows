import VersoBlog
import RowSite

open Verso Genre Blog Site Syntax
open Lean (Html)

open Output Html Template Theme in
def theme : Theme := { Theme.default with
  primaryTemplate := do
    return html%{
      <html lang="en">
        <head>
          <meta charset="utf-8"/>
          <meta name="viewport" content="width=device-width, initial-scale=1"/>
          <meta name="color-scheme" content="light dark"/>
          <title>{ (← param (α := String) "title") } — Row Modules</title>
          {← builtinHeader }
          <link rel="stylesheet" href="static/style.css"/>
        </head>
        <body>
          <header class="site-header">
            <div class="inner">
              <a class="brand" href=".">"Row Modules"</a>
              { ← topNav }
            </div>
          </header>
          <main class="inner">
            { (← param "content") }
          </main>
          <footer class="inner site-footer">
            "Built with Verso from Lean sources."
          </footer>
        </body>
      </html>
    }
  }

def rowSite : Site := site RowSite.Front /
  static "static" ← "static"
  "idea" RowSite.Idea
  "goals" RowSite.Goals
  "results" RowSite.Results
  "roadmap" RowSite.Roadmap
  "related" RowSite.Related

def main (options : List String) : IO UInt32 :=
  blogMain theme rowSite (options := options)
