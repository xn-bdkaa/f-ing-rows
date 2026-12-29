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
          <title>{ (← param (α := String) "title") } — F-ing Rows</title>
          {← builtinHeader }
          <link rel="stylesheet" href="static/style.css"/>
        </head>
        <body>
          <header class="site-header">
            <div class="inner">
              <a class="brand" href=".">F-ing Rows</a>
              { ← topNav }
            </div>
          </header>
          <main class="inner">
            { (← param "content") }
          </main>
          <footer class="inner site-footer">
            Built with Verso from Lean sources.
          </footer>
        </body>
      </html>
    }
  }

def rowSite : Site := site RowSite.Front /
  static "static" ← "static"
  static "idea" ← "redirect/idea"
  static "examples" ← "redirect/examples"
  static "goals" ← "redirect/goals"
  static "roadmap" ← "redirect/roadmap"
  "tour" RowSite.Tour
  "semantics" RowSite.Semantics
  "results" RowSite.Results
  "inference" RowSite.Inference
  "papers" RowSite.Papers
  "related" RowSite.Related

def main (options : List String) : IO UInt32 :=
  blogMain theme rowSite (options := options)
