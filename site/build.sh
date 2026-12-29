#!/bin/sh
# Builds the whole site into _site/: the Verso pages, then the two papers from ../docs with pandoc.
set -eu
cd "$(dirname "$0")"
lake build
rm -rf _site
lake exe row-site --output _site

nav=$(grep -o '<nav class="top".*</nav>' _site/papers/index.html | sed 's|href="|href="../../|g')
paper() { # source in docs/, name of the page
  mkdir -p "_site/papers/$2"
  pandoc -f gfm -t html5 --wrap=preserve --no-highlight \
    --template papers/template.html --lua-filter papers/paper.lua \
    -V nav="$nav" -V source="$1" -o "_site/papers/$2/index.html" "../docs/$1"
}
paper paper.md rows
paper inference-paper.md inference
