# Project website

A static site built with [Verso](https://github.com/leanprover/verso) (blog genre). Sources:
`RowSite/*.lean` (one file per page), `RowSiteMain.lean` (layout, theme, page tree),
`static/style.css`. `RowSite/Blocks.lean` defines the collapsible blocks `:::more` and `:::claim`;
`redirect/` holds stubs for pages that moved. The generated HTML is committed in `_site/` and published by
`.github/workflows/pages.yml` (Pages source: GitHub Actions).

Rebuild after editing a page, then commit `_site/` along with the sources:

    export PATH=/home/evgenii/Code/lean-projects/lean4/build/release/stage1/bin:$PATH
    cd site
    ./build.sh

`build.sh` also turns the papers, `docs/paper.md` and `docs/inference-paper.md`, into `_site/papers/rows/` and
`_site/papers/inference/`, with pandoc and the template and filter in `papers/`. So rebuild after editing a paper, too.

Verso is pinned in `lakefile.toml`; it builds with the local Lean 4.38.0-pre even though its
`lean-toolchain` names v4.37.0-rc2 (no elan here, so that file is not used).
