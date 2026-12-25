#!/bin/sh
# OCaml and make from nix, without installing anything.
exec nix --extra-experimental-features 'nix-command flakes' shell nixpkgs#ocaml nixpkgs#gnumake -c "$@"
