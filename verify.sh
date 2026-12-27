#!/bin/sh
# On a fresh checkout, run "lake exe cache get" first.
set -eu
cd "$(dirname "$0")"
lake env lean --version
lake build
python3 -I audit.py
python3 -I check_examples.py
python3 -I check_fixed.py
python3 -I check_folded.py
python3 -I check_menus.py
python3 -I check_solver.py
