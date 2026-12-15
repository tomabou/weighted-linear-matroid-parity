#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--fresh|--all) ;;
  *) echo "usage: bash replay.sh [--fresh|--all]" >&2; exit 2 ;;
esac
sha256sum --quiet -c sources.sha256
lake --rehash build
lake env lean -R Lean -j1 -DwarningAsError=true Lean/WordCPUMain.lean
lake env leanchecker -v WordCPUMain
if [[ "${1:-}" == "--fresh" ]]; then
  lake env leanchecker -v --fresh WordCPUMain
elif [[ "${1:-}" == "--all" ]]; then
  lake env bash -euc '
    while IFS= read -r module; do
      leanchecker -v "$module"
    done < modules.txt
  '
fi
