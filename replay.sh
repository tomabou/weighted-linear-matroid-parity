#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c sources.sha256
lake --rehash build
lake env bash -euc '
  while IFS= read -r module; do
    leanchecker -v "$module"
  done < modules.txt
'
