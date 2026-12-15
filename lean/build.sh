#!/bin/sh
set -eu
cd "$(dirname "$0")"
LOCKDIR="/tmp/math-sprint-lean-build.lock"
while ! mkdir "$LOCKDIR" 2>/dev/null; do sleep 5; done
trap 'rmdir "$LOCKDIR" 2>/dev/null || true' EXIT
{
  printf '$ lean --version\n'
  lean --version
  printf '$ lake build\n'
  lake build
  printf '$ lake env lean Audit.lean\n'
  lake env lean Audit.lean
} > build.log 2>&1
rmdir "$LOCKDIR" 2>/dev/null || true
trap - EXIT
cat build.log
