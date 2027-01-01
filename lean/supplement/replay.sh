#!/bin/sh
# Replay against an existing mathlib build without invoking Lake or elan.
set -eu
cd "$(dirname "$0")"
packages=${1:-.lake/packages}
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
if [ ! -x "$lean" ] || [ ! -r "$packages/mathlib/.lake/build/lib/lean/Mathlib/Basic/Real/Basic.olean" ]; then
  echo "Expected Lean 4.37.1 and built mathlib packages. See README.md." >&2
  exit 1
fi
build=$(mktemp -d ./.replay.XXXXXXXX)
cleanup() {
  for output in "$build"/*; do
    if [ -f "$output" ]; then rm "$output"; fi
  done
  rmdir "$build"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
LEAN_PATH="$PWD/${build#./}"
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH
version=$(nice -n 10 "$lean" --version)
printf '%s\n' "$version"
case "$version" in
  "Lean (version 4.37.1,"*) ;;
  *) echo "Expected Lean 4.37.1" >&2; exit 1 ;;
esac
for module in Paths Hosts Propagation Reading DoubleStars Centres Size Criterion Trees; do
  printf '\nChecking %s.lean\n' "$module"
  nice -n 10 "$lean" -j1 -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
