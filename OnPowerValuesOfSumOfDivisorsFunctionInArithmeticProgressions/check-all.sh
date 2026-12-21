#!/bin/sh
# Invoke Lake from each project so that Elan reads the appropriate lean-toolchain.
set -eu
cd "$(dirname "$0")"
./verify.sh
(cd ShiftedPrimes && ./verify.sh)
