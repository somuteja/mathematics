#!/bin/sh
set -eu
lake build -q
lake env lean Audit.lean
lake env leanchecker -v ShiftedPrimes
