#!/bin/sh
# Re-run every certification for mo-122801 (exact rational arithmetic; Python 3 standard library only,
# numpy used only to pick a starting guess that is then verified exactly).
cd "$(dirname "$0")"
python3 f1_f2_exact.py && python3 f3_clearance_exact.py
echo "--- non-rigorous float sanity check ---"
python3 sanity_sim_float.py 1e-3
