#!/bin/bash
# Adapted from Terminal-Bench-Science (Apache-2.0), task gen-turan-paths, commit 48c413d. See NOTICE.
set -euo pipefail

# Install the reference proof over the submission stub and rebuild.
# Only the single submission module recompiles; Mathlib is already baked in.
cp /solution/Submission.lean /root/project/RadialOpf/Submission.lean

cd /root/project
lake build
