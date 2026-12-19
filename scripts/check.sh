#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Resolve the pinned dependencies before scanning their imports.
lake env true
mapfile -t roots < <(
  awk '/^(public )?import Mathlib[.]/ {print $NF}' \
    LeanOptML/*.lean .lake/packages/LeanOCO/LeanOCO/*.lean \
    .lake/packages/LeanOCO/LeanOCO/Chapter*/*.lean \
    .lake/packages/LeanOptimization/LeanOptimization/*/*.lean | sort -u
)
lake exe cache get "${roots[@]}" \
  Mathlib.Analysis.InnerProductSpace.Continuous \
  Mathlib.Analysis.InnerProductSpace.Projection.Minimal \
  Mathlib.Analysis.Calculus.LocalExtr.Basic \
  Mathlib.Analysis.Convex.Basic Mathlib.Analysis.Convex.Strong \
  Mathlib.Tactic.Abel Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.NormNum \
  Mathlib.Tactic.GCongr \
  Mathlib.Analysis.Calculus.Deriv.Comp \
  Mathlib.Analysis.Calculus.Deriv.MeanValue \
  Mathlib.Analysis.Calculus.Deriv.Pow \
  Mathlib.Analysis.Calculus.FDeriv.Add \
  Mathlib.Analysis.Calculus.FDeriv.Basic \
  Mathlib.Analysis.Calculus.Gradient.Basic \
  Mathlib.Analysis.Convex.Deriv \
  Mathlib.Analysis.Convex.Function \
  Mathlib.Analysis.Convex.Slope \
  Mathlib.Analysis.InnerProductSpace.Basic \
  Mathlib.Analysis.InnerProductSpace.Calculus \
  Mathlib.Analysis.SpecialFunctions.Pow.Real \
  Mathlib.Order.ConditionallyCompleteLattice.Basic \
  Mathlib.Topology.EMetricSpace.Lipschitz \
  Mathlib.Topology.MetricSpace.HausdorffDistance
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v LeanOptML
