-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.GNS

/-!
# Momentum space: Bloch matrices, the joint spectral measure, static structure and caps

Momenta are pairs `k = (k₁, k₂)` in the Brillouin zone `(-π, π]²` with the normalized measure
`dk₁ dk₂ / (2π)²`. A matrix-valued measure is given as a finite positive measure `ν` together with
a density `D` whose values are positive semidefinite matrices.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

end HoneycombXXZ
