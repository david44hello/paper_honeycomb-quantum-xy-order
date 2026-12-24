-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions

/-!
# Spin operators of a spin-1/2 system on an arbitrary set of sites

* `Op V` : operators of the spin-1/2 system with sites `V` (matrices indexed by the configurations
  `V → Bool`, where `false` is the state `|0⟩` with `σᶻ = 1`).
* `embed f A` : the operator `A` of the system `W` acting on the sites `f w` of the system `V`,
  tensored with the identity on all other sites.
* `spin a u` : the spin operator `Sᵃ = σᵃ / 2` at the site `u`.
* `groundEnergy M` : the smallest value of `⟨v, M v⟩` over unit vectors `v`.
* `IsGroundProjection M P` : `P` is the orthogonal projection onto the ground-state space of `M`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate
open Matrix

noncomputable section

namespace HoneycombXXZ

end HoneycombXXZ
