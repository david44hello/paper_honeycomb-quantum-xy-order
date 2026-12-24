-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.Operators

/-!
# The honeycomb lattice, its finite pieces and tori, and the XXZ Hamiltonian

A site is a pair of a unit cell and a sublattice (`false = A`, `true = B`). The cells form an
additive group `G`: `ℤ × ℤ` for the infinite lattice, a finite quotient of it for a periodic
domain. The site `A(c)` is bonded to `B(c)`, `B(c - (1,0))` and `B(c - (0,1))`.
-/

@[expose] public section

open scoped Matrix
open Filter Topology

noncomputable section

namespace HoneycombXXZ

section Bonds

variable {V : Type*} [Fintype V] [DecidableEq V]

end Bonds

/-- The Hamiltonian `H_Δ(h)` on the periodic honeycomb lattice with finite cell group `G`, where
`π` maps the cells of the infinite lattice to `G`. -/
def torusHamiltonian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (π : Cell →+ G) (Δ : ℝ) (a : Comp) (h : SiteOf G → ℝ) : Op (SiteOf G) :=
  ∑ c : G, ∑ α : Fin 3, fieldBondTerm Δ a h (c, false) (c + π (step α), true)

namespace PeriodicDomain

variable (D : PeriodicDomain)

end PeriodicDomain

end HoneycombXXZ
