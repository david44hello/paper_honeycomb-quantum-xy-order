-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.State

/-!
# The GNS representation of a state, its Hamiltonian, and spectral measures

* `GNS ω` : the Hilbert space completion of the local observables for `⟨A, B⟩ = ω(A* B)`.
* `gnsVector ω A` : the vector `A Ω`.
* `gnsHamiltonian ω Δ` : the closure of the operator `A Ω ↦ [H_Δ, A] Ω` on local observables.
* `IsSpectralMeasure T ψ μ` : `μ` is the spectral measure of the operator `T` at the vector `ψ`,
  characterized by the resolvent: `⟨ψ, (T - z)⁻¹ ψ⟩ = ∫ (E - z)⁻¹ dμ(E)` for all non-real `z`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

namespace PreGNS

variable (ω : State)

end PreGNS

end HoneycombXXZ
