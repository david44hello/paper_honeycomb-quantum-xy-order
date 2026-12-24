-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.State

/-!
# Finite-depth circuits on the honeycomb lattice

A circuit is a list of layers. Each layer has a colour, which pairs the sites of the lattice, and a
rational number `q`; on every pair it applies the real orthogonal gate that rotates in the plane of
`|00⟩, |11⟩` with cosine `(1 - q²)/(1 + q²)` and sine `2 q/(1 + q²)` and fixes `|01⟩, |10⟩`. The
circuit acts on the product state `|00…0⟩`.
-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace HoneycombXXZ

end HoneycombXXZ
