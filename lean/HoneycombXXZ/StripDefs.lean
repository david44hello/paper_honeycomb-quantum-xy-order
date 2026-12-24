-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.State

/-!
# Brick-wall strips, preparation channels, and the reference energies of Theorem 5.1

The honeycomb lattice is drawn as a brick wall: sites `(x, Y) ∈ ℤ × ℤ`, horizontal bonds from
`(x, Y)` to `(x + 1, Y)`, and vertical bonds from `(x, Y)` to `(x, Y + 1)` for even `x + Y`. The
strip number `s` consists of the rows `s W ≤ Y < (s + 1) W`. Inside a strip the sites are ordered
column by column, so the site in column `x` and row `y` of the strip has the position `W x + y`.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace StripData

variable {W : ℕ} (S : StripData W)

end StripData

namespace StripData

variable {W : ℕ} (S : StripData W)

end StripData

end HoneycombXXZ
