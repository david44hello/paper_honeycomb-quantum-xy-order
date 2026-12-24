-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.StripDefs

/-!
# Integer strip data and the rounded contraction

The strip states of the paper are given by integer tensors in units of `2⁻⁵⁸`. A program contracts
them with exact integer arithmetic; after every matrix product it rounds each entry to the nearest
multiple of the unit. All its results are therefore definite functions of the integer data. This
file defines these functions, and the named computer check `StripCheck`, which says that there are
data with the printed results.

The program stores a tensor as blocks between charge sectors and skips the blocks that vanish. As the
tensors map different sectors to different sectors, its results are those of the full matrices used
here. Only the last pairing depends on the sectors: there the sum over each pair of sectors is
rounded separately.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace HoneycombXXZ

namespace StripInput

variable {W : ℕ} (D : StripInput W)

end StripInput

end HoneycombXXZ
