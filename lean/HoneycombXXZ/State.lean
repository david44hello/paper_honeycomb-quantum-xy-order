-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.Embed
public import HoneycombXXZ.Lattice

/-!
# Local observables of the infinite lattice, states, and periodic-limit ground states

`LocalAlgebra` is the star algebra of all local observables: the union (direct limit) of the
matrix algebras `Op X` over the finite sets `X` of sites. A `State` is a positive normalized linear
functional on it. Such a functional has norm one, so it is the same as a state of the quasi-local
C*-algebra, the norm completion of `LocalAlgebra`.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology

noncomputable section

namespace HoneycombXXZ

namespace LocalAlgebra

end LocalAlgebra

open LocalAlgebra

end HoneycombXXZ
