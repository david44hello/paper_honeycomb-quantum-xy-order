-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.Operators

/-!
# Embeddings of spin systems are homomorphisms of star algebras
-/

@[expose] public section

open scoped Matrix
open Matrix

noncomputable section

namespace HoneycombXXZ

variable {U V W : Type*}

section Basic

theorem embed_injective {f : W → V} (hf : Function.Injective f) :
    Function.Injective (embed f : Op W → Op V) := by
  classical
  intro A B hAB
  ext s t
  have key : ∀ C : Op W, embed f C (Function.extend f s fun _ => false)
      (Function.extend f t fun _ => false) = C s t := by
    intro C
    rw [embed_apply_of f C]
    · rw [Function.extend_comp hf, Function.extend_comp hf]
    · intro v hv
      rw [Function.extend_apply' _ _ _ (by simpa using hv),
        Function.extend_apply' _ _ _ (by simpa using hv)]
  rw [← key A, ← key B, hAB]

end Basic

section Mul

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

@[simp] theorem embedHom_apply (f : W ↪ V) (A : Op W) : embedHom f A = embed f A := rfl

end Mul

theorem embed_spin {f : V → U} (hf : Function.Injective f) (a : Axis) (v : V) :
    embed f (spin a v) = spin a (f v) :=
  embed_embed hf (fun _ : Unit => v) _

end HoneycombXXZ
