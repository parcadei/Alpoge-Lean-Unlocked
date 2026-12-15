import P.IntegralConjugateFamily_M50007
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_1.indexed_field_extension_principle
open NumberField Module CountingFields_1

def algebraic_closure_embedding : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift

def exists_algebraically_closed_lift (K : Subfields_1) : K.1 →+* ℂ := algebraic_closure_embedding.toRingHom.comp K.1.val.toRingHom

theorem field_eq_adjoin_generators (K : Subfields_1) {ι : Type} (α : ι → K.1)
    (h : IntermediateField.adjoin ℚ (Set.range α) = ⊤) :
    K.1 = IntermediateField.adjoin ℚ (Set.range fun i => (α i : AlgebraicClosure ℚ)) := by
  calc K.1 = IntermediateField.lift (⊤ : IntermediateField ℚ K.1) :=
        (IntermediateField.lift_top (K := K.1)).symm
    _ = IntermediateField.lift (IntermediateField.adjoin ℚ (Set.range α)) := by rw [h]
    _ = IntermediateField.adjoin ℚ (Subtype.val '' Set.range α) :=
        IntermediateField.lift_adjoin (K := K.1) (S := Set.range α)
    _ = _ := by rw [← Set.range_comp]; rfl

theorem at_most_of_finset_card_le {S : Set Subfields_1} {B : ℝ}
    (h : ∀ t : Finset Subfields_1, ↑t ⊆ S → (t.card : ℝ) ≤ B) :
    AtMost_1 S B := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊B⌋₊ + 1)
    have h1 := h t ht
    rw [hcard] at h1
    have h2 : (0 : ℝ) ≤ B := le_trans (Nat.cast_nonneg _) h1
    have h3 := Nat.lt_floor_add_one B
    push_cast at h1
    linarith
  refine ⟨hfin, ?_⟩
  have := h hfin.toFinset (by simp)
  rwa [Set.ncard_eq_toFinset_card S hfin]

theorem one_le_abs_discr_1 (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := discr_ne_zero K
  have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs h
  exact_mod_cast this

end ExplicitBounds_1.NumberFieldIdeals_1.indexed_field_extension_principle
