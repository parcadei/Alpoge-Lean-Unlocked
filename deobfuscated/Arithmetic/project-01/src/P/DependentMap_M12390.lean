import Mathlib
set_option autoImplicit false

namespace ProjectiveVarieties_1.B.obs_100
open Set AlgebraicIndependent
variable {A L L' : Type} [Field A] [Field L] [Field L'] {S S' : Set L} {y : L}

abbrev is_dependent_over_set (S : Set L) (y : L) : Prop := IsAlgebraic (Subring.closure S) y
theorem dependent_of_mem_1 (h : y ∈ S) : is_dependent_over_set S y := isAlgebraic_algebraMap (⟨y, Subring.subset_closure h⟩ : Subring.closure S)
theorem dependent_map (f : L →+* L') (h : is_dependent_over_set S y) : is_dependent_over_set (f '' S) (f y) :=
  h.ringHom_of_comp_eq (f.restrict (Subring.closure S) (Subring.closure (f '' S)) fun x m => (RingHom.map_closure f S).le ⟨x, m, rfl⟩) f
    (fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))) rfl
theorem dependent_range_iff_algebraic [Algebra A L] : is_dependent_over_set (range (algebraMap A L)) y ↔ IsAlgebraic A y := by
  rw [is_dependent_over_set, ← RingHom.coe_range, Subring.closure_eq]
  exact isAlgebraic_ringHom_iff_of_comp_eq (RingEquiv.ofBijective (algebraMap A L).rangeRestrict
    ⟨(algebraMap A L).rangeRestrict.injective, RingHom.rangeRestrict_surjective _⟩) (RingHom.id L) Function.injective_id rfl
theorem dependent_over_transcendence_basis [Algebra A L] {ι : Type} {t : ι → L} (h : IsTranscendenceBasis A t) (y : L) : is_dependent_over_set (range (algebraMap A L) ∪ range t) y := by
  rw [is_dependent_over_set, ← Algebra.adjoin_eq_ring_closure]
  exact h.isAlgebraic.isAlgebraic y
theorem top {Ω ι : Type} [Field Ω] [Algebra A L] [Algebra Ω L'] {φ : A →+* Ω} {j : L →+* L'} (h : ∀ c, j (algebraMap A L c) = algebraMap Ω L' (φ c))
    (t : IntermediateField.adjoin Ω (range j) = ⊤) {g : ι → L} (hg : IntermediateField.adjoin A (range g) = ⊤) : IntermediateField.adjoin Ω (range (j ∘ g)) = ⊤ :=
  top_unique (t.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun r => (IntermediateField.adjoin_le_iff
    (T := ((IntermediateField.adjoin Ω (range (j ∘ g))).toSubfield.comap j).toIntermediateField fun c =>
      Subfield.mem_comap.2 (by rw [h]; exact IntermediateField.algebraMap_mem _ _))).2
    (range_subset_iff.2 fun l => IntermediateField.subset_adjoin Ω (range (j ∘ g)) ⟨l, rfl⟩) (hg.ge (IntermediateField.mem_top (x := r))))))

variable [CharZero L]
theorem is_algebraic_union_iff_dependent : is_dependent_over_set S y ↔ y ∈ (matroid ℤ L).closure S := by
  rw [matroid_closure_eq, Algebra.adjoin_int]
  rfl
theorem is_dependent_over_set.trans (h : is_dependent_over_set S y) (h' : ∀ s ∈ S, is_dependent_over_set S' s) : is_dependent_over_set S' y :=
  is_algebraic_union_iff_dependent.2 (Matroid.closure_subset_closure_of_subset_closure (fun s m => is_algebraic_union_iff_dependent.1 (h' s m)) (is_algebraic_union_iff_dependent.1 h))
theorem dependent_over_algebraic_closure_basis [Algebra (AlgebraicClosure ℚ) L] {ι : Type} {t : ι → L} (h : IsTranscendenceBasis (AlgebraicClosure ℚ) t) (y : L) : is_dependent_over_set (range t) y :=
  (dependent_over_transcendence_basis h y).trans (by
    rintro _ (⟨c, rfl⟩ | m)
    · exact ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic c)).ringHom_of_comp_eq (Int.castRingHom _)
        (algebraMap (AlgebraicClosure ℚ) L) Int.cast_injective (RingHom.ext_int _ _)
    · exact dependent_of_mem_1 m)
end ProjectiveVarieties_1.B.obs_100
