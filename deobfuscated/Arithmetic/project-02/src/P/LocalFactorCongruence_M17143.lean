import P.LocalFieldTower_M54111
import P.ModelLiftingPrinciples_M47711

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1
open w_arith.dyadic_derivation_condition.FinitePlaces_1

namespace w_arith.ValuedFieldExtensions_1

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ProjectiveImageCriterion L K} {F : Type} [Field F] [Algebra F L]

theorem coordinate_mem_projective_field (X : ProjectiveImageCriterion L K) (F : Type) [Field F] [Algebra F L] (i : Fin (X.M + 1)) :
    X.x i ∈ projective_image_subfield X F :=
  Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

theorem algebra_map_mem_field (X : ProjectiveImageCriterion L K) (F : Type) [Field F] [Algebra F L] (c : F) :
    algebraMap L K (algebraMap F L c) ∈ projective_image_subfield X F :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

theorem projective_image_specialization_condition.transfer_of_surjective_reindexing {s : FieldValuedPoint K F} {y : Fin (X.M + 1) → F} (hc : projective_image_specialization_condition X s.A s.φ y)
    {G H : MvPolynomial (Fin (X.M + 1)) L} {e : ℕ} (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (h_mem_1209 : aeval (algebraMap F L ∘ y) H ≠ 0) (hm : aeval X.x G / aeval X.x H ∈ projective_image_subfield X F) {c : F}
    (h_le_1258 : algebraMap F L c = aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H) :
    aeval X.x G / aeval X.x H ∈ s.A ∧ s.val (aeval X.x G / aeval X.x H) = c := by
  obtain ⟨h, wed_100⟩ := hc.2 G H e hG hH h_mem_1209 hm
  exact ⟨h, by rw [val_eq_hom_of_mem s h]; exact (algebraMap F L).injective (wed_100.trans h_le_1258.symm)⟩

theorem projective_image_specialization_condition.specialize_coordinate_ratio_1 {s : FieldValuedPoint K F} {y : Fin (X.M + 1) → F} (hc : projective_image_specialization_condition X s.A s.φ y)
    (i b : Fin (X.M + 1)) (hb : y b ≠ 0) : X.x i / X.x b ∈ s.A ∧ s.val (X.x i / X.x b) = y i / y b := by
  obtain ⟨h1, h2⟩ := hc.transfer_of_surjective_reindexing (G := MvPolynomial.X i) (H := MvPolynomial.X b) (isHomogeneous_X (R := L) i)
    (isHomogeneous_X (R := L) b) (by rw [aeval_X]; exact (map_ne_zero _).2 hb)
    (by rw [aeval_X, aeval_X]; exact div_mem (coordinate_mem_projective_field X F i) (coordinate_mem_projective_field X F b))
    (c := y i / y b) (by rw [aeval_X, aeval_X, map_div₀]; rfl)
  rw [aeval_X, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem projective_image_specialization_condition.homogeneous_chart_membership {s : FieldValuedPoint K F} {y : Fin (X.M + 1) → F} (hc : projective_image_specialization_condition X s.A s.φ y)
    {G : MvPolynomial (Fin (X.M + 1)) L} {d : ℕ} (hG : G.IsHomogeneous d) (b : Fin (X.M + 1)) (hb : y b ≠ 0)
    (hm : aeval X.x G ∈ projective_image_subfield X F) {a : F} (ha : algebraMap F L a = aeval (algebraMap F L ∘ y) G) :
    aeval X.x G / X.x b ^ d ∈ s.A ∧ s.val (aeval X.x G / X.x b ^ d) = a / y b ^ d := by
  obtain ⟨h1, h2⟩ := hc.transfer_of_surjective_reindexing (H := MvPolynomial.X b ^ d) hG (isHomogeneous_X_pow (R := L) b d)
    (by rw [map_pow, aeval_X]; exact pow_ne_zero _ ((map_ne_zero _).2 hb))
    (by rw [map_pow, aeval_X]; exact div_mem hm (pow_mem (coordinate_mem_projective_field X F b) d))
    (c := a / y b ^ d) (by rw [map_div₀, map_pow, ha, map_pow, aeval_X]; rfl)
  rw [map_pow, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem projective_image_specialization_condition.local_factor_congruence {s : FieldValuedPoint K F} {y : Fin (X.M + 1) → F} (hc : projective_image_specialization_condition X s.A s.φ y)
    (hy : algebraMap F L ∘ y ≠ 0) (b : Fin (X.M + 1)) (hx : ∀ i, X.x i / X.x b ∈ s.A) : y b ≠ 0 := by
  obtain ⟨c, hc0⟩ := Function.ne_iff.1 hy
  have hyc : y c ≠ 0 := fun h => hc0 (by simp [h])
  obtain ⟨h1, h2⟩ := hc.specialize_coordinate_ratio_1 b c hyc
  have height_bound_prod : X.x b / X.x c * (X.x c / X.x b) = 1 := by
    have := X.x_ne b
    have := X.x_ne c
    field_simp
  have wed_100 : s.val (X.x b / X.x c) * s.val (X.x c / X.x b) = 1 := by
    rw [← residue_congr_mul s h1 (hx c), height_bound_prod, val_100 s]
  intro hb
  rw [h2, hb, zero_div, zero_mul] at wed_100
  exact zero_ne_one wed_100

theorem mem_coordinate_field_of_mem_adjoin [Algebra F K] [IsScalarTower F L K] {a : K}
    (h : a ∈ IntermediateField.adjoin F (Set.range X.x)) : a ∈ projective_image_subfield X F := by
  change a ∈ (IntermediateField.adjoin F (Set.range X.x)).toSubfield at h
  rw [IntermediateField.adjoin_toSubfield, IsScalarTower.algebraMap_eq F L K, RingHom.coe_comp] at h
  exact h

theorem projective_image_specialization_condition.constant_mem_and_eval {s : FieldValuedPoint K F} {y : Fin (X.M + 1) → F} (hc : projective_image_specialization_condition X s.A s.φ y) (c : F) :
    algebraMap L K (algebraMap F L c) ∈ s.A ∧ s.val (algebraMap L K (algebraMap F L c)) = c := by
  obtain ⟨h1, h2⟩ := hc.transfer_of_surjective_reindexing (G := MvPolynomial.C (algebraMap F L c)) (H := 1) (e := 0)
    (by apply isHomogeneous_C) (by apply isHomogeneous_one) (by rw [map_one]; exact one_ne_zero)
    (by rw [aeval_C, map_one, div_one]; exact algebra_map_mem_field X F c)
    (c := c) (by rw [aeval_C, map_one, div_one]; rfl)
  rw [aeval_C, map_one, div_one] at h1 h2
  exact ⟨h1, h2⟩

def canonical_field_point_1 (F : Type) [Field F] : FieldValuedPoint F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem base_field_val_apply {F : Type} [Field F] (a : F) : (canonical_field_point_1 F).val a = a := by
  rw [val_eq_hom_of_mem (canonical_field_point_1 F) (Subring.mem_top a)]
  rfl

theorem locally_scaled_valuation (F : Type) [Field F] : dyadic_derivation_condition.LocallyScaledValuation (canonical_field_point_1 F) := fun a => Or.inl (Subring.mem_top a)

end w_arith.ValuedFieldExtensions_1
