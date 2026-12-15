module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial

namespace MvPolynomialVariable

def signed_transform_bound (a b : ℤ) : Fin 2 → BinaryPolynomial_1 := ![C (a : ℚ) * X 0, C (b : ℚ) * X 1]

theorem signed_substitution_involutive (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    (aeval (signed_transform_bound a b)).comp (aeval (signed_transform_bound a b)) = AlgHom.id ℚ BinaryPolynomial_1 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [signed_transform_bound]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.zero_eta, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_zero, map_mul, AlgHom.coe_id, id_eq,
      ← mul_assoc]
    rw [← Int.cast_mul, ha, Int.cast_one, one_mul]
  · simp only [signed_transform_bound]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.mk_one, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul,
      AlgHom.coe_id, id_eq, ← mul_assoc]
    rw [← Int.cast_mul, hb, Int.cast_one, one_mul]

def sign_change_equiv (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1 :=
  AlgEquiv.ofAlgHom (aeval (signed_transform_bound a b)) (aeval (signed_transform_bound a b))
    (signed_substitution_involutive a b ha hb) (signed_substitution_involutive a b ha hb)

theorem rational_scaling_apply (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) (z : ℚ × ℚ) :
    energy_gap_le_perturbed_norm_sq (sign_change_equiv a b ha hb) z = ((a : ℚ) * z.1, (b : ℚ) * z.2) := by
  simp [energy_gap_le_perturbed_norm_sq, sign_change_equiv, ev, signed_transform_bound]

theorem dyadic_condition_mono {f : BinaryPolynomial_1} {S S' : Set (ℚ × ℚ)} (hS : S ⊆ S') (h : dyadic_derivation_condition f S) :
    dyadic_derivation_condition f S' := by
  rcases h with ⟨σ, c₀, h0, hd, hl⟩ | h_loc_5707 | ⟨hq, hb⟩
  · refine Or.inl ⟨σ, c₀, h0, hd, fun c hc => ?_⟩
    obtain ⟨t₀, ht⟩ := hl c hc
    exact ⟨t₀, fun t h_loc_16547 => hS (ht t h_loc_16547)⟩
  · exact Or.inr (Or.inl h_loc_5707)
  · refine Or.inr (Or.inr ⟨hq, fun ⟨M, b, hM, hb'⟩ => hb ⟨M, b, hM, fun z hz => hb' z (hS hz)⟩⟩)

theorem dyadic_condition_of_linear_first {g : BinaryPolynomial_1} (h : g.degreeOf 0 ≤ 1) : dyadic_derivation_condition g Set.univ :=
  Or.inl ⟨AlgEquiv.refl, 0, by simp [energy_gap_le_perturbed_norm_sq, ev], h, fun _ _ => ⟨0, fun _ _ => trivial⟩⟩

theorem dyadic_condition_of_quadratic (hL : polynomial_values_bound) {g : BinaryPolynomial_1} (h : g.totalDegree ≤ 2) : dyadic_derivation_condition g Set.univ := by
  rcases hL g Set.univ h fun _ => ⟨0, fun _ _ _ => trivial⟩ with hl | ht | hd
  · exact Or.inl hl
  · exact Or.inr (Or.inl ht)
  · exact dyadic_condition_of_linear_first hd

theorem binary_polynomial_support_transform (hT : matrix_family_continuity_condition) (hL : polynomial_values_bound) (hM : Quantitative_1) (f : BinaryPolynomial_1) (a b : ℤ) (ha : a * a = 1)
    (hb : b * b = 1) : dyadic_derivation_condition f Set.univ ∨ binary_value_condition_1 f (energy_gap_le_perturbed_norm_sq (sign_change_equiv a b ha hb) '' admissible_support_index) := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  set σ := sign_change_equiv a b ha hb
  have h0 : energy_gap_le_perturbed_norm_sq σ 0 = 0 := by simp [σ, rational_scaling_apply]
  have h_loc_12924 : dyadic_derivation_condition (σ f) Set.univ → dyadic_derivation_condition f Set.univ := fun h =>
    (hT σ f Set.univ h0).2.2.2.2.2.1 (by simpa using h)
  rcases le_or_gt (σ f).totalDegree 2 with hd | hd
  · exact Or.inl (h_loc_12924 (dyadic_condition_of_quadratic hL hd))
  rcases hM (σ f) hd with hs | hs
  · refine Or.inr ((hT σ f admissible_support_index h0).2.2.2.2.2.2 (fun z => ⟨(a * z.1, b * z.2), ?_⟩) hs)
    simp only [σ, rational_scaling_apply]
    push_cast
    rw [← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]
  · exact Or.inl (h_loc_12924 (dyadic_condition_mono (Set.subset_univ _) hs))

theorem quadrant_subset_sign_image (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} ⊆ energy_gap_le_perturbed_norm_sq (sign_change_equiv a b ha hb) '' admissible_support_index := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  intro z hz
  refine ⟨((a : ℚ) * z.1, (b : ℚ) * z.2), hz, ?_⟩
  rw [rational_scaling_apply, ← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]

end MvPolynomialVariable

open MvPolynomialVariable in
theorem dirichlet_polynomial_property_1 : polynomial_pair_relation_1 := by
  intro hS hT hL hM f
  have key : ∀ a b : ℤ, a * a = 1 → b * b = 1 →
      dyadic_derivation_condition f Set.univ ∨ binary_value_condition_1 f {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} :=
    fun a b ha hb =>
      (binary_polynomial_support_transform hT hL hM f a b ha hb).imp_right ((hS f).1 _ _ (quadrant_subset_sign_image a b ha hb))
  rcases key 1 1 (by norm_num) (by norm_num) with h₁ | h₁
  · exact Or.inr h₁
  rcases key 1 (-1) (by norm_num) (by norm_num) with h₂ | h₂
  · exact Or.inr h₂
  rcases key (-1) 1 (by norm_num) (by norm_num) with h₃ | h₃
  · exact Or.inr h₃
  rcases key (-1) (-1) (by norm_num) (by norm_num) with h₄ | h₄
  · exact Or.inr h₄
  have hu := (hS f).2.1 _ _ ((hS f).2.1 _ _ ((hS f).2.1 _ _ h₁ h₂) h₃) h₄
  refine Or.inl ((hS f).1 _ _ (fun z _ => ?_) hu)
  rcases le_total 0 z.1 with h | h <;> rcases le_total 0 z.2 with h' | h' <;> simp [h, h']

end w_arith.Deduction_1.BinaryValues_1
