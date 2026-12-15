import P.ReducedPeriodMatrix_M04187
import P.ResidueCongrMul_M48751
import P.Eval2PderivSumSmulMap_M53352

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open AbcStatement_1 (ht)
open Fintype (card)

namespace has_integral_basis

theorem derivation_eval_nested_polynomial {R R' γ ι : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (c : γ → R) (x : ι → R) (Θ : R)
    (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (eval_polynomial_mv_polynomial c x Θ f) = eval_polynomial_mv_polynomial (φ ∘ c) (φ ∘ x) (φ Θ) f := by
  unfold eval_polynomial_mv_polynomial
  rw [Polynomial.hom_eval₂]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [eval_nested_mv_polynomial]) fun i => ?_
  cases i <;> simp [eval_nested_mv_polynomial]

section Point
variable {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)

theorem inv_mem_and_val_inv_3 (hz : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z) {y : K} (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    y⁻¹ ∈ z.A ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have hi := hz y hy h
  have hy0 : y ≠ 0 := fun h0 => h (by rw [h0]; exact place_val_zero z)
  have e := residue_congr_mul z hy hi
  rw [mul_inv_cancel₀ hy0, val_100] at e
  exact ⟨hi, (inv_eq_of_mul_eq_one_right e.symm).symm⟩

theorem val_aeval_div (hz : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, wed_100⟩ := inv_mem_and_val_inv_3 z hz hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, residue_congr_mul z hx hi, wed_100]
  exact ⟨z.A.mul_mem hx hi, rfl⟩

theorem specialize_rat [CharZero K] [CharZero F] (hz : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z) (q : ℚ) :
    algebraMap ℚ K q ∈ z.A ∧ z.val (algebraMap ℚ K q) = algebraMap ℚ F q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have h_loc_17015 : z.val ((q.den : ℕ) : K) ≠ 0 := by rw [val_nat_cast]; exact Nat.cast_ne_zero.2 q.den_nz
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : algebraMap ℚ K q = (q.num : K) / (q.den : K) := by rw [← Rat.cast_def]; exact eq_ratCast _ q
  obtain ⟨h1, h2⟩ := val_aeval_div z hz hn hd h_loc_17015
  rw [e, h2, val_int_cast, val_nat_cast, eq_ratCast (algebraMap ℚ F) q, Rat.cast_def]
  exact ⟨h1, rfl⟩

end Point

theorem eval_nested_mem {K F γ ι : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) (c : γ → K) (x : ι → K) (Θ : K)
    (hc : ∀ k, c k ∈ z.A) (hx : ∀ i, x i ∈ z.A) (hΘ : Θ ∈ z.A) (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_polynomial_mv_polynomial c x Θ f ∈ z.A ∧ z.val (eval_polynomial_mv_polynomial c x Θ f) = eval_polynomial_mv_polynomial (z.val ∘ c) (z.val ∘ x) (z.val Θ) f := by
  have e : ((eval_polynomial_mv_polynomial (fun k => (⟨c k, hc k⟩ : z.A)) (fun i => ⟨x i, hx i⟩) ⟨Θ, hΘ⟩ f : z.A) : K) =
      eval_polynomial_mv_polynomial c x Θ f := derivation_eval_nested_polynomial z.A.subtype _ _ _ f
  refine ⟨by rw [← e]; exact Subtype.coe_prop _, ?_⟩
  rw [← e, val_eq_hom, derivation_eval_nested_polynomial]
  congr 1
  · funext k; exact (val_eq_hom z ⟨c k, hc k⟩).symm
  · funext i; exact (val_eq_hom z ⟨x i, hx i⟩).symm
  · exact (val_eq_hom z ⟨Θ, hΘ⟩).symm

def option_sum_reindex {γ : Type} {s : ℕ} : Option (γ ⊕ Fin s) → γ ⊕ Option (Fin s) :=
  fun o => o.elim (.inr none) (Sum.map id some)

theorem eval_rename_option_equiv_left {γ S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (Θ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : eval_polynomial_mv_polynomial c t Θ f =
      eval_nested_mv_polynomial c (fun o : Option (Fin s) => o.elim Θ t) (rename option_sum_reindex ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) := by
  have wed_100 : Sum.elim c (fun o : Option (Fin s) => o.elim Θ t) ∘ option_sum_reindex = fun o => o.elim Θ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | i <;> rfl
  rw [w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel.PolynomialSubstitution_7.eval_nested_eq_aeval_sum_elim, aeval_rename, wed_100,
    w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel.PolynomialSubstitution_7.aeval_option_equiv_left_symm]

theorem size_add_three (L : ℕ) : size (L + 3) = size L ^ 8 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num

theorem le_size_add_three {L m : ℕ} (h : m ≤ 64 * size L ^ 2) : m ≤ size (L + 3) := by
  rw [size_add_three]
  have abv_100 : 64 ≤ size L ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ size L ^ 6 := Nat.pow_le_pow_left (two_le_twice_floor_exp_add_one L) 6
  calc m ≤ 64 * size L ^ 2 := h
    _ ≤ size L ^ 6 * size L ^ 2 := Nat.mul_le_mul_right _ abv_100
    _ = size L ^ 8 := by ring

theorem arithmetic_scale_mono {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ} (h : 𝒢.ArithmeticScaleConditions a X L k) (ha : a ≤ L')
    (hL : L' + submodule_dimension_bound_of_span a k' ≤ L + submodule_dimension_bound_of_span a k) : 𝒢.ArithmeticScaleConditions a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hs => h.2.2.2 H hH (projective_point_field_condition_mono_1 (by have := h.2.2.1; omega) le_rfl (polynomial_size_bounds_mono_2 hL) hs)⟩

theorem germ_arithmetic_scale_bound {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (h_loc_8440 : absolute_value_integral_condition) (h_inj_100 : equivariant_domain_map_eval_nested_polynomial)
    {γ : Type} [Fintype γ] {a X L s N : ℕ} (j : Fin s ≃ Fin 𝒢.s) (c : γ → ℚ) (ϑ : 𝒢.K) (hr : 𝒢.ArithmeticScaleConditions a X L 3)
    (hγ : card γ ≤ size (L + 3)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (theta_pos_1 : 𝒢.EquivariantDomainMap X L ϑ)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (hf : height_polynomial_bound N f) (hN : 2 * N + 1 ≤ size (L + 3))
    (h0 : eval_polynomial_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ≠ 0) :
    𝒢.z.val (eval_polynomial_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) ≠ 0 := by
  have hX : 2 ≤ X := hr.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_ne_zero_72 : a ≤ L := hr.2.1
  have exh_100 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hsj : s = 𝒢.s := by simpa using Fintype.card_congr j
  have hT := ((h_loc_8440 F 𝒢 a X L).2.1 hX).2
  have hP := h_inj_100 F γ (Option (Fin s)) 𝒢 a X (L + 3) c (fun o => o.elim ϑ (𝒢.T ∘ j))
    (rename option_sum_reindex ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) hr.1 (by omega) hX
    (by rw [Fintype.card_option, Fintype.card_fin]; have := hr.1; omega) hγ
    (fun k => (hc k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast polynomial_size_bounds_mono_2 (by omega)) exh_100))
    (fun o => by
      rcases o with _ | i
      · exact 𝒢.equivariant_domain_map_mono_1 hX1 le_rfl (by omega) theta_pos_1
      · exact 𝒢.equivariant_domain_map_mono_1 hX1 le_rfl (by omega) (hT (j i)))
    (effective_form_bound_mono hN (bounded_rename_of_le
      (w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel.PolynomialSubstitution_7.bounded_option_equiv_symm_of_height hf) _))
  rw [← eval_rename_option_equiv_left] at hP
  have h_le_2285 : 𝒢.ArithmeticScaleConditions a X (L + 3 + submodule_dimension_bound_of_span a 2) 0 := by
    refine arithmetic_scale_mono 𝒢 hr (by omega) ?_
    have h3 : submodule_dimension_bound_of_span a 3 = 1000 * (a + 1) * submodule_dimension_bound_of_span a 2 := genus_bound_of_span_succ a 2
    have h1 := genus_bound_pos a 2
    have h2 : submodule_dimension_bound_of_span a 2 ≤ (a + 1) * submodule_dimension_bound_of_span a 2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [genus_bound_zero, h3, mul_assoc]
    generalize (a + 1) * submodule_dimension_bound_of_span a 2 = Q at h2 ⊢
    omega
  exact ((h_loc_8440 F 𝒢 a X (L + 3 + submodule_dimension_bound_of_span a 2)).2.2.2.2.1 _ h_le_2285 hP).1 h0

theorem derivation_related_system (h_mem_2232 : w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.derivation_evaluation_chain_rule_1) {γ σ S : Type} [Fintype γ] [Fintype σ]
    [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S)
    (ϑ : S) (h : 𝒮.Regular_1 c t ϑ) (l : σ ⊕ Fin r) :
    D (𝒮.exists_geometric_bound_of_generators c t ϑ l) / 𝒮.exists_geometric_bound_of_generators c t ϑ l = 𝒮.extended_substitution c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : eval_polynomial_mv_polynomial c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, h0])
  have hA : eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, h0])
  have hxl := hx l
  have key : 𝒮.exists_geometric_bound_of_generators c t ϑ l * eval_polynomial_mv_polynomial c t ϑ 𝒮.B = eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) := by
    simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [MonicPolynomialSystem.extended_substitution, ← h_mem_2232 γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

theorem monic_system_valuation_specialization {K F γ σ : Type} [Field K] [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (z : w_arith.V.FieldValuedPoint K F) (hz : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K)
    (ϑ : K) (hc : ∀ k, c k ∈ z.A) (ht : ∀ i, t i ∈ z.A) (theta_pos_1 : ϑ ∈ z.A) (hK : 𝒮.Regular_1 c t ϑ)
    (hF : 𝒮.Regular_1 (z.val ∘ c) (z.val ∘ t) (z.val ϑ)) (w : γ ⊕ Fin s → K) (hw : ∀ k, w k ∈ z.A) (l : σ ⊕ Fin r) :
    z.val (𝒮.extended_substitution c t ϑ w l) = 𝒮.extended_substitution (z.val ∘ c) (z.val ∘ t) (z.val ϑ) (z.val ∘ w) l := by
  have wed_100 := eval_nested_mem z c t ϑ hc ht theta_pos_1
  rw [w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3.auxiliary_transform_quotient_bound 𝒮 hK,
    w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3.auxiliary_transform_quotient_bound 𝒮 hF]
  have hN := place_val_linear_combination z Finset.univ
    (fun k => w k * eval_polynomial_mv_polynomial c t ϑ (w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3.auxiliary_variable_polynomial_transform 𝒮 k l))
    fun k _ => z.A.mul_mem (hw k) (wed_100 _).1
  have hm := z.A.mul_mem (wed_100 (𝒮.A l)).1 (wed_100 𝒮.B).1
  have h_loc_21879 : w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3.exists_common_polynomial_denominator 𝒮 c t ϑ l ∈ z.A ∧
      z.val (w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3.exists_common_polynomial_denominator 𝒮 c t ϑ l) =
        w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3.exists_common_polynomial_denominator 𝒮 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) l := by
    unfold w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3.exists_common_polynomial_denominator
    refine ⟨z.A.mul_mem hm (wed_100 _).1, ?_⟩
    rw [residue_congr_mul z hm (wed_100 _).1, residue_congr_mul z (wed_100 _).1 (wed_100 _).1, (wed_100 _).2, (wed_100 _).2, (wed_100 _).2]
  have hD0 : z.val (w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3.exists_common_polynomial_denominator 𝒮 c t ϑ l) ≠ 0 := by
    rw [h_loc_21879.2]
    exact w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3.common_denominator_nonzero 𝒮 hF l
  rw [(val_aeval_div z hz hN.1 h_loc_21879.1 hD0).2, hN.2, h_loc_21879.2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [residue_congr_mul z (hw k) (wed_100 _).1, (wed_100 _).2]; rfl

section Values
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem eval_nested_polynomial_map (theta_pos_1 : ϑ ∈ 𝒢.z.A) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ∈ 𝒢.z.A ∧
      𝒢.z.val (eval_polynomial_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) =
      eval_polynomial_mv_polynomial (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) f := by
  have hq := fun q : ℚ => specialize_rat (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h := eval_nested_mem 𝒢.z (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1) (fun i => 𝒢.mem (j i)) theta_pos_1 f
  have h_le_1258 : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  rwa [h_le_1258] at h

theorem equivariant_germ_generation (h_loc_8440 : absolute_value_integral_condition) (h_inj_100 : equivariant_domain_map_eval_nested_polynomial) (hr : 𝒢.ArithmeticScaleConditions a X L 3) (hu : 𝒢.ScaleSeparationBounds a X L ξ)
    (hS : 𝒮.Pol_100 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (theta_pos_1 : 𝒢.EquivariantDomainMap X L ϑ)
    (hgen : rational_coordinate_relation 𝒮 c (𝒢.T ∘ j) ϑ ξ) :
    𝒮.Regular_1 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) ∧
      𝒮.exists_geometric_bound_of_generators (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ := by
  obtain ⟨-, -, hreg, h_loc_18213⟩ := hgen
  have wed_100 := eval_nested_polynomial_map 𝒢 j c ϑ theta_pos_1.1
  have hγ : card γ ≤ size (L + 3) := hS.1.trans (polynomial_size_bounds_mono_2 (by omega))
  have hg := two_le_twice_floor_exp_add_one L
  have h_mem_1262 : ∀ l, 𝒮.exists_geometric_bound_of_generators (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) l = 𝒢.z.val (ξ l) := by
    intro l
    have hx := hreg.2.2 l
    have hB : eval_polynomial_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ 𝒮.B ≠ 0 := fun h0 => hx (by simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, h0])
    have h_loc_12674 := germ_arithmetic_scale_bound 𝒢 h_loc_8440 h_inj_100 j c ϑ hr hγ hc theta_pos_1 _ hS.2.2.1
      (le_size_add_three (by nlinarith)) hB
    rw [← h_loc_18213]
    simp only [MonicPolynomialSystem.exists_geometric_bound_of_generators]
    rw [(val_aeval_div 𝒢.z 𝒢.isLocal (wed_100 (𝒮.A l)).1 (wed_100 𝒮.B).1 h_loc_12674).2, (wed_100 (𝒮.A l)).2, (wed_100 𝒮.B).2]
  refine ⟨⟨?_, ?_, fun l => ?_⟩, funext h_mem_1262⟩
  · rw [← (wed_100 𝒮.W).2, hreg.1, place_val_zero]
  · rw [← (wed_100 _).2]
    exact germ_arithmetic_scale_bound 𝒢 h_loc_8440 h_inj_100 j c ϑ hr hγ hc theta_pos_1 _
      (w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel.PolynomialSubstitution_7.height_polynomial_bound_derivative hS.2.1) (le_size_add_three (by nlinarith))
      hreg.2.1
  · rw [h_mem_1262]
    exact (hu.2 l).2

end Values

section rational_shadow_condition
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem single_coordinate_log_derivative (h_mem_2232 : w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.derivation_evaluation_chain_rule_1) (hgen : rational_coordinate_relation 𝒮 c (𝒢.T ∘ j) ϑ ξ)
    (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (Sum.elim 0 (Pi.single i 1)) l = 𝒢.D (j i) (ξ l) / ξ l := by
  obtain ⟨-, -, hreg, h_loc_18213⟩ := hgen
  have h := derivation_related_system h_mem_2232 𝒮 ((𝒢.D (j i)).restrictScalars ℤ) _ _ _ hreg l
  have hw : Sum.elim (((𝒢.D (j i)).restrictScalars ℤ) ∘ (algebraMap ℚ 𝒢.K ∘ c))
      (((𝒢.D (j i)).restrictScalars ℤ) ∘ (𝒢.T ∘ j)) = (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) := by
    funext k
    rcases k with k | i'
    · exact (𝒢.D (j i)).map_algebraMap (c k)
    · change 𝒢.D (j i) (𝒢.T (j i')) = (Pi.single i 1 : Fin s → 𝒢.K) i'
      rw [𝒢.dual, Pi.single_apply]
      by_cases h' : i' = i
      · subst h'
        simp
      · have eva_108 : j i ≠ j i' := fun e => h' (j.injective e).symm
        simp [h', eva_108]
  rw [hw, h_loc_18213] at h
  exact h.symm

theorem monic_system_height_bound (h_mem_2232 : w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.derivation_evaluation_chain_rule_1) (h_loc_8440 : absolute_value_integral_condition) (h_inj_100 : equivariant_domain_map_eval_nested_polynomial)
    (hr : 𝒢.ArithmeticScaleConditions a X L 3) (hu : 𝒢.ScaleSeparationBounds a X L ξ) (hS : 𝒮.Pol_100 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X)
    (theta_pos_1 : 𝒢.EquivariantDomainMap X L ϑ) (hgen : rational_coordinate_relation 𝒮 c (𝒢.T ∘ j) ϑ ξ) (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l =
      𝒢.exists_complementary_rank_minor 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hq := fun q : ℚ => specialize_rat (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h_le_1258 : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  have h_loc_23237 := (equivariant_germ_generation 𝒢 j ξ 𝒮 c ϑ h_loc_8440 h_inj_100 hr hu hS hc theta_pos_1 hgen).1
  have h_lt_62 : ∀ k, (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k ∈ 𝒢.z.A ∧
      𝒢.z.val ((Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k) =
        (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) k := by
    intro k
    rcases k with k | i'
    · exact ⟨𝒢.z.A.zero_mem, place_val_zero 𝒢.z⟩
    · by_cases h : i' = i
      · subst h
        simp [val_100 𝒢.z]
      · simp [Pi.single_apply, h, place_val_zero 𝒢.z]
  have hwv : 𝒢.z.val ∘ (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) =
      (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) := funext fun k => (h_lt_62 k).2
  have hme_109 := (h_loc_8440 F 𝒢 a X L).2.1 hX
  have hD := (h_loc_8440 F 𝒢 a X L).2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (𝒢.arithmetic_scale_of_bound_le (by norm_num) hr) (hu.2 l).1
    fun i' => hme_109.1.2 (j i) i'
  rw [← hwv, ← h_le_1258, ← monic_system_valuation_specialization 𝒢.z 𝒢.isLocal 𝒮 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1)
    (fun i' => 𝒢.mem (j i')) theta_pos_1.1 hgen.2.2.1 (by rw [h_le_1258]; exact h_loc_23237) (Sum.elim 0 (Pi.single i 1))
    (fun k => (h_lt_62 k).1) l, single_coordinate_log_derivative 𝒢 j ξ 𝒮 c ϑ h_mem_2232 hgen,
    (val_aeval_div 𝒢.z 𝒢.isLocal hD.1 (hu.2 l).1.1 (hu.2 l).2).2]
  rfl

end rational_shadow_condition

open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.polynomial_coefficient_bound_3 in
theorem monic_system_integral_descent (hR : absolute_value_integral_condition) (hP : equivariant_domain_map_eval_nested_polynomial) {F γ σ : Type} [Field F] [CharZero F]
    [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s)
    (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K) :
    𝒢.ArithmeticScaleConditions a X L 3 → 𝒢.ScaleSeparationBounds a X L ξ → 𝒮.Pol_100 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) →
      𝒢.EquivariantDomainMap X L ϑ → rational_coordinate_relation 𝒮 c (𝒢.T ∘ j) ϑ ξ →
        ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
          (𝒮.IntegralSubsetMonomials (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
            𝒮.IntegralSubsetMonomials (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) fun b k => (z b k : F) := by
  intro hr hu hS hc theta_pos_1 hgen z hz hlo_136
  have h_loc_23237 := (equivariant_germ_generation 𝒢 j ξ 𝒮 c ϑ hR hP hr hu hS hc theta_pos_1 hgen).1
  set differential_coefficient_eval : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with h_loc_16318
  have is_unit_of_matrix_base_change : ∀ (E : Type) [Field E] [CharZero E], algebraMap ℚ E ∘ differential_coefficient_eval =
      Sum.elim (algebraMap ℚ E ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : E) := by
    intro E _ _
    rw [h_loc_16318, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, blo_104⟩ := (extended_substitution_span 𝒮 hgen.2.2.1 _).1 hlo_136
  have hK : eval_polynomial_mv_polynomial (algebraMap ℚ 𝒢.K ∘ differential_coefficient_eval) (𝒢.T ∘ j) ϑ (minor_polynomial 𝒮 J) ≠ 0 := by
    rw [is_unit_of_matrix_base_change 𝒢.K]
    exact (eval_minor_eq_det_submatrix 𝒮 _ (fun b k => (z b k : 𝒢.K)) _ ϑ J).trans_ne blo_104
  have hg := two_le_twice_floor_exp_add_one L
  have hσ : card σ ≤ size L := by
    have h1 := hu.1
    have h2 := hr.2.1
    have h3 := one_add_sum_pos_and_ge L
    rw [Fintype.card_sum] at h1
    omega
  have hγ : card γ ≤ size L := hS.1
  have h_loc_12610 := Nat.mul_le_mul hσ hγ
  have hσ2 := Nat.mul_le_mul_left (card σ) hσ
  have h_le_1877 : card (γ ⊕ (Fin (card σ) × γ)) ≤ size (L + 3) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact le_size_add_three (by nlinarith)
  have hN : 2 * (card σ * (13 * size L + 6 + card σ)) + 1 ≤ size (L + 3) :=
    le_size_add_three (by nlinarith)
  have h_le_5996 : ∀ k, ht (differential_coefficient_eval k) ≤ size L * Real.log X := by
    rintro (k | p)
    · exact hc k
    · exact hz p.1 p.2
  have wed_100 := germ_arithmetic_scale_bound 𝒢 hR hP j differential_coefficient_eval ϑ hr h_le_1877 h_le_5996 theta_pos_1 _
    (minor_polynomial_height_bound 𝒮 hS J) hN hK
  rw [(eval_nested_polynomial_map 𝒢 j differential_coefficient_eval ϑ theta_pos_1.1 _).2, is_unit_of_matrix_base_change F] at wed_100
  exact (extended_substitution_span 𝒮 h_loc_23237 _).2 ⟨J, (eval_minor_eq_det_submatrix 𝒮 _ (fun b k => (z b k : F)) _ _ J).symm.trans_ne wed_100⟩


end has_integral_basis

theorem exists_integral_basis : has_integral_basis := by
  intro h_mem_2232 h_loc_8440 _ h_inj_100 F γ σ _ _ _ _ _ 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc theta_pos_1 hgen c' t
  obtain ⟨hreg, h_loc_18213⟩ := has_integral_basis.equivariant_germ_generation 𝒢 j ξ 𝒮 c ϑ h_loc_8440 h_inj_100 hr hu hS hc theta_pos_1 hgen
  exact ⟨hreg, h_loc_18213, fun i l => has_integral_basis.monic_system_height_bound 𝒢 j ξ 𝒮 c ϑ h_mem_2232 h_loc_8440 h_inj_100 hr hu hS hc theta_pos_1 hgen i l,
    has_integral_basis.monic_system_integral_descent h_loc_8440 h_inj_100 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc theta_pos_1 hgen⟩

end w_arith.V.number_field_polynomial_2
