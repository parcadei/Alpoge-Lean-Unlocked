module
public import P.BaseChangeCompatibility_M95510
public import P.PrimeFamilyEstimate_M49943
public import P.NeZeroSumElim_M25000
import P.LocalFamilyApproximation_M53246
import P.RationalScaleSumEstimate_M43166
import P.WeightedExceptionBound_M80217
import P.UniformizationOfEncodingBounds_M73993
import P.RatioLeLocalLifting_M92413
import P.RationalScaleSumEstimate_M05123
import P.UniformizationOfEncodingBounds_M64431
import P.WeightedExceptionBound_M46911
import P.ExistsColumnChoiceForDetProduct_M70893
import P.ExistsUniformTraceBound_M17797
import P.ProjMem_M64211

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem FlatUltrafilterModel.prime_weight_estimate_1.drop {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L}
    {V' : σ' → characteristic_locus → 𝓞 L} (ht : w.SublatticeShiftAndTailConditions ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V'))
    (ha : w.SublatticeShiftAndTailConditions ω S n a V)
    (hind : ∀ P ∈ ω.S, ∃ (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (E' : σ' → characteristic_locus → ZMod ((P : ℕ) ^ n)),
      w.prime_power_residue_condition_1 P n (local_component_lifting S) (Sum.elim E E') (Sum.elim V V') ∧
        Indep (fun o α => E' α o) (exi_114 (fun o α => V α o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.prime_weight_estimate_1 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') B e) :
    w.prime_weight_estimate_1 ω S n a V (B + S ^ 30) (e + 1 / S) := by
  classical
  obtain ⟨hS0, continuous_matrix_eq, h_le_50, h_le_337, root_relations, h_arg_7809, h_loc_18399, h_arg_13836⟩ := ultrafilter_scale_power_bounds hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.extension_set_of_finset ≤ S := le_trans (le_self_pow₀ (by linarith [w.radial_contraction.hundred]) (by norm_num)) hreg.2.2
  have combine_polynomial_atlases : w.extension_set_of_finset ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hfy⟩ := h
  have h_loc_11553 : Loc (fun o α => V α o) := Loc.wei_100 ha.1
  have h_loc_4837 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have lie_103 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_loc_25196 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, -, h_loc_22551⟩ := w.local_rational_estimate ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) h_le_50 combine_polynomial_atlases h_le_337
    (by linarith) (R := S ^ 3) (B := B) root_relations (by linarith) h_loc_11553 hy lie_103 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) h_arg_13836
  choose! E E' h_loc_108 using hind
  have hu' : w.IsRat u (S ^ 3 + S⁻¹ ^ 9 / 2) (B + S ^ 30) :=
    hu.mono le_rfl (by have := com_125.Field.Quantitative_1.log_encoding_cost_le w hS hc continuous_matrix_eq hreg.1.2.2.1 hN2; linarith)
  have h_le_4907 : 0 ≤ local_component_lifting S := by unfold local_component_lifting; positivity
  have h_loc_20930 : S ^ 3 + S⁻¹ ^ 9 / 2 ≤ S ^ 7 := by
    have h1 : S ^ 3 * 2 ≤ S ^ 7 := by
      have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
      rw [this]
      have : (2 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ S by linarith) 4]
      nlinarith [pow_pos hS0 3]
    have h2 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
    linarith
  refine w.rational_scale_sum_estimate hreg ha hu' h_loc_20930 E (fun P hP => ?_) eq_zero_of_rat_mul_integral (by linarith) hfe ?_
  · obtain ⟨hH, -⟩ := h_loc_108 P hP
    exact ⟨(uniformization_indep_components hH.1).1, fun α => (hH.2 (Sum.inl α)).trans (by linarith)⟩
  · have hε : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2 ≤ S⁻¹ ^ 9 := by ring_nf; exact le_rfl
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω h_loc_22551 hε fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
    obtain ⟨hH, hi⟩ := h_loc_108 P hP
    obtain ⟨hst, noe_100, hnl, -⟩ := ha.2.2 P hP
    have hst' : ∀ α, nonnegative_function_family_bound n (a' P α) := fun α => (ht.2.2 P hP).1 (Sum.inr α)
    have h_analytic_40 : w.prime_power_residue_condition_1 P n (local_component_lifting S) (E P) V := ⟨(uniformization_indep_components hH.1).1, fun α => hH.2 (Sum.inl α)⟩
    have h_loc_1054 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
      (Real.le_toNNReal_iff_coe_le (by linarith)).2 (noe_100 α i μ)
    have hτ1 : local_component_lifting S ≤ 1 / 4 := by
      have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have : local_component_lifting S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      linarith
    have parabolic_automorphism_and_mul_inv : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (m : τ → ℕ → ℝ → ℝ≥0) (F : τ → characteristic_locus → ZMod ((P : ℕ) ^ n)),
        w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n m F = (w.core P).exi_102 (Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n m fun o α => F α o) :=
      fun m F => w.exists_derivation_over_algebraic_extension.homogeneous_span_certificate h7 n m F
    set NumberFieldTower_1 : characteristic_locus → σ → 𝓞 L := fun o α => V α o with h_loc_652
    set xa := Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (a P) fun o α => E P α o with hxa
    set xj := Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (Sum.elim (a P) (a' P)) fun o α => Sum.elim (E P) (E' P) α o with hxj
    have h2 : filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xj = filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xa := uniform_sum_family_relation (w.sys P h7) hst hst' hH.1 hi
    have h3 : dist xa (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xa) ≤
        4 * (S.toNNReal : ℝ) * Fintype.card σ * int_to_lex_product (2 * local_component_lifting S) (n * Real.log ((P : ℕ) : ℝ)) :=
      com_125.Field.Quantitative_1.local_family_approximation (w.sys P h7) w hst h_loc_1054 ha.1 h_le_4907 hτ1 h_analytic_40
    have h1 := hQ xj
    have h4 := hfy P hP (Sum.elim (E P) (E' P)) hH
    beta_reduce at h4
    rw [parabolic_automorphism_and_mul_inv] at h4
    have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * int_to_lex_product (2 * local_component_lifting S) (n * Real.log ((P : ℕ) : ℝ)) ≤
        S⁻¹ ^ 4 := by
      rw [Real.coe_toNNReal _ (by linarith)]
      have h_loc_8506 : 0 ≤ int_to_lex_product (2 * local_component_lifting S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
      have form_nonneg_of_mem : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
      calc 4 * S * Fintype.card σ * int_to_lex_product (2 * local_component_lifting S) (n * Real.log ((P : ℕ) : ℝ))
          ≤ 4 * S * S * int_to_lex_product (2 * local_component_lifting S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
        _ ≤ S⁻¹ ^ 4 := scaled_entropy_error_le_inv_pow hS (by positivity) (by linarith) form_nonneg_of_mem hnl
    have hE := inverse_scale_error_le hS h_loc_4837 hk
    rw [parabolic_automorphism_and_mul_inv]
    calc dist (w.dist_le_of_rare_residue_error P u) ((w.core P).exi_102 xa)
        ≤ dist (w.dist_le_of_rare_residue_error P u) ((w.core P).exi_102 (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xa)) +
            dist ((w.core P).exi_102 (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xa)) ((w.core P).exi_102 xa) := dist_triangle _ _ _
      _ = dist (w.dist_le_of_rare_residue_error P u) ((w.core P).exi_102 (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xj)) + dist xa (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xa) := by
          rw [h2, (w.core P).coordinate_map_isometry.dist_eq, dist_comm xa]
      _ ≤ f P + S⁻¹ ^ 2 := by linarith

theorem FlatUltrafilterModel.prime_weight_estimate_1.prime_weight_scale_bound {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L} (ha : w.SublatticeShiftAndTailConditions ω S n a V) {B e : ℝ}
    (hB : B ≤ 4 * G) (he : e ≤ 3) (h : w.prime_weight_estimate_1 ω S n a V B e) :
    ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y (S ^ 3 + 1) (B + S ^ 30) ∧
      dist y (filtration_level_condition_bounded_filtration_map (fun o α => V α o) y) ≤ 1 / S ∧ (∀ P, 0 ≤ f P) ∧ ∑ P ∈ ω.S, ω.w P * f P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_residue_condition_1 P n (local_component_lifting S) E V →
        dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E) ≤ f P := by
  classical
  obtain ⟨hS0, continuous_matrix_eq, h_le_50, h_le_337, root_relations, h_arg_7809, h_loc_18399, h_arg_13836⟩ := ultrafilter_scale_power_bounds hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.extension_set_of_finset ≤ S := le_trans (le_self_pow₀ (by linarith [w.radial_contraction.hundred]) (by norm_num)) hreg.2.2
  have combine_polynomial_atlases : w.extension_set_of_finset ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hfy⟩ := h
  have h_loc_11553 : Loc (fun o α => V α o) := Loc.wei_100 ha.1
  have h_loc_4837 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have lie_103 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_loc_25196 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, hdu, h_loc_22551⟩ := w.local_rational_estimate ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) h_le_50 combine_polynomial_atlases h_le_337
    (by linarith) (R := S ^ 3) (B := B) root_relations (by linarith) h_loc_11553 hy lie_103 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) h_arg_13836
  set NumberFieldTower_1 : characteristic_locus → σ → 𝓞 L := fun o α => V α o with h_loc_652
  set Q : Nat.Primes → Prop := fun P => ∀ x : (w.core P).W'.M.F,
    dist (w.dist_le_of_rare_residue_error P u) ((w.core P).exi_102 (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 x)) ≤
      dist (w.dist_le_of_rare_residue_error P y) ((w.core P).exi_102 x) + (S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (⌈S ^ 20⌉₊ * (S⁻¹ ^ 9 / 2)))
    with h_loc_22225
  have hC : 0 ≤ S ^ 3 + 1 + S ^ 2 := by positivity
  refine ⟨u, fun P => f P + S⁻¹ ^ 2 + (if Q P then 0 else S ^ 3 + 1 + S ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.mono (by linarith)
      (by have := com_125.Field.Quantitative_1.log_encoding_cost_le w hS hc continuous_matrix_eq hreg.1.2.2.1 hN2; linarith)
  · have hK := box_cone_and_is_closed_of_bounded_parameters (X := w.W.M.F) NumberFieldTower_1
    calc dist u (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 u) ≤ dist u (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 y) :=
          Had_100.dist_proj_le (hK.1.clo_100 hK.2) u (closed_cone_projection_spec hK.1 hK.2 y).1
      _ ≤ 1 / S := le_trans hdu (inverse_scale_error_le_reciprocal hS h_loc_4837)
  · intro P
    have := eq_zero_of_rat_mul_integral P
    beta_reduce
    split_ifs <;> positivity
  · beta_reduce
    have hm := weighted_sum_exception_le ω (f := f) (c := S⁻¹ ^ 2) hC h_loc_22551
    have h_loc_9509 : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 ≤ 1 / S := by
      have e : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 =
          S⁻¹ ^ 6 + S⁻¹ ^ 9 + S⁻¹ ^ 7 + S⁻¹ ^ 2 := by field_simp; ring
      rw [e]
      have exc_101 : 0 < S⁻¹ := inv_pos.2 hS0
      have mem_base_of_mem_dvr_localizations : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have p2 : S⁻¹ ^ 2 ≤ S⁻¹ * (1 / 100) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left mem_base_of_mem_dvr_localizations exc_101.le
      have mul_vec_mem : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one exc_101.le (by linarith) (by norm_num)
      have meromorphic_data : S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one exc_101.le (by linarith) (by norm_num)
      have h_loc_6805 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one exc_101.le (by linarith) (by norm_num)
      rw [one_div]; linarith
    linarith
  · intro P hP E hE
    beta_reduce
    have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
    have hSp : P ∈ w.GermExpressionBound := hreg.2.1 hP
    obtain ⟨hst, noe_100, hnl, -⟩ := ha.2.2 P hP
    have h4 := hfy P hP E hE
    have parabolic_automorphism_and_mul_inv : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E = (w.core P).exi_102 (Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (a P) fun o α => E α o) :=
      w.exists_derivation_over_algebraic_extension.homogeneous_span_certificate h7 n (a P) E
    by_cases hq : Q P
    · rw [if_pos hq, add_zero]
      have h_loc_1054 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
        (Real.le_toNNReal_iff_coe_le (by linarith)).2 (noe_100 α i μ)
      have h_le_4907 : 0 ≤ local_component_lifting S := by unfold local_component_lifting; positivity
      have hτ1 : local_component_lifting S ≤ 1 / 4 := by
        have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
        have : local_component_lifting S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
        linarith
      set xa := Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (a P) fun o α => E α o with hxa
      have h3 : dist xa (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xa) ≤
          4 * (S.toNNReal : ℝ) * Fintype.card σ * int_to_lex_product (2 * local_component_lifting S) (n * Real.log ((P : ℕ) : ℝ)) :=
        com_125.Field.Quantitative_1.local_family_approximation (w.sys P h7) w hst h_loc_1054 ha.1 h_le_4907 hτ1 hE
      have h1 := hq xa
      rw [parabolic_automorphism_and_mul_inv] at h4
      have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * int_to_lex_product (2 * local_component_lifting S) (n * Real.log ((P : ℕ) : ℝ)) ≤
          S⁻¹ ^ 4 := by
        rw [Real.coe_toNNReal _ (by linarith)]
        have h_loc_8506 : 0 ≤ int_to_lex_product (2 * local_component_lifting S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
        have form_nonneg_of_mem : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
        calc 4 * S * Fintype.card σ * int_to_lex_product (2 * local_component_lifting S) (n * Real.log ((P : ℕ) : ℝ))
            ≤ 4 * S * S * int_to_lex_product (2 * local_component_lifting S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
          _ ≤ S⁻¹ ^ 4 := scaled_entropy_error_le_inv_pow hS (by positivity) (by linarith) form_nonneg_of_mem hnl
      have double_block_equiv_1 := inverse_scale_error_le hS h_loc_4837 hk
      rw [parabolic_automorphism_and_mul_inv]
      calc dist (w.dist_le_of_rare_residue_error P u) ((w.core P).exi_102 xa)
          ≤ dist (w.dist_le_of_rare_residue_error P u) ((w.core P).exi_102 (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xa)) +
              dist ((w.core P).exi_102 (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xa)) ((w.core P).exi_102 xa) := dist_triangle _ _ _
        _ = dist (w.dist_le_of_rare_residue_error P u) ((w.core P).exi_102 (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xa)) + dist xa (filtration_level_condition_bounded_filtration_map NumberFieldTower_1 xa) := by
            rw [(w.core P).coordinate_map_isometry.dist_eq, dist_comm xa]
        _ ≤ f P + S⁻¹ ^ 2 := by linarith
    · rw [if_neg hq]
      have hu1 : isi_100 (w.dist_le_of_rare_residue_error P u) ≤ S ^ 3 + 1 := by
        unfold FlatUltrafilterModel.dist_le_of_rare_residue_error
        rw [dif_pos hSp, (w.toMaskedCoefficientBounds.residue_map_preserves_invariants _ u).2]
        exact le_trans (hu.range.exists_uniform_weight_power_bound w.W.mass).1 (by linarith)
      have hm := w.prime_uniformization_estimate_1 ha hP hE.1
      have hd : dist (w.dist_le_of_rare_residue_error P u) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E) ≤ isi_100 (w.dist_le_of_rare_residue_error P u) + isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E) := by
        have key : ∀ x z : (w.A.res P).M.F, dist x z ≤ isi_100 x + isi_100 z := fun x z => by
          unfold isi_100
          exact le_trans (dist_triangle _ 0 _) (by rw [dist_comm (0 : (w.A.res P).M.F) z])
        exact key _ _
      have := eq_zero_of_rat_mul_integral P
      have : 0 ≤ S⁻¹ ^ 2 := by positivity
      linarith

theorem FlatUltrafilterModel.BaseChangeCompatibility.drop {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hs : prime_family_estimate ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.EncodingSizeBounds ω S n (Sum.elim q q')) {B e : ℝ} (hB : B ≤ 4 * G)
    (he : e ≤ 3) (h : w.BaseChangeCompatibility ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.BaseChangeCompatibility ω S n a β q (B + S ^ 30) (e + 1 / S) := by
  classical
  intro X hX
  have hS : 100 ≤ S := hreg.1.1
  obtain ⟨hst, hcard, hnl⟩ := hs
  have h_loc_7619 : (Fintype.card σ : ℝ) ≤ S := by
    refine le_trans ?_ hcard
    rw [Fintype.card_sum]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
  have h_loc_8222 : prime_family_estimate ω S n a :=
    ⟨fun P hP => ⟨fun α => (hst P hP).1 (Sum.inl α), fun α m μ => (hst P hP).2 (Sum.inl α) m μ⟩, h_loc_7619, hnl⟩
  have hlo_100 : w.EncodingSizeBounds ω S n q := fun α => hq (Sum.inl α)
  obtain ⟨Y, hY, hYX⟩ := exists_independent_subset_rank_bound ((α : σ') → mem_of_coordinate_extension w.D (q' α)) hX.1
  set h_loc_6829 : (γ : σ ⊕ σ') → characteristic_locus → mem_of_coordinate_extension w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => characteristic_locus → mem_of_coordinate_extension w.D (Sum.elim q q' γ)) (fun α => X α) (fun α o => Y o α) γ with h_loc_10274
  have hU : siegel_uniformization_1 fun o γ => h_loc_6829 γ o := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv (uniform_pair_iff.2 ⟨hX, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => mem_of_coordinate_extension w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have blo_104 := h h_loc_6829 hU
  set V : σ → characteristic_locus → 𝓞 L := fun α o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o) with hV
  set V' : σ' → characteristic_locus → 𝓞 L := fun α o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (Y o α) with hV'
  have h_le_4700 : (fun γ o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (h_loc_6829 γ o)) = Sum.elim V V' := by
    funext γ
    cases γ <;> rfl
  have h_loc_6616 : (fun γ => w.conjugate_integer_family β (h_loc_6829 γ)) = Sum.elim V V' := h_le_4700
  rw [h_le_4700] at blo_104
  have htJ : w.SublatticeShiftAndTailConditions ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') := by
    have := com_125.Field.Quantitative_1.uniformization_of_encoding_bounds w (β := β) (by linarith) hreg.2.1 ⟨hst, hcard, hnl⟩ hq hU
    rwa [h_loc_6616] at this
  have htA : w.SublatticeShiftAndTailConditions ω S n a V := com_125.Field.Quantitative_1.uniformization_of_encoding_bounds w (β := β) (by linarith) hreg.2.1 h_loc_8222 hlo_100 hX
  refine FlatUltrafilterModel.prime_weight_estimate_1.drop hreg htJ htA ?_ hB he blo_104
  intro P hP
  have hSp : P ∈ w.GermExpressionBound := hreg.2.1 hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_loc_15316 : ∀ γ, 4 * ((((P : ℕ) ^ n : ℕ)) : ℝ) * S ^ 20 ≤ Sum.elim q q' γ := fun γ => by
    push_cast; exact (hq γ).2 P hP
  have hm : ∀ γ, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ => by
    have h1 := h_loc_15316 γ
    have h_le_6587 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have h0 : (0 : ℝ) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show ((((P : ℕ) ^ n : ℕ)) : ℝ) ≤ Sum.elim q q' γ by nlinarith)
  obtain ⟨Θ, h_exists_23, h_loc_4668, h_loc_6527, E, Q, dec, -, h_mem_1416, h_le_784, h_loc_19229, h_loc_19599⟩ :=
    com_125.Field.Quantitative_1.uniformization_of_indep_local w (β := β) hX hY.1 hYX.symm hSp (n := n) fun α => hm (Sum.inl α)
  letI := h_exists_23
  letI := h_loc_4668
  letI := h_loc_6527
  have h_loc_1884 : siegel_uniformization_1 fun o α => E α o := siegel_uniformization_fst_of_prod h_le_784
  have h_loc_12555 : Indep (fun o α => Y o α) (exi_114 (fun o α => X α o) (fun o α => E α o)) :=
    h_loc_19229.symm.mono (fun o o' h => h) fun o o' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  obtain ⟨scale_eq_1, h_arg_11141, h_arg_992, h_arg_8301, E', Q', exists_weight_space_decomposition, -, h_loc_20523, h_arg_14162, h_loc_8504, h_loc_14774⟩ :=
    com_125.Field.Quantitative_1.uniformization_of_indep_local w (β := β) (X := fun α o => Y o α) hY (hX.1.exi_114 h_loc_1884.1) h_loc_12555 hSp (n := n)
      fun α => hm (Sum.inr α)
  letI := h_arg_11141
  letI := h_arg_992
  letI := h_arg_8301
  have h_loc_749 : siegel_uniformization_1 fun o α => E' α o := siegel_uniformization_fst_of_prod h_arg_14162
  have h_loc_21382 : observable_relation (fun o α => E' α o)
      (fun o => ((fun α => Y o α), (fun α => E' α o), (fun α => Q' α o))) := fun o o' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  have h_loc_17983 : Indep (fun o α => E α o) (fun o α => E' α o) :=
    (h_loc_8504.mono h_loc_21382 fun o o' h => congrArg Prod.snd h).symm
  refine ⟨E, E', ⟨siegel_uniformization_sum_elim h_loc_1884 h_loc_749 h_loc_17983, ?_⟩, ?_⟩
  · rintro (α | α)
    · refine le_trans (ResidueSums.event_functional_mono (B := fun o => X α o ≠ dec α (E α o, Q α o)) fun o ho heq => ho ?_)
        ((h_loc_19599 α).trans (ratio_le_local_lifting_1 hS (h_loc_15316 (Sum.inl α))))
      show E α o = w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o))
      rw [heq, h_mem_1416]
    · refine le_trans (ResidueSums.event_functional_mono (B := fun o => Y o α ≠ exists_weight_space_decomposition α (E' α o, Q' α o)) fun o ho heq => ho ?_)
        ((h_loc_14774 α).trans (ratio_le_local_lifting_1 hS (h_loc_15316 (Sum.inr α))))
      show E' α o = w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (Y o α))
      rw [heq, h_loc_20523]
  · refine h_loc_8504.mono h_loc_21382 fun o o' h => ?_
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨?_, h.2⟩
    funext α
    show exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o) = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o')
    rw [congrFun h.1 α]

end com_125.Field.Quantitative_1
