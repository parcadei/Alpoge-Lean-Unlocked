module
public import P.InvariantPairApproximation_M30483
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.PrimePowerSumEqSumComponents_M87564
public import P.EventuallyNormSubFderivLeSecondVariabl_M70818
public import P.ExistsUnitBasisImage_M90820
public import P.PairingSubLeDistMulNorm_M91284

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {sc : RationalUltrascale}

theorem galois_joint_uniform_estimate {β : L ≃ₐ[ℚ] L} {q exponents : ℕ} [NeZero q] [NeZero exponents] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc β q b) (MatrixParameterBounds : w.InvariantPairApproximation sc β exponents a) {Z X : characteristic_locus → mem_of_coordinate_extension w.D q} {U₀ : characteristic_locus → mem_of_coordinate_extension w.D exponents}
    (hZU : siegel_uniformization_1 (exi_114 Z U₀)) (hX : siegel_uniformization_1 X) {τ₀ : ℝ} (h_le_5775 : 0 ≤ τ₀) (h_loc_6163 : τ₀ ≤ 1 / 4)
    (h_arg_2493 : thi_100 (fun ω => w.conjugate_integer_family β X ω ≠ w.conjugate_integer_family β Z ω + w.conjugate_integer_family β U₀ ω) ≤ τ₀)
    {distinguished_group_element adic_matrix_lifting_of_estimates wz : w.W.M.F} (hda : dist distinguished_group_element (MatrixParameterBounds.Y U₀) ≤ sc.e)
    (h_arg_9746 : dist wz (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n sc.τ E (w.conjugate_integer_family β X) →
      dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n sc.τ E (w.conjugate_integer_family β U₀) →
      dist (w.dist_le_of_rare_residue_error P (MatrixParameterBounds.Y U₀)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) ≤ sc.e)
    (h3 : dist (w.dist_le_of_rare_residue_error P wz) (w.dist_le_of_rare_residue_error P distinguished_group_element ⊞₂ w.dist_le_of_rare_residue_error P adic_matrix_lifting_of_estimates) ≤ sc.e)
    (h4 : dist (w.dist_le_of_rare_residue_error P adic_matrix_lifting_of_estimates) (witt_lift_matrix_condition (w.A.res P) Z) ≤ sc.e) :
    dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z)) ^ 2 ≤
      isi_100 (J.Y X) ^ 2 + isi_100 (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z) ^ 2 - 2 * profile_comparison sc.n b a +
        2 * (sc.e * isi_100 (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z) +
          (7 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) * (isi_100 (J.Y X) + sc.e)) := by
  obtain ⟨h_loc_8499, hlo_105, h_arg_1179⟩ := uniform_pair_iff.1 hZU
  have int_109 : Loc Z := h_loc_8499.1
  have hSp : P ∈ w.GermExpressionBound := J.generated_algebra_of_ideal_bounds hP
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h7 := sc.ω.seven_le_mem P hP
  have hlo : sc.lo ≤ (P : ℝ) := (sc.exists_computable_growth_exponent P hP).1
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_1963 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_loc_19448 _
  have hτ := sc.tau_pos
  have h_mem_1528 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_1963
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hrd : ∀ a, w.pow_100 P sc.n a = w.prime_power_reduction P hSp sc.n a := fun a => w.prime_power_sum_eq_sum_components hSp sc.n a
  obtain ⟨uni_109, h_loc_16937⟩ := w.exists_prime_power_coordinate_pair hSp (n := sc.n) (β := β) hX
  have h_le_6658 : w.prime_power_lift_condition_1 P sc.n sc.τ uni_109 (w.conjugate_integer_family β X) := h_loc_16937.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  have hρ : ∃ j, IsUnit (w.prime_power_reduction P hSp sc.n (w.is_transcendence_basis_sum_elim β j)) := by
    obtain ⟨j, hj⟩ := w.exists_unit_basis_image hSp β sc.n
    exact ⟨j, by rwa [hrd] at hj⟩
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tau_eq_1
    have he0 := sc.ramification_index_pos
    have hT := sc.hundred_le_thirtieth_power
    have h_loc_21736 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_loc_21736 (by norm_num)
    have h_loc_24669 : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have h_mem_2319 : (0 : ℝ) < exponents := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne exponents)
  have h_loc_13800 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * exponents := by
    have := MatrixParameterBounds.hat
    nlinarith
  have parabolic_lie_automorphism_iff_real : (P : ℕ) ^ sc.n ≤ exponents := by
    have h_le_6275 : sc.τ ≤ 1 := by linarith
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ exponents := by nlinarith
    exact_mod_cast this
  obtain ⟨weighted_degree, h_arg_4470, h_arg_5087, h_arg_2041⟩ :=
    com_125.Field.uniform_basis_residue_bound (w.is_transcendence_basis_sum_elim β) (w.prime_power_reduction P hSp sc.n) hρ hlo_105 int_109 h_arg_1179.symm parabolic_lie_automorphism_iff_real
  have h_loc_10781 : w.prime_power_lift_condition_1 P sc.n sc.τ weighted_degree (w.conjugate_integer_family β U₀) := by
    refine ⟨h_arg_4470, ?_⟩
    simp only [hrd]
    refine h_arg_2041.trans ?_
    rw [div_le_iff₀ h_mem_2319]
    exact h_loc_13800
  set κ : mem_of_coordinate_extension w.D q → ZMod ((P : ℕ) ^ sc.n) := fun c => w.pow_100 P sc.n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) c) with hκ
  have h_loc_24996 : observable_relation (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have h_loc_6175 : siegel_uniformization_1 fun ω => weighted_degree ω + κ (Z ω) := (ModularMeasure_3.shift h_loc_10781.1 h_arg_5087 h_loc_24996).1
  have h_loc_20222 := w.exists_derivation_over_algebraic_extension.residue_linear_combination_estimate P h7 MatrixParameterBounds.concatenate_intervals MatrixParameterBounds.le_one int_109 κ h_loc_10781.1 h_arg_5087 h_le_6658.1 h_loc_6175
  have h_loc_7832 : Loc fun ω => weighted_degree ω + κ (Z ω) - uni_109 ω :=
    ResidueSums.loc_map_two (ResidueSums.loc_map_two h_loc_10781.1.1 int_109 fun u z => u + κ z) h_le_6658.1.1 fun u v => u - v
  have hpr : thi_100 (fun ω => weighted_degree ω + κ (Z ω) - uni_109 ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : thi_100 (fun ω => weighted_degree ω + κ (Z ω) - uni_109 ω ≠ 0) ≤ thi_100 (fun ω => weighted_degree ω ≠ w.pow_100 P sc.n (w.conjugate_integer_family β U₀ ω)) +
        thi_100 (fun ω => uni_109 ω ≠ w.pow_100 P sc.n (w.conjugate_integer_family β X ω) ∨ w.conjugate_integer_family β X ω ≠ w.conjugate_integer_family β Z ω + w.conjugate_integer_family β U₀ ω) := by
      apply ResidueSums.measure_le_add_of_cover
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1, hC.2, map_add]
      simp only [hκ, FlatUltrafilterModel.conjugate_integer_family]
      abel
    have hC : thi_100 (fun ω => uni_109 ω ≠ w.pow_100 P sc.n (w.conjugate_integer_family β X ω) ∨ w.conjugate_integer_family β X ω ≠ w.conjugate_integer_family β Z ω + w.conjugate_integer_family β U₀ ω) ≤
        thi_100 (fun ω => uni_109 ω ≠ w.pow_100 P sc.n (w.conjugate_integer_family β X ω)) + thi_100 (fun ω => w.conjugate_integer_family β X ω ≠ w.conjugate_integer_family β Z ω + w.conjugate_integer_family β U₀ ω) := by
      apply ResidueSums.measure_le_add_of_cover
      intro ω hB hC' h
      rcases h with h | h
      · exact hB h
      · exact hC' h
    linarith [h_loc_10781.2, h_le_6658.2]
  have h_le_4430 : Real.log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    rw [Real.log_pow]
    have h_loc_2689 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by exact_mod_cast P.2.pos) h_loc_19448
    have := sc.log_bound_eq
    have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have h_loc_11946 := small_parameter_sqrt_bound h_loc_7832 hpr h_le_5775 h_loc_6163 hτ.le hτ1 h_le_4430
  set valuation_det_le_of_span : (w.A.res P).M.F := w.exists_derivation_over_algebraic_extension.con_100 P sc.n b uni_109
  set auxiliary_coordinate_polynomial : (w.A.res P).M.F := w.exists_derivation_over_algebraic_extension.con_100 P sc.n a uni_109 ⊞₂ witt_lift_matrix_condition (w.A.res P) Z
  set h_loc_11205 : (w.A.res P).M.F := w.exists_derivation_over_algebraic_extension.con_100 P sc.n a weighted_degree
  have hG : profile_comparison sc.n b a ≤ matrix_family_bilinear_form valuation_det_le_of_span auxiliary_coordinate_polynomial :=
    w.exists_derivation_over_algebraic_extension.local_pairing_support_formula P h7 (by exact_mod_cast hlo) MatrixParameterBounds.concatenate_intervals J.concatenate_intervals MatrixParameterBounds.supp J.supp h_le_6658.1 int_109
  set u := w.dist_le_of_rare_residue_error P (J.Y X)
  set v := w.dist_le_of_rare_residue_error P (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z)
  have hu : dist u valuation_det_le_of_span ≤ sc.e := h1 uni_109 h_le_6658
  have wed_100 : dist v auxiliary_coordinate_polynomial ≤ 7 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.dist_le_of_rare_residue_error P wz) ≤ 3 * sc.e := (w.residue_projection_nonexpansive P _ _).trans (by rw [dist_comm]; exact h_arg_9746)
    have d2 : dist (w.dist_le_of_rare_residue_error P distinguished_group_element) (h_loc_11205) ≤ 2 * sc.e := by
      have := (w.residue_projection_nonexpansive P distinguished_group_element (MatrixParameterBounds.Y U₀)).trans hda
      have := h2 weighted_degree h_loc_10781
      linarith [dist_triangle (w.dist_le_of_rare_residue_error P distinguished_group_element) (w.dist_le_of_rare_residue_error P (MatrixParameterBounds.Y U₀)) (h_loc_11205)]
    have d3 : dist (w.dist_le_of_rare_residue_error P distinguished_group_element ⊞₂ w.dist_le_of_rare_residue_error P adic_matrix_lifting_of_estimates) (h_loc_11205 ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) ≤ 3 * sc.e := by
      have := ContinuousWeights.dist_translate_scaled_sum (w.dist_le_of_rare_residue_error P distinguished_group_element) (w.dist_le_of_rare_residue_error P adic_matrix_lifting_of_estimates) (h_loc_11205) (witt_lift_matrix_condition (w.A.res P) Z)
      linarith
    have analytic_complexity_bound : dist (h_loc_11205 ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) auxiliary_coordinate_polynomial ≤ 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T :=
      h_loc_20222.trans (by linarith [h_loc_11946])
    have t1 := dist_triangle v (w.dist_le_of_rare_residue_error P wz) (w.dist_le_of_rare_residue_error P distinguished_group_element ⊞₂ w.dist_le_of_rare_residue_error P adic_matrix_lifting_of_estimates)
    have t2 := dist_triangle v (w.dist_le_of_rare_residue_error P distinguished_group_element ⊞₂ w.dist_le_of_rare_residue_error P adic_matrix_lifting_of_estimates) (h_loc_11205 ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
    have matrix_submodule_bound_combined : dist v auxiliary_coordinate_polynomial ≤ dist v (h_loc_11205 ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) +
        dist (h_loc_11205 ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) auxiliary_coordinate_polynomial := dist_triangle _ _ _
    linarith
  have h_loc_6260 : isi_100 u = isi_100 (J.Y X) := (w.projection_preserves_coordinate_and_size hSp _).2
  have h_loc_21909 : isi_100 v = isi_100 (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z) := (w.projection_preserves_coordinate_and_size hSp _).2
  have h_le_4300 : isi_100 valuation_det_le_of_span ≤ isi_100 (J.Y X) + sc.e := by
    have := dist_triangle valuation_det_le_of_span u 0
    unfold isi_100 at h_loc_6260 ⊢
    rw [dist_comm] at hu
    linarith
  have ist_101 : matrix_family_bilinear_form valuation_det_le_of_span v - matrix_family_bilinear_form u v ≤ dist valuation_det_le_of_span u * isi_100 v := pairing_sub_le_dist_mul_norm valuation_det_le_of_span u v
  have ite_101 : matrix_family_bilinear_form auxiliary_coordinate_polynomial valuation_det_le_of_span - matrix_family_bilinear_form v valuation_det_le_of_span ≤ dist auxiliary_coordinate_polynomial v * isi_100 valuation_det_le_of_span := pairing_sub_le_dist_mul_norm auxiliary_coordinate_polynomial v valuation_det_le_of_span
  rw [ContinuousWeights.matrix_family_pairing_comm auxiliary_coordinate_polynomial valuation_det_le_of_span, ContinuousWeights.matrix_family_pairing_comm v valuation_det_le_of_span] at ite_101
  have p1 : dist valuation_det_le_of_span u * isi_100 v ≤ sc.e * isi_100 (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z) := by
    rw [h_loc_21909, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold isi_100; exact dist_nonneg)
  have p2 : dist auxiliary_coordinate_polynomial v * isi_100 valuation_det_le_of_span ≤ (7 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) * (isi_100 (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul wed_100 h_le_4300 (by unfold isi_100; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := auxiliary_coordinate_polynomial)])
  have hd : dist u v ^ 2 = isi_100 u ^ 2 + isi_100 v ^ 2 - 2 * matrix_family_bilinear_form u v := by unfold matrix_family_bilinear_form; ring
  rw [hd, h_loc_6260, h_loc_21909]
  linarith

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
