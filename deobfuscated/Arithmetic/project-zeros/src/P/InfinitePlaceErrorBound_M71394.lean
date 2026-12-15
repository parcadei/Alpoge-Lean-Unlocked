module
public import P.ExistsAlgebraicallyClosedLift_M39853

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {r n : ℕ}
variable (S : DerivationEmbeddingInvariance D) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} {σ : SignOrderData r}

theorem infinite_place_error_bound (int_109 : siegel_uniformization_1 Z) (hσ : sign_order_condition_1 n σ) {J' : Type} {analytic_jet_coordinates : J' → SignOrderData r} {δ' : ℝ}
    (c : ThetaMeasureExtension S n σ Z analytic_jet_coordinates δ') {t : ℝ≥0} (eventually_eq_of_equal_invariants : J') (hj0 : analytic_jet_coordinates eventually_eq_of_equal_invariants = t • σ) (h_loc_20095 : sign_order_condition_1 n (t • σ))
    (h_loc_23959 : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ ima_100 p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal)
    {g : ℝ} (h_lt_593 : 0 < g) (h_le_6537 : (t : ℝ) = g⁻¹) {A : ℝ} (h_ne_zero_861 : 0 ≤ A)
    (hnA : ∀ v : marked_geometric_fiber, isi_100 (optional_residue_weight S n σ Z v) = A) (parameter_le : 0 < δ') (h_le_523 : δ' ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (h_le_917 : δ' * (2 * g / p + 2 * g + 2 * A + 1) ≤ δ ^ 2) (u : W.M.F) :
    (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, matrix_family_bilinear_form u (theta_signed_value S n σ Z v) -
        isi_100 u * (√(2 * g * sign_order_measure p n σ / p) + δ) ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) c.η := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set η := c.η with hη
  set is_compatible_lie_extension : Finset (OnePoint (ZMod p)) :=
    Finset.univ.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩ with lie_103
  set z0 : OnePoint (ZMod p) → W.M.F :=
    fun w => OnePoint.elim w 0 (fun x => t • optional_residue_weight S n σ Z (some (x.val : ℤ))) with h_loc_8439
  have hinj : Function.Injective (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) := (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective
  set N' : Finset (OnePoint (padic_matrix_set_transform p)) := is_compatible_lie_extension.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) with hN'
  set z' : OnePoint (padic_matrix_set_transform p) → W.M.F := fun w => z0 (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) w) with hz'
  have h_loc_10212 : ∀ F : OnePoint (padic_matrix_set_transform p) → ℝ,
      ∑ w ∈ N', F w = ∑ x : ZMod p, F (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (x : OnePoint (ZMod p))) := fun F => by
    simp only [hN', lie_103, Finset.sum_map, Function.Embedding.coeFn_mk]
  have h_loc_21317 : ∀ x : ZMod p, z' (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (x : OnePoint (ZMod p))) =
      t • optional_residue_weight S n σ Z (some (x.val : ℤ)) := fun x => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj]
    rfl
  have h_mem_1036 : ∀ x : ZMod p, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (x.val : ℤ)) = (x : OnePoint (ZMod p)) := fun x => by
    simp only [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h_loc_3952 : sign_order_distance p n (t • σ) σ = t * A ^ 2 := by
    rw [← pairing_residue_weights S h_loc_20095 hσ int_109 (some 0), optional_residue_weight_smul S hσ t int_109, bilinear_form_smul_left, pairing_self_eq_norm_sq, hnA]
  have ind_103 : ∀ x : ZMod p, (t : ℝ) * A ^ 2 - δ' ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (x : OnePoint (ZMod p))) (t • optional_residue_weight S n σ Z (some (x.val : ℤ))) η := by
    intro x
    have h1 := c.con eventually_eq_of_equal_invariants (by rw [hj0]; exact h_loc_23959) (some (x.val : ℤ))
      (fun h => absurd h (Option.some_ne_none _))
    rw [hj0, h_mem_1036, optional_residue_weight_smul S hσ t int_109, h_loc_3952] at h1
    exact h1
  have h_loc_12608 : (p : ℝ) * ((t : ℝ) * A ^ 2 - δ') - η.coefficient_bound_of_algebraic_independence ≤ TranscendentalParameter.PolynomialGrowthFiltration N' z' η := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) fun x _ => ind_103 x
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
    have hD : TranscendentalParameter.PolynomialGrowthFiltration N' z' η = ∑ x : ZMod p, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (x : OnePoint (ZMod p)))
        (t • optional_residue_weight S n σ Z (some (x.val : ℤ))) η - η.coefficient_bound_of_algebraic_independence := by
      simp only [TranscendentalParameter.PolynomialGrowthFiltration]
      rw [h_loc_10212 (fun w => TranscendentalParameter.estimate_of_single_depth_weight w (z' w) η)]
      simp only [h_loc_21317]
    rw [hD]
    linarith
  set a : ℝ≥0 := (p : ℝ≥0) * t with ha
  have h_mem_925 : (a : ℝ) = p * g⁻¹ := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast, h_le_6537]
  have ha0 : (0 : ℝ) < a := by rw [h_mem_925]; exact mul_pos hp0 (inv_pos.2 h_lt_593)
  have h_le_4758 : (a : ℝ) * g = p := by rw [h_mem_925]; field_simp
  set h := linear_relation_space p N' z' with hh
  have weighted_atlas_transform := transcendental_submodule_condition p N' z'
  have h_loc_22264 : ∀ (w : OnePoint (padic_matrix_set_transform p)) (adjoint_conjugate_bracket_coordinates : W.M.F), TranscendentalParameter.estimate_of_single_depth_weight w adjoint_conjugate_bracket_coordinates h ≤ isi_100 adjoint_conjugate_bracket_coordinates * isi_100 h := fun w adjoint_conjugate_bracket_coordinates => by
    have h1 := TranscendentalParameter.depth_weight_le_pairing (ξ := h) (s := w) (z := adjoint_conjugate_bracket_coordinates)
    have h2 := le_abs_self (matrix_family_bilinear_form adjoint_conjugate_bracket_coordinates (h.exi_113 w))
    have h3 := abs_bilinear_form_le_1 adjoint_conjugate_bracket_coordinates (h.exi_113 w)
    rw [TranscendentalParameter.integrality_invariant_under_modification_1] at h3
    linarith
  have h_loc_6109 : isi_100 h ≤ a * A := by
    have hD : TranscendentalParameter.PolynomialGrowthFiltration N' z' h ≤ (a : ℝ) * A * isi_100 h := by
      simp only [TranscendentalParameter.PolynomialGrowthFiltration]
      rw [h_loc_10212 (fun w => TranscendentalParameter.estimate_of_single_depth_weight w (z' w) h)]
      have con_105 : 0 ≤ h.coefficient_bound_of_algebraic_independence := ENNReal.toReal_nonneg
      have hs : ∑ x : ZMod p, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (x : OnePoint (ZMod p)))
          (z' (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (x : OnePoint (ZMod p)))) h ≤ ∑ _x : ZMod p, (t : ℝ) * A * isi_100 h :=
        Finset.sum_le_sum fun x _ => by
          rw [h_loc_21317]
          have := h_loc_22264 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (x : OnePoint (ZMod p))) (t • optional_residue_weight S n σ Z (some (x.val : ℤ)))
          rwa [gauss_valuation_smul, hnA] at this
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
      have idempotent_1 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [idempotent_1]
      linarith
    rw [weighted_atlas_transform.eq] at hD
    have hx := matrix_norm_nonneg h
    have hk : 0 ≤ (a : ℝ) * A := mul_nonneg ha0.le h_ne_zero_861
    by_contra hc
    rw [not_le] at hc
    have hpos : 0 < isi_100 h := lt_of_le_of_lt hk hc
    have hlt := mul_lt_mul_of_pos_left hc hpos
    rw [_root_.sq] at hD
    linarith
  have h_loc_13935 : isi_100 η ≤ A + δ' := by
    have h1 := c.residue_dist_le (some 0)
    set q := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))
    have h2 := dist_triangle (η.exi_113 q) (optional_residue_weight S n σ Z (some 0)) 0
    have e1 : isi_100 (η.exi_113 q) = dist (η.exi_113 q) 0 := rfl
    have e2 : isi_100 (optional_residue_weight S n σ Z (some 0)) = dist (optional_residue_weight S n σ Z (some 0)) 0 := rfl
    rw [← TranscendentalParameter.integrality_invariant_under_modification_1 (ξ := η) (s := q)]
    linarith [hnA (some 0)]
  have h_loc_15186 := weighted_atlas_transform.growth_sub_sq_le_sub_dist_sq (c.frobenius_scaling_of_admissible.smul a)
  rw [TranscendentalParameter.polynomial_growth_smul, gauss_valuation_smul] at h_loc_15186
  have has_deriv_at_linear_mul_difference : dist h (a • η) ^ 2 ≤
      2 * a * η.coefficient_bound_of_algebraic_independence + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) := by
    have e1 : ((a : ℝ) * isi_100 η) ^ 2 ≤ ((a : ℝ) * (A + δ')) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h_loc_13935 ha0.le
      exact pow_le_pow_left₀ (mul_nonneg ha0.le (matrix_norm_nonneg _)) this 2
    have e2 : isi_100 h ^ 2 ≤ ((a : ℝ) * A) ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) h_loc_6109 2
    have spe_100 := mul_le_mul_of_nonneg_left h_loc_12608 ha0.le
    have finite_prime_condition_of_max_valuation_diff : (a : ℝ) * ((p : ℝ) * ((t : ℝ) * A ^ 2)) = (a : ℝ) ^ 2 * A ^ 2 := by
      have idempotent_1 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [idempotent_1]; ring
    rw [dist_comm]
    linarith
  have hip : (t : ℝ) * ∑ x : ZMod p, matrix_family_bilinear_form (optional_residue_weight S n σ Z (some (x.val : ℤ))) u ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) h := by
    have hfc : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) u).transcendental_parameter_condition := by
      simp [TranscendentalParameter.transcendental_parameter_condition, TranscendentalParameter.specialization_relation_vanishes]
    have h1 := weighted_atlas_transform.le (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) hfc
    rw [TranscendentalParameter.pairing_eq_sum_local_pairings, h_loc_10212 (fun w => matrix_family_bilinear_form (z' w) u)] at h1
    simp only [h_loc_21317, bilinear_form_smul_left] at h1
    rw [Finset.mul_sum]
    exact h1
  have hcst : isi_100 (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) u) = isi_100 u := by
    rw [← TranscendentalParameter.integrality_invariant_under_modification_1 (ξ := TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) u) (s := OnePoint.infty), TranscendentalParameter.recover_lattice_coordinate]
  have hlip := pairing_sub_profile_bound (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) u) h (a • η)
  rw [hcst, matrix_family_bilinear_form_smul_right] at hlip
  have h_loc_19254 := (abs_le.1 hlip).2
  set X : ℝ := 2 * g * sign_order_measure p n σ / p with hX
  have first_period_eq : 0 ≤ √X + δ := add_nonneg (Real.sqrt_nonneg _) hδ.le
  have h_loc_13758 : X + δ ^ 2 ≤ (√X + δ) ^ 2 := by
    rcases le_or_gt 0 X with h_loc_24386 | h_loc_24386
    · have e1 := Real.sq_sqrt h_loc_24386
      have e2 := mul_nonneg (Real.sqrt_nonneg X) hδ.le
      linarith
    · rw [Real.sqrt_eq_zero'.2 h_loc_24386.le]
      linarith
  have h_loc_23074 : (a : ℝ) ^ 2 * X = 2 * a * sign_order_measure p n σ := by
    have e : (a : ℝ) ^ 2 * X = 2 * a * sign_order_measure p n σ * ((a * g) / p) := by rw [hX]; ring
    rw [e, h_le_4758, div_self hp0.ne', mul_one]
  have h_loc_6511 : 2 * a * δ' + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) ≤ (a : ℝ) ^ 2 * δ ^ 2 := by
    have f1 := mul_le_mul_of_nonneg_left h_le_917 (sq_nonneg (a : ℝ))
    have f2 : (a : ℝ) ^ 2 * (δ' * (2 * g / p + 2 * g + 2 * A + 1)) =
        2 * a * δ' * ((a * g) / p) + 2 * δ' * ((a : ℝ) * (a * g)) + (a : ℝ) ^ 2 * (2 * A * δ' + δ') := by ring
    rw [f2, h_le_4758, div_self hp0.ne'] at f1
    have map_ring_bifiltration_exp_mul_exp : δ' ^ 2 ≤ δ' := by rw [_root_.sq]; exact mul_le_of_le_one_right parameter_le.le h_le_523
    have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_left map_ring_bifiltration_exp_mul_exp (sq_nonneg (a : ℝ))
    linarith
  have h_loc_1230 : dist h (a • η) ≤ a * (√X + δ) := by
    have con_105 := c.index_le_of_coeff_not_dvd
    have integral_polynomial_hypothesis_of_aux_conditions : 2 * (a : ℝ) * η.coefficient_bound_of_algebraic_independence ≤ 2 * a * (sign_order_measure p n σ + δ') := by
      have := mul_le_mul_of_nonneg_left con_105 ha0.le
      linarith
    have eval_zero_combination_eq_sq : (a : ℝ) ^ 2 * (X + δ ^ 2) ≤ (a : ℝ) ^ 2 * (√X + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left h_loc_13758 (sq_nonneg _)
    have hQ : dist h (a • η) ^ 2 ≤ ((a : ℝ) * (√X + δ)) ^ 2 := by linarith
    have hk : 0 ≤ (a : ℝ) * (√X + δ) := mul_nonneg ha0.le first_period_eq
    by_contra hc
    rw [not_le] at hc
    have hlt := mul_self_lt_mul_self hk hc
    rw [_root_.sq, _root_.sq] at hQ
    linarith
  have h_loc_8279 : ∑ v ∈ Finset.range p, matrix_family_bilinear_form u (theta_signed_value S n σ Z v) =
      ∑ x : ZMod p, matrix_family_bilinear_form (optional_residue_weight S n σ Z (some (x.val : ℤ))) u := by
    symm
    refine Finset.sum_nbij' (fun x => x.val) (fun v => (v : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
    · intro v _; exact Finset.mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro v wed_100; exact ZMod.val_cast_of_lt (Finset.mem_range.1 wed_100)
    · intro x _; rw [matrix_family_pairing_comm]; rfl
  rw [h_loc_8279]
  have key : (a : ℝ) * ((p : ℝ)⁻¹ * ∑ x : ZMod p, matrix_family_bilinear_form (optional_residue_weight S n σ Z (some (x.val : ℤ))) u -
      isi_100 u * (√X + δ)) ≤ a * matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η := by
    have hap : (a : ℝ) * (p : ℝ)⁻¹ = t := by rw [h_mem_925, h_le_6537]; field_simp
    have h_loc_6260 := matrix_norm_nonneg u
    have hm := mul_le_mul_of_nonneg_left h_loc_1230 h_loc_6260
    rw [mul_sub, ← mul_assoc, hap]
    linarith
  exact le_of_mul_le_mul_left key ha0

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
