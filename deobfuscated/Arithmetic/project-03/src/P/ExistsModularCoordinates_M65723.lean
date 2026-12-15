module
public import P.FiniteScaleParameters_M19417
public import P.EvalAppendRenameRight_M50171
public import P.FiniteScaleParameters_M88361
public import P.ExistsModularCoordinates_M92858

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : w_arith.Pri_100.FiniteScaleParameters s n C₀ p)
  {T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (characteristic_locus → ZMod q) → W.M.F} (hS : HomogeneousMonomialCircuit T j δ yo)
  (hP : EquivariantAnalyticProjection T s j δ q' yo)
  (lie_representation_subquotient : ∀ Y : characteristic_locus → ZMod q', siegel_uniformization_1 Y →
    ∃ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E ∧ thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP lie_representation_subquotient
theorem _root_.w_arith.Pri_100.exists_modular_coordinates {Δ : Type} {X₁ : characteristic_locus → ZMod q} {A : characteristic_locus → Δ} {Z : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X₁) (hi : Indep X₁ A)
    (int_109 : observable_relation Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (parabolic_lie_automorphism_iff_real : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : characteristic_locus → ZMod q) (E : characteristic_locus → ZMod (p ^ n)), siegel_uniformization_1 X ∧ siegel_uniformization_1 E ∧ Indep X (exi_114 E A) ∧ Indep E (exi_114 X₁ A) ∧
      dist (yo (valuation_of_directional_difference X₁ fun ω => p * Z ω) ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j (valuation_of_directional_difference E Z))
        (yo X ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j (valuation_of_directional_difference E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j E) (yo X ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j E) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := exists_independent_subset_rank_bound (ZMod q') (hX.1.exi_114 hi.2.1)
  obtain ⟨E₀, h_loc_16118, uniformized_family_estimate⟩ := lie_representation_subquotient Y hY
  obtain ⟨E, hE, h_loc_17204, natural_computability⟩ := exists_independent_uniform_coupling (V := derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound Y)) iY (by analytic_polynomial_condition_holds_2) h_loc_16118
  have hat := natural_computability.trans uniformized_family_estimate
  have h_loc_10061 : Indep X₁ (exi_114 (exi_114 E Y) A) := (h_loc_17204.indep_pair_reassoc hi).2
  obtain ⟨h_loc_6993, iX⟩ := uniform_indep_shift_of_observable (V := fun ω => -(p * exists_uniform_adjoint_residual_bound Y ω)) hX h_loc_10061 (by analytic_polynomial_condition_holds_2)
  set X := valuation_of_directional_difference X₁ fun ω => -(p * exists_uniform_adjoint_residual_bound Y ω) with h_loc_21112
  have h_loc_11434 : Indep Y A := indep_of_observable_relation iY (coordinate_pair_relation _ _)
  have h_loc_40 : Indep E (exi_114 X₁ A) := indep_of_observable_left h_loc_17204 (observable_relation_prime_power_zero_one _ _)
  obtain ⟨h_arg_11145, -⟩ := uniform_indep_shift_of_observable hY h_loc_11434 int_109
  obtain ⟨h_arg_13848, -⟩ := uniform_indep_shift_of_observable hE (indep_of_observable_relation h_loc_40 (coordinate_pair_relation _ _)) int_109
  have wrap := (measure_lift_add_error_le hY (indep_of_observable_relation h_loc_11434 int_109) hm).trans parabolic_lie_automorphism_iff_real
  obtain ⟨det_102, determinant_product_equations_of_pos⟩ := h.equivariant_prime_family_bound 4
  obtain ⟨-, mul_vec_eq_zero_of_det_ne_zero⟩ := h.equivariant_prime_family_bound 3
  have h_loc_6162 : observable_relation (valuation_of_directional_difference Y Z) (exi_114 (exi_114 E Y) A) := fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq] at e
    simp only [valuation_of_directional_difference, e.1.2, int_109 ω ω' e.2]
  have h_loc_1805 : prime_power_residue_family_condition s (valuation_of_directional_difference E Z) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference Y Z)) := by
    refine ⟨h_arg_13848, (measure_le_add_of_cover hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [derivation_residue_set, not_not] at h₁ h₂ ⊢
    rw [h₂, valuation_of_directional_difference, h₁, Int.cast_add]
  have h_loc_23076 := hP X (valuation_of_directional_difference Y Z) (valuation_of_directional_difference E Z) (uniformization_of_pair_transform h_loc_6993 h_arg_11145 (indep_of_observable_relation iX h_loc_6162)) h_loc_1805
  have h_loc_13931 := hP X Y E (uniformization_of_pair_transform h_loc_6993 hY (indep_of_observable_relation iX (by analytic_polynomial_condition_holds_2))) ⟨hE, hat.trans (by linarith)⟩
  have back : (valuation_of_directional_difference X fun ω => p * exists_uniform_adjoint_residual_bound Y ω) = X₁ := funext fun ω => by simp [h_loc_21112, valuation_of_directional_difference]
  rw [back] at h_loc_13931
  refine ⟨X, E, h_loc_6993, hE, indep_of_observable_relation iX (by analytic_polynomial_condition_holds_2), h_loc_40, ?_, h_loc_13931⟩
  have u₁ := (uniform_indep_shift_of_observable (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [int_109 ω ω' e]).1
  have finite_index_system_data := (uniform_indep_shift_of_observable (V := fun ω => p * exists_uniform_adjoint_residual_bound (valuation_of_directional_difference Y Z) ω) h_loc_6993 iX fun ω ω' e => by
    simp only [exists_uniform_adjoint_residual_bound, h_loc_6162 ω ω' e]).1
  have up := mab_100 h.two_le_index hq hS.eqv hS.up u₁ finite_index_system_data ((event_functional_mono fun ω eva_108 hw => eva_108 (by
    simp only [valuation_of_directional_difference, h_loc_21112] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.four_mul_radius_mul_lift_le_one h.weight_pairing_le_twice_lambda.2
  have := uniform_pair_bounded_comparison (yo (valuation_of_directional_difference X₁ fun ω => p * Z ω)) (yo (valuation_of_directional_difference X fun ω => p * exists_uniform_adjoint_residual_bound (valuation_of_directional_difference Y Z) ω))
    (nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j (valuation_of_directional_difference E Z))
  linarith [dist_triangle (yo (valuation_of_directional_difference X₁ fun ω => p * Z ω) ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j (valuation_of_directional_difference E Z))
    (yo (valuation_of_directional_difference X fun ω => p * exists_uniform_adjoint_residual_bound (valuation_of_directional_difference Y Z) ω) ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j (valuation_of_directional_difference E Z))
    (yo X ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j (valuation_of_directional_difference E Z))]
include hj
theorem _root_.w_arith.Pri_100.directional_difference_distance_bound {m : ℝ} (parabolic_lie_automorphism_iff_real : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (valuation_of_directional_difference X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have h_loc_2979 : observable_relation (fun ω => V ω / p) V := by analytic_polynomial_condition_holds_2
  obtain ⟨X, E, -, successor_subspace, -, h_loc_17204, d₁, d₀⟩ := w_arith.Pri_100.exists_modular_coordinates h hq hS hP lie_representation_subquotient hX hi h_loc_2979 small parabolic_lie_automorphism_iff_real
  have sta_101 : T.G j (valuation_of_directional_difference E fun ω => V ω / p) = T.G j E := by
    refine T.congr_mod_prime_pow j hj.le _ _ (uniform_indep_shift_of_observable successor_subspace (indep_of_observable_relation h_loc_17204 (coordinate_pair_relation _ _)) h_loc_2979).1 successor_subspace fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [valuation_of_directional_difference] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [sta_101, div] at d₁
  have equivariant_filtration_assignment_of_approx := T.equivariant_filtration_of_le j hj.le
  have cancel := (indep_dist_and_assoc h_loc_17204 ((equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift E successor_subspace).smul (nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam)) (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv successor_subspace (random_variable_relation_refl _) _)
    ((hS.eqv.exists_base_coordinates_of_galois_stable_line (uniform_indep_shift_of_observable hX hi (random_variable_relation_refl V)).1).mono (by analytic_polynomial_condition_holds_2)) ((hS.eqv.exists_base_coordinates_of_galois_stable_line hX).mono (observable_relation_prime_power_zero_one _ _))).1
  rw [← cancel, binary_sum_comm _ (yo (valuation_of_directional_difference X₁ V)), binary_sum_comm _ (yo X₁)]
  linarith [dist_triangle_right (yo (valuation_of_directional_difference X₁ V) ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j E) (yo X₁ ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j E)
    (yo X ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j E)]
theorem _root_.w_arith.Pri_100.twisted_conjugacy_weight_pairing (parabolic_lie_automorphism_iff_real : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : characteristic_locus → ZMod q} {E' : characteristic_locus → ZMod (p ^ n)}
    (hu : siegel_uniformization_1 (exi_114 X₁ E')) : dist (yo (valuation_of_directional_difference X₁ fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j E')
      (yo X₁ ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hX, h_loc_3626, hi⟩ := uniform_pair_iff.1 hu
  have h_loc_2979 : observable_relation (fun ω => -exists_uniform_adjoint_residual_bound E' ω) E' := by analytic_polynomial_condition_holds_2
  obtain ⟨X, E, h_loc_6993, successor_subspace, iX, h_loc_17204, d₁, d₀⟩ := w_arith.Pri_100.exists_modular_coordinates h hq hS hP lie_representation_subquotient hX hi h_loc_2979
    (m := (p : ℝ) ^ n) (fun ω => by simpa using abs_residue_representative_le_modulus E' ω) parabolic_lie_automorphism_iff_real
  simp only [mul_neg] at d₁
  set R := nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam
  have equivariant_filtration_assignment_of_approx := T.equivariant_filtration_of_le j hj.le
  have h_loc_13662 : Indep E E' := indep_of_observable_relation h_loc_17204 (coordinate_pair_relation _ _)
  obtain ⟨uD, finite_configuration_data⟩ := uniform_indep_shift_of_observable successor_subspace h_loc_13662 h_loc_2979
  have h_le_391 : ∀ {L}, siegel_uniformization_1 L → mem_polar_cone_1 (R • T.G j L) := fun hL => (equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ hL).smul R
  have evaluate_relation_family : ∀ {L}, siegel_uniformization_1 L → bou_100 L (R • T.G j L) := fun hL => bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv hL (random_variable_relation_refl _) R
  have flat : R • T.G j (valuation_of_directional_difference E fun ω => -exists_uniform_adjoint_residual_bound E' ω) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ R • T.G j E' := by
    have := T.le_refl_1 j hj.le _ _ (uniformization_of_pair_transform uD h_loc_3626 finite_configuration_data)
    rw [show (fun ω => valuation_of_directional_difference E (fun ω => -exists_uniform_adjoint_residual_bound E' ω) ω + E' ω) = E from funext fun ω => by simp [valuation_of_directional_difference, integer_lift_mod]] at this
    rw [← smul_metric_cone_box, ← smul_metric_cone_box, this]
  have move : ∀ {X₂ : characteristic_locus → ZMod q}, siegel_uniformization_1 X₂ → Indep E (exi_114 X₂ E') →
      (yo X₂ ⊞₂ R • T.G j (valuation_of_directional_difference E fun ω => -exists_uniform_adjoint_residual_bound E' ω)) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') ∧
      (yo X₂ ⊞₂ R • T.G j E) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') := fun {X₂} finite_index_system_data i₂ => by
    have exists_map_of_commuting_action := (hS.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data).mono (observable_relation_prime_power_zero_one X₂ E')
    have fb := (evaluate_relation_family h_loc_3626).mono (coordinate_pair_relation X₂ E')
    have i₃ := (uniform_indep_shift_of_observable successor_subspace i₂ (observable_relation_trans h_loc_2979 (coordinate_pair_relation _ _))).2
    constructor
    · rw [binary_sum_comm (yo X₂), ← (indep_dist_and_assoc i₃ (h_le_391 uD) (evaluate_relation_family uD) exists_map_of_commuting_action fb).2, independent_parameter_bound i₃ (h_le_391 uD) (evaluate_relation_family uD) exists_map_of_commuting_action fb, flat,
        independent_parameter_bound i₂ (h_le_391 successor_subspace) (evaluate_relation_family successor_subspace) exists_map_of_commuting_action fb]
    · rw [binary_sum_comm (yo X₂), ← (indep_dist_and_assoc i₂ (h_le_391 successor_subspace) (evaluate_relation_family successor_subspace) exists_map_of_commuting_action fb).2]
  have u₁ := (uniform_indep_shift_of_observable (V := fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) hX hi (by analytic_polynomial_condition_holds_2)).1
  have i₁ : Indep E (exi_114 (valuation_of_directional_difference X₁ fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) E') := indep_of_observable_relation h_loc_17204 (by analytic_polynomial_condition_holds_2)
  have h_loc_13014 : Indep E (exi_114 X E') := (iX.indep_pair_reassoc h_loc_13662).2
  have e₁ := (uniform_pair_bounded_comparison _ _ (R • T.G j E')).trans d₁
  have e₀ := (uniform_pair_bounded_comparison _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move h_loc_6993 h_loc_13014).1] at e₁
  rw [(move hX h_loc_17204).2, (move h_loc_6993 h_loc_13014).2] at e₀
  have fb := (evaluate_relation_family h_loc_3626).mono (coordinate_pair_relation X₁ E')
  rw [← (indep_dist_and_assoc h_loc_17204 (h_le_391 successor_subspace) (evaluate_relation_family successor_subspace) (exists_uniform_witt_bound_1 ((hS.eqv.exists_base_coordinates_of_galois_stable_line u₁).mono (by analytic_polynomial_condition_holds_2)) fb)
    (exists_uniform_witt_bound_1 ((hS.eqv.exists_base_coordinates_of_galois_stable_line hX).mono (observable_relation_prime_power_zero_one _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
