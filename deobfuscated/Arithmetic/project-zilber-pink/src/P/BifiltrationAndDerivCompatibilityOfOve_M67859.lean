import P.DotProductSingletonWords_M27608
import P.ExistsColumnChoiceForDetProduct_M15701
import P.DivisorBoundMono_M58716
import P.AnalyticFamilyDerivativeBound_M15482

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.C.arithmetic_variety_condition_1
open SiegelGeometry PolynomialMatrix_4 PolynomialMatrix_4.P PolynomialMatrix_4.AnalyticDegreeBounds Matrix Complex Filter Topology Finset
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform local_component_lifting adjoint_conjugate_bracket_coordinates is_admissible_complex_matrix)
open LinearApproximation (Mie_100 WeightedIrreducibilityBounds lie_word_list_condition)
variable {g r : ℕ}

def bifiltration_and_deriv_compatibility_of_over (o : Option (right_index_finset r)) (j : Fin r) : ℝ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def rational_box_approximation_of_definable_1 (k : Option (right_index_finset r) × Bool) (T : WittCoordinateLift (g + r)) : ConjugatePeriodLattice g := cond k.2 (adjoint_conjugate_bracket_coordinates T *ᵥ aeval_preserves_congruence k.1) 0
def exists_nonarchimedean_approximation (k : Option (right_index_finset r) × Bool) (T : WittCoordinateLift (g + r)) : ℂ := cond k.2 0 (aeval_preserves_congruence k.1 ⬝ᵥ exists_diagonalizing_matrix T *ᵥ aeval_preserves_congruence k.1)

theorem fiber_sum_eq_sum_indicator (o : Option (right_index_finset r)) (j : Fin r) : aeval_preserves_congruence o j = bifiltration_and_deriv_compatibility_of_over o j := by
  cases o
  · rfl
  · simp only [aeval_preserves_congruence, bifiltration_and_deriv_compatibility_of_over, Option.elim]; split_ifs <;> rfl

theorem exists_rescaled_parameter_bounds (o : Option (right_index_finset r)) {a : Fin r → ℝ} {C : ℝ} (h0 : 0 ≤ C) (h : ∀ j, |a j| ≤ C) : |∑ j, a j * bifiltration_and_deriv_compatibility_of_over o j| ≤ 2 * C := by
  rcases o with _ | p
  · simpa [bifiltration_and_deriv_compatibility_of_over] using h0
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun j => (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0)
    fun j _ => ?_).trans (by simp [sum_add_distrib, two_mul]))
  have := h j
  show |a j * (if j = p.1.1 ∨ j = p.1.2 then 1 else 0)| ≤ (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0
  split_ifs <;> first | (rw [mul_one]; linarith) | (rw [mul_zero, abs_zero]; linarith) | tauto

theorem box {T : WittCoordinateLift (g + r)} (h : PolarizedPeriodData T) (k : Option (right_index_finset r) × Bool) : ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
    (fun i => (rational_box_approximation_of_definable_1 k T i).im) = (local_component_lifting T).map im *ᵥ α ∧ (∀ i, |(rational_box_approximation_of_definable_1 k T i).re| ≤ 2 * (g + 2) ^ 2) ∧
    |(exists_nonarchimedean_approximation k T).re| ≤ 2 * (2 * (g + 2) ^ 2) := by
  obtain ⟨-, -, h1, α, h2, h3⟩ := h
  obtain ⟨o, _ | _⟩ := k
  · refine ⟨0, by simp, by simp [rational_box_approximation_of_definable_1, funext_iff], fun i => by simp [rational_box_approximation_of_definable_1, sq_nonneg], ?_⟩
    have := exists_rescaled_parameter_bounds o (a := fun i => ∑ j, (exists_diagonalizing_matrix T i j).re * bifiltration_and_deriv_compatibility_of_over o j) (by positivity) fun i => exists_rescaled_parameter_bounds o (by positivity) fun j => h1 _ _
    simpa [exists_nonarchimedean_approximation, dotProduct, mulVec, fiber_sum_eq_sum_indicator, mul_comm (bifiltration_and_deriv_compatibility_of_over o _)] using this
  · refine ⟨α *ᵥ bifiltration_and_deriv_compatibility_of_over o, fun j => (exists_rescaled_parameter_bounds o (by norm_num) (h2 j)).trans (by norm_num), funext fun i => ?_, fun i => ?_,
      by simp [exists_nonarchimedean_approximation, sq_nonneg]⟩
    · rw [mulVec_mulVec, ← h3]
      simp [rational_box_approximation_of_definable_1, dotProduct, mulVec, fiber_sum_eq_sum_indicator]
    · simpa [rational_box_approximation_of_definable_1, dotProduct, mulVec, fiber_sum_eq_sum_indicator] using exists_rescaled_parameter_bounds o (a := fun j => (adjoint_conjugate_bracket_coordinates T i j).re) (by positivity) fun j => h1 _ _

theorem symmetric_lift_of_box (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) {T : WittCoordinateLift (g + r)} (h : PolarizedPeriodData T) (k : Option (right_index_finset r) × Bool) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(local_component_lifting T i j).im| + 1 - (exists_nonarchimedean_approximation k T).im / K ^ 2 ≤ l) :
    is_reduced_period_matrix (sym (affine_lie_morphism_of_torsion_fixed (scalar_tower_polynomial_comparison (local_component_lifting T)) ((K : ℂ)⁻¹ • rational_box_approximation_of_definable_1 k T) (exists_nonarchimedean_approximation k T / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, le_one_sub_inv_mul⟩ := box h k
  have auxiliary_polynomial_substitution_1 : sym (scalar_tower_polynomial_comparison (local_component_lifting T)) = local_component_lifting T := sym_of_symmetric h.2.1.1
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (uniform_points_of_dehomogenization_2 g _ _ _ (K⁻¹ • α)).2 (auxiliary_polynomial_substitution_1.symm ▸ h.2.1) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 K0), inv_mul_le_iff₀ K0]
    nlinarith [a3 i]
  · rw [← ofReal_pow, add_re, div_ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_div, abs_of_pos (pow_pos K0 2),
      div_le_iff₀ (pow_pos K0 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by nlinarith) K0.le]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 K0), mul_left_comm, inv_mul_le_iff₀ K0]
    nlinarith [mul_le_mul_of_nonneg_left (a1 i) (show (0 : ℝ) ≤ g + 1 by positivity)]
  · rw [auxiliary_polynomial_substitution_1, mulVec_smul, ← a2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← ofReal_inv, im_ofReal_mul, smul_eq_mul]
  · rw [← ofReal_pow, add_im, div_ofReal_im, mul_I_im, ofReal_re]
    simp only [analytic_jet_coordinates, auxiliary_polynomial_substitution_1]
    linarith

theorem polynomial_lift_preserves_property (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) {X : Type} {P : (X → ℂ) → Prop} {τ : X → invariant_forms_submodule g} {z : X → ConjugatePeriodLattice g} {w : X → ℂ}
    (h1 : ∀ p, P fun x => τ x p) (h2 : ∀ i, P fun x => z x i) (h3 : P w) (p : right_index_finset (g + 1)) :
    P fun x => affine_lie_morphism_of_torsion_fixed (τ x) (z x) (w x) p := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only [← norm_sym_entry_le _ h]
  have k := fun x => (uniform_points_of_dehomogenization_2 g (τ x) (z x) (w x) 0).1
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [(k _).1]; exact h3
  · simp only [((k _).2 _).2.1]; exact h2 _
  · simp only [((k _).2 _).1]; exact h2 _
  · rename_i i j
    obtain ⟨p, hp⟩ := exists_symmetric_entry_index (g := g) i j
    simp only [((k _).2 _).2.2, hp]; exact h1 p

variable {I : Type} [Fintype I] [DecidableEq I] {L L' : List (Mie_100 I)} {c b : ℕ}

theorem lie_word_bound_mono {b' : ℕ} (h : lie_word_bound_condition L c b) (hb : b ≤ b') : lie_word_bound_condition L c b' := fun κ _ _ n e S H P h1 => h κ n e S H P (hb.trans h1)

theorem exists_pair_satisfying_lie_constraints (adj : residue_ring_matrix_condition) (hb : 16 ≤ b) (h : lie_word_bound_condition L c b) (hL : ∀ f ∈ L, WeightedIrreducibilityBounds f) {ν : Type} [Fintype ν] (hν : Fintype.card ν ≤ b)
    {ψ : ν → polynomial_index_type_3 I} (hψ : ∀ a, admissible_polynomial_index (ψ a)) (hq : ∀ a, ∃ q q', satisfies_lie_constraints L b q ∧ satisfies_lie_constraints L b q' ∧ ∀ x, q' x ≠ 0 ∧ q' x * ψ a x = q x)
    (hE : Ext L ψ L') : lie_word_bound_condition L' (c + 1) b := by
  choose q q' bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using hq
  refine adj I L L' c b ν ψ (fun a k x => (if k = 1 then 1 else 0) * q' a x + (if k = 0 then -1 else 0) * q a x) hb h hL hν hψ
    (fun a k => lie_constraints_add (closed_under_const_mul _ (definable_formula_exists_arrays a)) (closed_under_const_mul _ (bracket_quadratic_form_le a))) (fun a x => ?_) (fun a => dense_univ.mono fun x _ => ?_) hE
  · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range, if_pos (show 1 < b + 1 by omega),
      if_pos (show 0 < b + 1 by omega), pow_one, pow_zero, mul_one, (eva_104 a x).2, neg_mul, add_neg_cancel]
  · rw [Set.mem_setOf_eq, sum_eq_single 0 (fun k _ hk => by simp [hk]) fun hk => absurd (mem_range.2 (by omega)) hk]
    simpa using (eva_104 a x).1

theorem analytic_composition_condition_3 {τ : (I → ℝ) → invariant_forms_submodule g} {s : (I → ℝ) → ConjugatePeriodLattice g} (h1 : ∀ p, admissible_polynomial_index fun x => τ x p) (h2 : ∀ k, admissible_polynomial_index fun x => s x k)
    {f : invariant_forms_submodule g × ConjugatePeriodLattice g → ℂ} (hf : ∀ x, AnalyticAt ℂ f (τ x, s x)) : (admissible_polynomial_index fun x => f (τ x, s x)) ∧ ∀ j,
      (coordinate_polynomial_transform j fun x => f (τ x, s x)) = fun x => ∑ p, coordinate_polynomial_transform j (fun x => τ x p) x * fderiv ℂ f (τ x, s x) (Pi.single p 1, 0) +
        ∑ k, coordinate_polynomial_transform j (fun x => s x k) x * fderiv ℂ f (τ x, s x) (0, Pi.single k 1) := by
  have d1 := fun (k : ℕ) => contDiff_pi.2 fun p => h1 p k
  have d2 := fun (k : ℕ) => contDiff_pi.2 fun p => h2 p k
  refine ⟨fun k => contDiff_iff_contDiffAt.2 fun x => (((hf x).contDiffAt (n := k)).restrict_scalars ℝ).comp x
    ((d1 k).prodMk (d2 k)).contDiffAt, fun j => funext fun x => ?_⟩
  have e1 := (d1 1).differentiable (by simp) x
  have e2 := (d2 1).differentiable (by simp) x
  rw [coordinate_polynomial_transform, (fderiv_complex_comp_real (T := fun x => (τ x, s x)) (hf x).differentiableAt (e1.prodMk e2) _).2, e1.fderiv_prodMk e2,
    fderiv_pi (differentiableAt_pi.1 e1), fderiv_pi (differentiableAt_pi.1 e2)]
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, ← map_add]
  refine congrArg _ (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) <;>
    simp [coordinate_polynomial_transform, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem derivative_exponential_coordinate {w : polynomial_index_type_3 I} (h : admissible_polynomial_index w) : (admissible_polynomial_index fun x => ex (w x / 2)) ∧ ∀ j,
    (coordinate_polynomial_transform j fun x => ex (w x / 2)) = fun x => Real.pi * Complex.I * (ex (w x / 2) * coordinate_polynomial_transform j w x) := by
  refine ⟨fun k => (contDiff_const.mul ((h k).div_const 2)).cexp, fun j => funext fun x => ?_⟩
  have d := (((hasDerivAt_id' (w x)).div_const 2).const_mul (2 * Real.pi * Complex.I)).cexp
  rw [coordinate_polynomial_transform, (fderiv_complex_comp_real (f := fun u => ex (u / 2)) d.differentiableAt ((h 1).differentiable (by simp) x) _).2,
    HasFDerivAt.fderiv (f := fun u => ex (u / 2)) d.hasFDerivAt]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, coordinate_polynomial_transform, ex]
  ring

theorem scale_separation_estimates_1 {M R : ℕ} (g_of_lefschetz_and_symmetric_operators : PolynomialMatrix_4.Num_100 (g + 1) M b) (hb : b ≤ R) (hr : g + r ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ r * r) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      (o + 1) * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + (o + 1) ≤ E 4 R := by
  have hR : ContainsSpecialLinear_1 R := g_of_lefschetz_and_symmetric_operators.exi_138.mono hb
  have h1 : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 + (g + 2) * 2) ≤ exists_ring_maps_with_nilpotent_images 2 (g + 1 + 8) := Nat.pow_le_pow_right two_pos (by
    show _ ≤ 2 ^ (g + 2 + 7); rw [pow_add 2 (g + 2)]; omega)
  have h3 := (refinement_mono_left (show 2 ≤ 3 by norm_num) (g + 1 + 8)).trans g_of_lefschetz_and_symmetric_operators.low
  have h4 := Nat.pow_lt_pow_left h1 two_ne_zero
  rw [pow_add, pow_mul] at h2
  have m : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (g_of_lefschetz_and_symmetric_operators.le.2.trans hb)
  have a : ∀ j, Le j R R := fun _ => Le.measure_singleton_eq_zero le_rfl
  have g1 : Le 0 R (g + 1) := Le.measure_singleton_eq_zero (g_of_lefschetz_and_symmetric_operators.standard_growth_le.trans hb)
  have r1 : Le 0 R r := Le.measure_singleton_eq_zero (by omega)
  have def_101 : Le 2 R (o + 1) := Le.add ((r1.mul r1).hei_100 ho) Le.exists_exponential_counting_parameters
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.measure_singleton_eq_zero (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero m)) Le.exists_exponential_counting_parameters : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).hei_100 hn
  exact ⟨by omega, up (valuation_comparison_of_relations hR (Le.mul Le.exists_exponential_counting_parameters ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (valuation_comparison_of_relations hR (((def_101.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (def_101.mono (k := 6))).mono)⟩

theorem differentiable_at_restricted_congruence (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) {M : ℕ} (hM : RationalMatrixFamilyBounds g M) (d : MonomialPhaseOperator g M) {v : invariant_forms_submodule g} (wed_100 : v ∈ ReductionCompatible g) :
    DifferentiableAt ℝ (fun v => local_congruence_of_intertwining M d (v, 0)) v := by
  have t : ∀ i : Option (Fin g), bounded_correction_condition (exi_136 i) := fun i => by cases i; exacts [one_satisfies_period_condition exists_eq_of_mixed_moments, bounded_correction_coordinate exists_eq_of_mixed_moments _]
  exact (((analytic_relation_transform exists_eq_of_mixed_moments M d.1).ana_103 _ (hasse_deriv_mul exists_eq_of_mixed_moments (hasse_deriv_mul exists_eq_of_mixed_moments (t d.2.1) (t d.2.2)) (bounded_correction_specialize exists_eq_of_mixed_moments 0)) _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100)).fun_div
    ((automorphic_norm_analytic exists_eq_of_mixed_moments hM 0 0).ana_103 1 (one_satisfies_period_condition exists_eq_of_mixed_moments) _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100)) (automorphic_norm_ne_zero_1 eval_sum_smul_basis hM wed_100 0)).differentiableAt.restrictScalars ℝ

theorem analytic_criterion_of_polynomial_condition (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (adj : residue_ring_matrix_condition) (cls : polynomial_method_condition) (h_loc_1412 : mv_polynomial_condition_4) : analytic_differentiability_condition_4 := by
  intro finite_list_property ch uniform_points_of_dehomogenization_2 nz coe analytic_derivative_of_continuity level_presentation_criterion lim g r M b R g_of_lefschetz_and_symmetric_operators hb hr
  classical
  have hM1 : RationalMatrixFamilyBounds (g + 1) M := ⟨g_of_lefschetz_and_symmetric_operators.low, dvd_trans ⟨16, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd⟩
  have hM : RationalMatrixFamilyBounds g M := ⟨(matrix_diff_mono 3 (by omega)).trans g_of_lefschetz_and_symmetric_operators.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization⟩ := finite_list_property.2 _ M b g_of_lefschetz_and_symmetric_operators
  obtain ⟨I, _, _, Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460, h_loc_14151⟩ := ch g r
  obtain ⟨ν, _, den, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := analytic_derivative_of_continuity g M hM
  have cs : ∀ n, Fintype.card (right_index_finset n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := scale_separation_estimates_1 g_of_lefschetz_and_symmetric_operators hb hr derivation_coordinate_eq_sum (cs r)
  have local_pair_relation : 65536 ≤ R := g_of_lefschetz_and_symmetric_operators.exi_138.mono hb
  have directional_data_of_sequence : g + 1 ≤ R := g_of_lefschetz_and_symmetric_operators.standard_growth_le.trans hb
  have conjugate_orbit_condition : M ≤ R := g_of_lefschetz_and_symmetric_operators.le.1.trans hb
  have arithmetic_compatibility_of_three_comparisons : 65536 * R ≤ R * R := Nat.mul_le_mul_right R local_pair_relation
  have spe_100 : E 3 b ≤ E 4 R := up (bound_mono_right 3 hb)
  have finite_prime_condition_of_max_valuation_diff : E 4 b ≤ E 4 R := bound_mono_right 4 hb
  have differential_control_of_integrality : E 4 R ≤ E 8 R := exp_bound_mono (by norm_num) R
  have pre_100 : Fintype.card I ≤ 2 * (R * R) := mixed_anticommutator_eq_scaled_delta.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left hr 2))
  generalize E 8 R = B' at differential_control_of_integrality ⊢
  generalize E 4 R = B at power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power spe_100 finite_prime_condition_of_max_valuation_diff differential_control_of_integrality
  choose Φ cf hΦ using level_presentation_criterion g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have auxiliary_polynomial_substitution_1 : ∀ x, sym (scalar_tower_polynomial_comparison (local_component_lifting (Y x))) = local_component_lifting (Y x) := fun x => sym_of_symmetric (h_loc_9460 x).2.1.1
  have pow_100 : ∀ x, scalar_tower_polynomial_comparison (local_component_lifting (Y x)) ∈ ReductionCompatible g := fun x => finite_list_property.1 _ _ ((auxiliary_polynomial_substitution_1 x).symm ▸ (h_loc_9460 x).2.1)
  have differentiable_at_jacobian_det : ∀ k x, (scalar_tower_polynomial_comparison (local_component_lifting (Y x)), (2 * Real.pi * Complex.I) • rational_box_approximation_of_definable_1 k (Y x)) ∈ valuation_level_ideal g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := box (h_loc_9460 x) k; ⟨pow_100 x, nz g M hM _ (pow_100 x) _ α a1 ((auxiliary_polynomial_substitution_1 x).symm ▸ a2)⟩
  have tez_100 : ∀ p, satisfies_lie_constraints (lie_word_functionals_1 I) (3 * g + 9) fun x => scalar_tower_polynomial_comparison (local_component_lifting (Y x)) p := fun p => distinguished_value_2 _ _
  have twm_100 : ∀ (z : ℂ) k i, satisfies_lie_constraints (lie_word_functionals_1 I) (3 * g + 9) fun x => (z • rational_box_approximation_of_definable_1 k (Y x)) i := fun z k i => closed_under_const_mul z (by
    obtain ⟨o, _ | _⟩ := k
    exacts [degree_bound_const _ 0, satisfies_lie_constraints_sum univ fun j => degree_bound_mul (distinguished_value_2 _ _) (degree_bound_const 0 (aeval_preserves_congruence o j))])
  have analytic_tensor_entry : ∀ k, satisfies_lie_constraints (lie_word_functionals_1 I) (3 * g + 9) fun x => exists_nonarchimedean_approximation k (Y x) := fun k => by
    obtain ⟨o, _ | _⟩ := k
    exacts [satisfies_lie_constraints_sum univ fun i => closed_under_const_mul (aeval_preserves_congruence o i) (satisfies_lie_constraints_sum univ fun j => degree_bound_mul (distinguished_value_2 _ _) (degree_bound_const 0 (aeval_preserves_congruence o j))), degree_bound_const _ 0]
  have invariant_period_coefficient : ∀ k, satisfies_lie_constraints (lie_word_functionals_1 I) (3 * g + 9) fun x => exists_nonarchimedean_approximation k (Y x) / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using closed_under_const_mul ((K : ℂ) ^ 2)⁻¹ (analytic_tensor_entry k)
  have pc := fun k a => analytic_composition_condition_3 (fun p => (valuation_bound_coordinate_transform h_loc_1412 (tez_100 p) y2).1) (fun i => (valuation_bound_coordinate_transform h_loc_1412 (twm_100 _ k i) y2).1)
    fun x => (tensor_valuation_bound a).1 _ (differentiable_at_jacobian_det k x)
  have valuation_bound_polynomial_eval := fun k => derivative_exponential_coordinate (valuation_bound_coordinate_transform h_loc_1412 (analytic_tensor_entry k) y2).1
  have hs := fun x k l h => mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments (finite_list_property.1 _ _ (symmetric_lift_of_box uniform_points_of_dehomogenization_2 (h_loc_9460 x) k (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (h_loc_1412 I (lie_word_functionals_1 I) 0 0 0 0).2.2.2.2 _ fun (a : (Option (right_index_finset r) × Bool) × MonomialPhaseOperator g M) x =>
    ex (exists_nonarchimedean_approximation a.1 (Y x) / 2) * local_congruence_of_intertwining M a.2 (scalar_tower_polynomial_comparison (local_component_lifting (Y x)), (2 * Real.pi * Complex.I) • rational_box_approximation_of_definable_1 a.1 (Y x))
  have s1 : ∀ a : (Option (right_index_finset r) × Bool) × MonomialPhaseOperator g M, admissible_polynomial_index fun x =>
      ex (exists_nonarchimedean_approximation a.1 (Y x) / 2) * local_congruence_of_intertwining M a.2 (scalar_tower_polynomial_comparison (local_component_lifting (Y x)), (2 * Real.pi * Complex.I) • rational_box_approximation_of_definable_1 a.1 (Y x)) :=
    fun a k => ((valuation_bound_polynomial_eval a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have shifted_commutator_sandwich_eq_zero := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => affine_lie_morphism_of_torsion_fixed (scalar_tower_polynomial_comparison (local_component_lifting (Y x))) ((K : ℂ)⁻¹ • rational_box_approximation_of_definable_1 k (Y x)) (exists_nonarchimedean_approximation k (Y x) / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * local_congruence_of_intertwining M d (v, 0)) _
    (fun a p => Φ a.2 (affine_lie_morphism_of_torsion_fixed (scalar_tower_polynomial_comparison (local_component_lifting (Y p.1))) ((K : ℂ)⁻¹ • rational_box_approximation_of_definable_1 a.1 (Y p.1)) (exists_nonarchimedean_approximation a.1 (Y p.1) / K ^ 2), p.2))
    (by omega) (lie_word_bound_mono t2 spe_100) matrix_submodule_bound_combined (by omega) (by
      have := (cs r).trans (Nat.mul_le_mul (show r ≤ R by omega) (show r ≤ R by omega))
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul directional_data_of_sequence directional_data_of_sequence); omega) t1 (fun p => divisor_bound_mono (polynomial_criterion_of_valuation_reduction p) spe_100) (fun t => (integral_base_of_positive_level t).2)
    (fun q k p => divisor_bound_mono (polynomial_lift_preserves_property uniform_points_of_dehomogenization_2 tez_100 (twm_100 _ k) (lie_constraints_add (invariant_period_coefficient k) (degree_bound_const _ _)) p) (by omega))
    (fun q a => ⟨closed_under_const_mul _ (satisfies_lie_constraints_sum _ fun d => closed_under_const_mul _ (divisor_bound_mono (prime_condition_of_torsion_uniformization d) finite_prime_condition_of_max_valuation_diff)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (differentiable_at_restricted_congruence exists_eq_of_mixed_moments eval_sum_smul_basis hM1 d (integral_base_of_positive_level t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := (hΦ a.2 _ _ _).1 (pow_100 x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (valuation_bound_coordinate_transform h_loc_1412 (polynomial_lift_preserves_property uniform_points_of_dehomogenization_2 tez_100 (twm_100 _ a.1) (invariant_period_coefficient a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, mem_subfield_of_algebraic_sequence.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(local_component_lifting (Y x) i j).im| + 1 - (exists_nonarchimedean_approximation k (Y x)).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((valuation_bound_coordinate_transform h_loc_1412 (distinguished_value_2 _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((valuation_bound_coordinate_transform h_loc_1412 (analytic_tensor_entry k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨valuation_of_lie_reduction_1 _ (symmetric_lift_of_box uniform_points_of_dehomogenization_2 (h_loc_9460 _) k hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := (h_loc_1412 I (lie_word_functionals_1 I) B 0 0 0).2.2.2.2 (Option (right_index_finset r) × ((MonomialPhaseOperator g M ⊕ MonomialPhaseOperator g M) ⊕ ν) ⊕ Option (right_index_finset r))
    (Sum.elim (fun a x => Sum.elim (dot_product_singleton_words M) (fun a p => (den a p)⁻¹) a.2
      (scalar_tower_polynomial_comparison (local_component_lifting (Y x)), (2 * Real.pi * Complex.I) • rational_box_approximation_of_definable_1 (a.1, true) (Y x))) fun o x => ex (exists_nonarchimedean_approximation (o, false) (Y x) / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, satisfies_lie_constraints L₁ 1 fun x => dot_product_singleton_words M a (scalar_tower_polynomial_comparison (local_component_lifting (Y x)), (2 * Real.pi * Complex.I) • rational_box_approximation_of_definable_1 (o, true) (Y x)) := by
    rintro o (a | a)
    · simpa only [rational_box_approximation_of_definable_1, exists_nonarchimedean_approximation, cond, smul_zero, show aeval_preserves_congruence (r := r) none = 0 from rfl, zero_dotProduct, x0, one_mul, dot_product_singleton_words,
        Sum.elim_inl] using a3 ((none, false), a)
    · simpa only [exists_nonarchimedean_approximation, cond, x0, one_mul, dot_product_singleton_words, Sum.elim_inr] using a3 ((o, true), a)
  have mul_106 := exists_pair_satisfying_lie_constraints adj (by omega) shifted_commutator_sandwich_eq_zero (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using polynomial_bound_by_sixth_power)
    (by
      rintro (a | o)
      exacts [(pc _ _).1, (valuation_bound_polynomial_eval _).1])
    (by
      rintro (⟨o, a | a⟩ | o)
      · exact ⟨_, _, divisor_bound_mono (m1 o a) (by omega), degree_bound_const _ 1, fun x => ⟨one_ne_zero, one_mul _⟩⟩
      · obtain ⟨⟨P, p1, p2⟩, projection_eq_of_bracket_eq_zero⟩ := deriv_eq_sub_base_value a
        exact ⟨_, _, degree_bound_const _ 1, divisor_bound_mono ((h_loc_1412 I L₁ 1 _ 0 0).2.2.2.1 _ _ P (m1 o) p1) (by omega), fun x => by
          rw [← p2 _ (differentiable_at_jacobian_det _ x)]; exact ⟨projection_eq_of_bracket_eq_zero _ (differentiable_at_jacobian_det _ x), mul_inv_cancel₀ (projection_eq_of_bracket_eq_zero _ (differentiable_at_jacobian_det _ x))⟩⟩
      · obtain ⟨z, -, hz⟩ := scaled_ratio_mem_valuation_subring g M 0 0 hM.localized_indicator_weight_sub_eq hM.exists_rescaled_parameter_bounds
        refine ⟨_, _, divisor_bound_mono (satisfies_lie_constraints_sum univ fun d => closed_under_const_mul (z d) (a3 ((o, false), d, none, none))) (by omega), degree_bound_const _ 1,
          fun x => ⟨one_ne_zero, ?_⟩⟩
        have e : (fun u : ConjugatePeriodLattice g => exi_136 none u * exi_136 none u * specialize_integer_variables 0 u) = 1 := funext fun u => by simp [exi_136, specialize_integer_variables]
        simp only [rational_box_approximation_of_definable_1, cond, smul_zero, local_congruence_of_intertwining, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (one_satisfies_period_condition exists_eq_of_mixed_moments) _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments (pow_100 x)), Sum.elim_inr]
        rw [mul_comm, P.adjoint_relation_of_local_coordinates, div_self (automorphic_norm_ne_zero_1 eval_sum_smul_basis hM (pow_100 x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  obtain ⟨is_admissible_complex_vector, hKc⟩ := cls I L₂ 14 B' (by omega) (by omega) (lie_word_list_mono (integer_ring_criterion_of_saturation (lie_word_list_mono y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show satisfies_lie_constraints L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (dot_product_singleton_words M) (fun a p => (den a p)⁻¹) a.2)
          (scalar_tower_polynomial_comparison (local_component_lifting (Y x)), (2 * Real.pi * Complex.I) • rational_box_approximation_of_definable_1 (a.1, true) (Y x)) ξ by
        obtain ⟨P, p1, p2⟩ := (tensor_valuation_bound a.2).2 ξ
        rw [funext fun x => p2 _ (differentiable_at_jacobian_det (a.1, true) x)]
        exact (h_loc_1412 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => curve_point_vanishing_of_fiber_hypotheses (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact divisor_bound_mono (lie_constraints_add (satisfies_lie_constraints_sum _ fun p => degree_bound_mul (satisfies_lie_constraints_mono c2 ((valuation_bound_coordinate_transform h_loc_1412 (tez_100 p) y2).2 j)) (d _))
        (satisfies_lie_constraints_sum _ fun i => degree_bound_mul (satisfies_lie_constraints_mono c2 ((valuation_bound_coordinate_transform h_loc_1412 (twm_100 _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(valuation_bound_polynomial_eval _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (valuation_bound_polynomial_eval (o, false)).2 j]
      exact divisor_bound_mono (closed_under_const_mul _ (degree_bound_mul (curve_point_vanishing_of_fiber_hypotheses (.inr o)) (satisfies_lie_constraints_mono c2 ((valuation_bound_coordinate_transform h_loc_1412 (analytic_tensor_entry _) y2).2 j)))) (by omega))) differential_control_of_integrality) (lie_word_bound_mono mul_106 differential_control_of_integrality)
  refine ⟨I, inferInstance, inferInstance, L₂, is_admissible_complex_vector, Y, fun x => (P.adjoint_relation_of_local_coordinates M (scalar_tower_polynomial_comparison (local_component_lifting (Y x))))⁻¹, by omega, hKc,
    continuous_matrix fun i j => ((valuation_bound_coordinate_transform h_loc_1412 (distinguished_value_2 i j) y2).1 0).continuous, h_le_4472,
    fun x => ⟨⟨(h_loc_9460 x).1, show local_component_lifting (Y x) ∈ exi_130 g from auxiliary_polynomial_substitution_1 x ▸ mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments (pow_100 x)⟩, inv_ne_zero (automorphic_norm_ne_zero_1 eval_sum_smul_basis hM (pow_100 x) 0)⟩,
    h_loc_14151 R (hM.1.trans conjugate_orbit_condition), fun i j => divisor_bound_mono (satisfies_lie_constraints_mono c2 (distinguished_value_2 i j)) (by omega), fun k => ?_⟩
  refine Eq.mp (congrArg _ (funext fun x => ?_))
    (divisor_bound_mono (degree_bound_mul (curve_point_vanishing_of_fiber_hypotheses (.inr k.1)) (curve_point_vanishing_of_fiber_hypotheses (.inl (k.1, .inl (.inr (k.2, none, none)))))) (show 1 + 1 ≤ B' by omega))
  simp only [coe g r M _ k (h_loc_9460 x).1, Sum.elim_inl, Sum.elim_inr, dot_product_singleton_words, local_congruence_of_intertwining, exi_136, Option.elim, one_mul, rational_box_approximation_of_definable_1, exists_nonarchimedean_approximation, cond]
  ring

end differentiable_function_integral_estimate.C.arithmetic_variety_condition_1
