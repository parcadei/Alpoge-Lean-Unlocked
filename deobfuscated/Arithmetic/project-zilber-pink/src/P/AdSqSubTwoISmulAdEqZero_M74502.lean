module
public import P.StableUnderFiberExtension_M54745
import P.IndependenceBoundsOfModelLiftingJump_M35848
import P.AdjointRelationOfTraceSqEq_M88747

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone ResidueDistributions

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def homogeneous_frobenius_lift (ζ : IndependentSum W n) (E : Fin 2 → characteristic_locus → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def ad_sq_sub_two_i_smul_ad_eq_zero (ζ : IndependentSum W n) (E : Fin 2 → characteristic_locus → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem frobenius_lift_pair_eq (E : Fin 2 → characteristic_locus → ZMod (p ^ n)) :
    homogeneous_frobenius_lift ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v; fin_cases v <;> rfl

omit [NeZero p] in
private theorem adjoint_expression_eq_eval (E : Fin 2 → characteristic_locus → ZMod (p ^ n)) : ad_sq_sub_two_i_smul_ad_eq_zero ζ E = ζ E (independence_bounds_of_model_lifting_jump n ![2, 1]) := rfl

private theorem zeta_double_add (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    ad_sq_sub_two_i_smul_ad_eq_zero ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
  have e : (![2, 1] : Fin 2 → ℝ≥0) = Pi.single 0 1 + 1 := by
    funext v; fin_cases v <;> norm_num
  rw [adjoint_expression_eq_eval, e, lifting_jump_add, h.add _ _ _ hE, zeta_single h hE, zeta_add_eq_jump h hE]

private theorem adjoint_norm_sq_eq_five_mul (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    MetricCone.isi_100 (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← MetricCone.pairing_self_eq_norm_sq, adjoint_expression_eq_eval, pairing_jump_eq_weighted_sum h hE]
  simp [Fin.sum_univ_two]
  norm_num

theorem uniformization_residue_estimate (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    let hP := perfect_field_interpolant p (integral_block_form _) (homogeneous_frobenius_lift ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) ^ 2 ≤ 5 * (n * κ) - MetricCone.isi_100 hP ^ 2 := by
  intro hP
  have h_loc_9884 : PrimeLocalAnalysis.siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 (E 0) (E 1)) :=
    PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hE (finTwoArrowEquiv _)
  have three := triple_pairing_identity W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  simp only at three
  rw [zeta_add_absorption h h_loc_9884, ← frobenius_lift_pair_eq] at three
  have sup := pairing_box_add_of_opposite hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← zeta_double_add h hE] at sup
  have le : MetricCone.isi_100 hP ^ 2 ≤ MetricCone.matrix_family_bilinear_form hP (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) := by
    rw [MetricCone.matrix_family_pairing_comm hP, MetricCone.matrix_family_pairing_comm hP] at sup
    exact three.trans sup
  rw [MetricCone.dist_sq_eq_symm_integral, adjoint_norm_sq_eq_five_mul h hE]
  linarith

private def prime_exponent_triple (q l₁ l₂ : ℕ) : Fin 3 → characteristic_locus → ℕ := ![stable_under_fiber_extension q l₁, fun ω => stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω, stable_under_fiber_extension q l₂]

private theorem fiber_extension_sum {q l₁ l₂ : ℕ} (v : Fin 3) :
    PrimeLocalAnalysis.observable_relation (prime_exponent_triple q l₁ l₂ v) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [prime_exponent_triple, e₁, e₂]

private theorem local_trace_pair (q l₁ l₂ : ℕ) : PrimeLocalAnalysis.Loc (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) := ⟨_, depends_on_pair_union⟩

omit [NeZero p] in
private theorem local_measure_eq_scaled_pair_sum {q l₁ l₂ : ℕ} :
    local_measure_element W l q l₁ l₂ = scaled_pair_sum W (3 / 2 * l) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) := rfl

private def shift (E : Fin 2 → characteristic_locus → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : characteristic_locus) : ZMod (p ^ n) :=
  E α ω + ![(stable_under_fiber_extension q l₁ ω : ZMod (p ^ n)), stable_under_fiber_extension q l₂ ω] α

omit [Fact p.Prime] in
private theorem zeta_linear_combination_relation {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) (v : Fin 3) :
    siegel_uniformization_1 (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) ∧
      PrimeLocalAnalysis.observable_relation (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (fun ω α => E α ω) := by
  have u := PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 hE
  fin_cases v
  · exact ⟨u.1 0, fun ω ω' e => congrFun e 0⟩
  · exact ⟨(PrimeLocalAnalysis.uniform_pair_iff.1 (ResidueDistributions.uniformization_add_left (ResidueDistributions.uniformization_pair_of_ne.1 hE))).1,
      fun ω ω' e => by
        have e₀ : E 0 ω = E 0 ω' := congrFun e 0
        have e₁ : E 1 ω = E 1 ω' := congrFun e 1
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [e₀, e₁]⟩
  · exact ⟨u.1 1, fun ω ω' e => congrFun e 1⟩

omit [Fact p.Prime] in
private theorem finite_box_estimate {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂))) :
    (siegel_uniformization_1 fun ω α => shift E q l₁ l₂ α ω) ∧
      Indep (fun ω α => shift E q l₁ l₂ α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) :=
  hi.finite_polynomial_system_estimate hE fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]

omit [Fact p.Prime] in
private theorem exists_subset_shift_of_norm_le {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂))) :
    ∃ g : configuration_permutation_subgroup, (∀ α, prime_power_lift_condition_reindex g (E α) = shift E q l₁ l₂ α) ∧
      prime_power_lift_condition_reindex g (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) = PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂) := by
  obtain ⟨g, h₁, h₂⟩ := PrimeLocalAnalysis.exists_reindex_of_indep hE hi fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun h₁ ω) α, h₂⟩

private theorem inner_zeta_shift (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂))) :
    MetricCone.matrix_family_bilinear_form (zeta ζ (E 0)) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) = 2 * (n * κ) := by
  have e := orthogonal_pairing_add h hE hi (zero_observable_bounded _) (bounded_observable_scaled_pair_sum (3 / 2 * l) (local_trace_pair q l₁ l₂))
    (independence_bounds_of_model_lifting_jump n (Pi.single 0 1)) (independence_bounds_of_model_lifting_jump n ![2, 1])
  rw [MetricCone.box_zero_eq_top, MetricCone.bilinear_form_zero_left, add_zero, pairing_jump_eq_weighted_sum h hE, zeta_single h hE] at e
  rw [local_measure_eq_scaled_pair_sum,
    adjoint_expression_eq_eval (ζ := ζ) E, e]
  simp [Fin.sum_univ_two]

private theorem inner_zeta_add (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {Δ : Type} {A : characteristic_locus → ZMod (p ^ n)} {Z : characteristic_locus → Δ} (hA : siegel_uniformization_1 A) (h_le_1240 : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 A Z)) (c : ℝ≥0) :
    MetricCone.matrix_family_bilinear_form (zeta ζ fun ω => A ω + E 0 ω) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ scaled_pair_sum W c (PrimeLocalAnalysis.exi_114 A Z)) ≤ c * (n * κ₁) := by
  have u0 : siegel_uniformization_1 (E 0) := (PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 hE).1 0
  have i0 : Indep A (E 0) := (hi.mono (fun ω ω' e => congrFun e 0) (PrimeLocalAnalysis.FiniteMeasureModels.observable_relation_prime_power_zero_one A Z)).symm
  have finite_polynomial_system_estimate := zeta_add_absorption h (PrimeLocalAnalysis.uniform_pair_iff.2 ⟨hA, u0, i0⟩)
  have h_loc_12896 : PrimeLocalAnalysis.Loc (PrimeLocalAnalysis.exi_114 A Z) := hA.1.exi_114 h_le_1240.2.1
  have transformed_component := zeta_bounded_observable h hA (PrimeLocalAnalysis.FiniteMeasureModels.observable_relation_prime_power_zero_one A Z)
  have fL := bounded_observable_scaled_pair_sum (W := W) c h_loc_12896
  have both := orthogonal_pairing_add h hE hi transformed_component fL (independence_bounds_of_model_lifting_jump n (Pi.single 0 1)) (independence_bounds_of_model_lifting_jump n ![2, 1])
  have one := orthogonal_pairing_add h hE hi (zero_observable_bounded _) fL (independence_bounds_of_model_lifting_jump n (Pi.single 0 1)) (independence_bounds_of_model_lifting_jump n ![2, 1])
  rw [zeta_single h hE, ← adjoint_expression_eq_eval (ζ := ζ) E, zeta_scaled_pairing h hA h_le_1240] at both
  rw [zeta_single h hE, ← adjoint_expression_eq_eval (ζ := ζ) E, MetricCone.box_zero_eq_top, MetricCone.bilinear_form_zero_left, add_zero] at one
  have sup := MetricCone.pairing_box_add_of_opposite (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ scaled_pair_sum W c (PrimeLocalAnalysis.exi_114 A Z)) (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0))
  rw [finite_polynomial_system_estimate, MetricCone.binary_sum_comm (zeta ζ A), MetricCone.matrix_family_pairing_comm _ (zeta ζ (E 0) ⊞₂ _), both,
    MetricCone.matrix_family_pairing_comm _ (zeta ζ (E 0)), one, MetricCone.matrix_family_pairing_comm] at sup
  linarith

omit [NeZero p] in
private theorem dist_shifted_pair_le {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (z v ⊞₂ image_kernel_factorizations W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have theta_addition_condition_of_plane_curve : ∀ v, dist (z v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (z v ⊞₂ image_kernel_factorizations W l q l₁ l₂ v) ≤
      dist (scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (scaled_pair_sum W l (characteristic_exponents q l₁ l₂ v)) := fun v => by
    rw [period_vector_identity]
    simpa using MetricCone.dist_translate_scaled_sum (z v) (scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (z v) (scaled_pair_sum W l (characteristic_exponents q l₁ l₂ v))
  have h_loc_23124 : PrimeLocalAnalysis.Loc (fun ω => stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω) := (local_trace_pair q l₁ l₂).smooth_curve_pair_function (fiber_extension_sum 1)
  have h_loc_2338 : PrimeLocalAnalysis.Loc fun ω => (stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω) % q := h_loc_23124.comp (· % q)
  have h_loc_7251 : PrimeLocalAnalysis.H (PrimeLocalAnalysis.exi_114 (fun ω => stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω) fun ω => (stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω) % q) =
      PrimeLocalAnalysis.H (fun ω => stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω) :=
    le_antisymm (PrimeLocalAnalysis.entropy_le_of_observable h_loc_23124 fun _ _ e => by simp only [PrimeLocalAnalysis.exi_114, e])
      (PrimeLocalAnalysis.entropy_le_of_observable (h_loc_23124.exi_114 h_loc_2338) (PrimeLocalAnalysis.FiniteMeasureModels.observable_relation_prime_power_zero_one _ _))
  have carry := ResidueDistributions.entropy_sub_mod_le_log_two h_loc_23124 (q := q) fun ω => by
    have := ResidueDistributions.fiber_digit_lt_base hq l₁ ω; have := ResidueDistributions.fiber_digit_lt_base hq l₂ ω; omega
  have mid : dist (scaled_pair_sum W l fun ω => stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω) (scaled_pair_sum W l fun ω => (stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω) % q) ≤
      l * √(Real.log 2) := by
    refine (trace_height_sqrt_bound W l h_loc_23124 h_loc_2338).trans ?_
    rw [h_loc_7251, sub_self, Real.sqrt_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt carry) l.2
  rw [Fin.sum_univ_three]
  have e0 := theta_addition_condition_of_plane_curve 0
  have e1 := theta_addition_condition_of_plane_curve 1
  have e2 := theta_addition_condition_of_plane_curve 2
  simp only [prime_exponent_triple, characteristic_exponents, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, dist_self] at e0 e1 e2 ⊢
  linarith [e1.trans mid]

private theorem smul_shifted_lift (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂))) {g : configuration_permutation_subgroup}
    (hg : ∀ α, prime_power_lift_condition_reindex g (E α) = shift E q l₁ l₂ α)
    (hW : prime_power_lift_condition_reindex g (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) = PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) (v : Fin 3) :
    g • (homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) = homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v) := by
  obtain ⟨hu, hf⟩ := zeta_linear_combination_relation hE v
  have admissible_action_fixes_level_elements : prime_power_lift_condition_reindex g (prime_exponent_triple q l₁ l₂ v) = prime_exponent_triple q l₁ l₂ v := funext fun ω =>
    fiber_extension_sum v _ _ (congrFun hW ω)
  have h_loc_23124 := (local_trace_pair q l₁ l₂).smooth_curve_pair_function (fiber_extension_sum (q := q) (l₁ := l₁) (l₂ := l₂) v)
  have ind : Indep (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (prime_exponent_triple q l₁ l₂ v) := hi.mono hf (fiber_extension_sum v)
  have exists_full_root_presentation : prime_power_lift_condition_reindex g (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) =
      fun ω => ![E 0, fun ω => E 0 ω + E 1 ω, E 1] v ω + (prime_exponent_triple q l₁ l₂ v ω : ZMod (p ^ n)) := by
    have h0 := hg 0
    have h1 := hg 1
    funext ω
    have a0 := congrFun h0 ω
    have a1 := congrFun h1 ω
    simp only [prime_power_lift_condition_reindex, Function.comp_apply, shift] at a0 a1
    fin_cases v <;> simp [prime_exponent_triple, a0, a1]
    ring
  have mixed_monomial_coordinate : ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] v =
      zeta ζ (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) := by fin_cases v <;> rfl
  rw [PrimeLocalAnalysis.smul_box_add, frobenius_lift_pair_eq, scaled_pair_sum_reindex_1 W g l h_loc_23124, admissible_action_fixes_level_elements, mixed_monomial_coordinate, smul_zeta_eq_reindex h hu g, exists_full_root_presentation]
  exact zeta_add_observable_cancel h hu ind fun s : ℕ => (s : ZMod (p ^ n))

private theorem dist_shifted_measure_le (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂))) {δ : ℝ}
    (hδ : dist (perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ image_kernel_factorizations W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ δ) :
    dist (ad_sq_sub_two_i_smul_ad_eq_zero ζ (shift E q l₁ l₂) ⊞₂ local_measure_element W l q l₁ l₂) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := exists_subset_shift_of_norm_le hE hi
  have mab_100 : dist (perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ δ + l * √(Real.log 2) := by
    have exists_eval_growth_lipschitz := (interpolate_dist_and_size_le W.mass p integral_block_form_injective (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v))
      (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ image_kernel_factorizations W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p))).1.trans
      (dist_shifted_pair_le hq (homogeneous_frobenius_lift ζ E))
    linarith [dist_triangle
      (perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ image_kernel_factorizations W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂)]
  have h_loc_24484 : g • perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) =
      perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) := by
    rw [smul_perfect_field_interpolant p W g integral_block_form_injective]
    congr 1
    funext v
    exact smul_shifted_lift h hE hi hg hW v
  have h_loc_724 : g • (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) = ad_sq_sub_two_i_smul_ad_eq_zero ζ (shift E q l₁ l₂) ⊞₂ local_measure_element W l q l₁ l₂ := by
    rw [PrimeLocalAnalysis.smul_box_add, adjoint_expression_eq_eval (ζ := ζ) E, h.modular_action_equivariance E _ g hE,
      show (fun α => prime_power_lift_condition_reindex g (E α)) = shift E q l₁ l₂ from funext hg,
      ← adjoint_expression_eq_eval (ζ := ζ) (shift E q l₁ l₂), local_measure_eq_scaled_pair_sum,
      scaled_pair_sum_reindex_1 W g _ (local_trace_pair q l₁ l₂), hW]
  rw [← h_loc_724]
  have exi_200 := dist_triangle (g • (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂))
    (g • perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
    (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂)
  rw [_root_.dist_smul, h_loc_24484] at exi_200
  linarith [dist_comm (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂)
    (perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))]

private theorem ncard_range_le_place_index_pow {Z : characteristic_locus → ℕ × ℕ} {q : ℕ} (h : ∀ ω, (Z ω).1 < q ∧ (Z ω).2 < q) :
    (Set.range Z).ncard ≤ q * q := by
  have sub : Set.range Z ⊆ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro _ ⟨ω, rfl⟩
    simp [h ω]
  calc (Set.range Z).ncard ≤ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).ncard :=
        Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = q * q := by rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range]

private theorem bin_entropy_add_mul_le {π ε a : ℝ} {q : ℕ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε' : ε ≤ 1 / 2) (ha : 0 ≤ a)
    (hab : a ≤ 3 * Real.log q) : Real.binEntropy π + π * a ≤ Real.binEntropy ε + 3 * ε * Real.log q := by
  linarith [ResidueDistributions.entropy_error_le_one h0 h hε' ha hab]

private theorem local_measure_entropy_bound (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)))
    {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    MetricCone.matrix_family_bilinear_form (zeta ζ (shift E q l₁ l₂ 0)) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have scaling_factor_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have prime_algebra_of_polynomial_rows : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have Npos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hN : p ^ n ≤ q := by
    have : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; nlinarith
    exact_mod_cast this
  have h_loc_10015 : ((p ^ n : ℕ) : ℝ) / q ≤ ε := by rw [div_le_iff₀ scaling_factor_pos]; push_cast; linarith
  obtain ⟨Y, h_loc_4191, hA, h_le_1240, h_loc_17103, hpr⟩ := ResidueDistributions.exists_local_uniform_crt (N := p ^ n) hq hl hN hi
  have self_adjoint_projection_prod := hpr.trans h_loc_10015
  have h_loc_8397 := local_trace_pair q l₁ l₂
  have local_data : PrimeLocalAnalysis.Loc (PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂)) := h_loc_17103.2.1
  have hi' : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 (fun ω => (Y ω : ZMod (p ^ n)))
      (PrimeLocalAnalysis.exi_114 (fun ω => Y ω / p ^ n) (stable_under_fiber_extension q l₂))) :=
    h_loc_17103.mono (PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl _) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
  have cc : ((3 / 2 * l : ℝ≥0) : ℝ) = 3 / 2 * (l : ℝ) := by push_cast; ring
  have exact := inner_zeta_add h hE hA h_le_1240 hi' (3 / 2 * l)
  rw [cc] at exact
  have u0 : siegel_uniformization_1 (E 0) := (PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 hE).1 0
  have us : siegel_uniformization_1 (shift E q l₁ l₂ 0) := (PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 (finite_box_estimate hE hi).1).1 0
  have i0 : Indep (fun ω => (Y ω : ZMod (p ^ n))) (E 0) :=
    (hi'.mono (fun _ _ e => congrFun e 0) (PrimeLocalAnalysis.FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)).symm
  have h_loc_24666 : siegel_uniformization_1 fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω :=
    (PrimeLocalAnalysis.uniform_pair_iff.1 (ResidueDistributions.uniformization_add_left (PrimeLocalAnalysis.uniform_pair_iff.2 ⟨hA, u0, i0⟩))).1
  set B := Real.binEntropy ε + 3 * ε * Real.log q with hB
  have d₁ : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * √B := by
    refine (dist_zeta_le h us h_loc_24666).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    have e : (fun ω => shift E q l₁ l₂ 0 ω - ((Y ω : ZMod (p ^ n)) + E 0 ω)) =
        fun ω => ((stable_under_fiber_extension q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) := by
      funext ω
      simp only [shift, Matrix.cons_val_zero]
      ring
    have domain_map_condition_of_cont_diff : PrimeLocalAnalysis.Loc fun ω => ((stable_under_fiber_extension q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) :=
      (h_loc_8397.exi_114 local_data).comp fun x => ((x.1.1 : ℕ) : ZMod (p ^ n)) - (x.2.1 : ZMod (p ^ n))
    have map_polynomial_coefficients_2 : (PrimeLocalAnalysis.thi_100 fun ω => ((stable_under_fiber_extension q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) ≠ 0) ≤ ε :=
      (ResidueDistributions.event_functional_mono fun ω eva_108 heq => eva_108 (by rw [heq, sub_self])).trans self_adjoint_projection_prod
    rw [e]
    refine (PrimeLocalAnalysis.entropy_le_bin_entropy_add_mul_log domain_map_condition_of_cont_diff 0).trans (bin_entropy_add_mul_le (ResidueDistributions.frame_weight_nonneg _) map_polynomial_coefficients_2 hε' ?_ ?_)
    · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    · rw [ZMod.card]
      have : Real.log ((p ^ n : ℕ) : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast Nat.pos_of_neZero _)
        (by exact_mod_cast hN)
      linarith

  have h_loc_855 := adjoint_norm_sq_eq_five_mul h hE
  have h_le_6674 : 0 ≤ (n : ℝ) * κ := by nlinarith [sq_nonneg (MetricCone.isi_100 (ad_sq_sub_two_i_smul_ad_eq_zero ζ E))]
  have exists_extension_matrix_data := (image_kernel_norm_sq_bound W l hq hl).1
  have h_loc_3916 := Real.sq_sqrt h_le_6674
  have sq := Real.sq_sqrt prime_algebra_of_polynomial_rows
  have prime_measure_cutoff : MetricCone.isi_100 (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have exi_200 : MetricCone.isi_100 (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ MetricCone.isi_100 (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) + MetricCone.isi_100 (local_measure_element W l q l₁ l₂) := by
      have := MetricCone.dist_translate_scaled_sum (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) (local_measure_element W l q l₁ l₂) 0 0
      rwa [MetricCone.box_zero_eq_top] at this
    have a : MetricCone.isi_100 (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) ≤ 3 * √(n * κ) := by
      refine (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [h_loc_855, mul_pow, h_loc_3916]
      linarith
    have b : MetricCone.isi_100 (local_measure_element W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := by
      refine (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [exists_extension_matrix_data, mul_pow, mul_pow, sq]
      have X := mul_nonneg (sq_nonneg (l : ℝ)) prime_algebra_of_polynomial_rows
      linarith
    linarith
  have h_loc_21341 : scaled_pair_sum W (3 / 2 * l) (PrimeLocalAnalysis.exi_114 (fun ω => (Y ω : ZMod (p ^ n)))
      (PrimeLocalAnalysis.exi_114 (fun ω => Y ω / p ^ n) (stable_under_fiber_extension q l₂))) = scaled_pair_sum W (3 / 2 * l) (PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂)) := by
    unfold scaled_pair_sum
    refine congrArg _ (PrimeLocalAnalysis.valuation_matrix_eq_of_same_fibers (fun ω ω' e => ?_) fun ω ω' e => ?_)
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₂
      have v : ((Y ω : ℕ) : ZMod (p ^ n)).val = ((Y ω' : ℕ) : ZMod (p ^ n)).val := congrArg ZMod.val e₁
      simp only [ZMod.val_natCast] at v
      simp only [PrimeLocalAnalysis.exi_114, Prod.mk.injEq]
      have e₅ : Y ω / p ^ n = Y ω' / p ^ n := e₃
      exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), ← Nat.div_add_mod (Y ω') (p ^ n), e₅, v], e₄⟩
  have h_loc_18066 : (PrimeLocalAnalysis.thi_100 fun ω => PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂) ω ≠ PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂) ω) ≤ ε :=
    (ResidueDistributions.event_functional_mono fun ω eva_108 heq => eva_108 (by simp [PrimeLocalAnalysis.exi_114, heq])).trans self_adjoint_projection_prod
  have h_loc_12081 : (PrimeLocalAnalysis.thi_100 fun ω => PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂) ω ≠ PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂) ω) ≤ ε :=
    (ResidueDistributions.event_functional_mono fun ω eva_108 heq => eva_108 (by simp [PrimeLocalAnalysis.exi_114, heq])).trans self_adjoint_projection_prod
  have lq : Real.log ((q * q : ℕ) : ℝ) ≤ 3 * Real.log q := by
    push_cast
    rw [Real.log_mul scaling_factor_pos.ne' scaling_factor_pos.ne']
    linarith
  have h_le_1555 : 0 ≤ Real.log ((q * q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
  have coordinates_of_weight_operator := ncard_range_le_place_index_pow (Z := PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) fun ω =>
    ⟨ResidueDistributions.fiber_digit_lt_base hq l₁ ω, ResidueDistributions.fiber_digit_lt_base hq l₂ ω⟩
  have card_root_scale := ncard_range_le_place_index_pow (Z := PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂)) fun ω => ⟨h_loc_4191 ω, ResidueDistributions.fiber_digit_lt_base hq l₂ ω⟩
  have swap : PrimeLocalAnalysis.H (PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) (PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂))) =
      PrimeLocalAnalysis.H (PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂)) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂))) :=
    le_antisymm (PrimeLocalAnalysis.entropy_le_of_observable (local_data.exi_114 h_loc_8397) fun _ _ e => by
        simp only [PrimeLocalAnalysis.exi_114] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
      (PrimeLocalAnalysis.entropy_le_of_observable (h_loc_8397.exi_114 local_data) fun _ _ e => by
        simp only [PrimeLocalAnalysis.exi_114] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
  have t₁ := (PrimeLocalAnalysis.disagreement_log_bound h_loc_8397 local_data coordinates_of_weight_operator).trans (bin_entropy_add_mul_le (ResidueDistributions.frame_weight_nonneg _) h_loc_18066 hε' h_le_1555 lq)
  have t₂ := (PrimeLocalAnalysis.disagreement_log_bound local_data h_loc_8397 card_root_scale).trans (bin_entropy_add_mul_le (ResidueDistributions.frame_weight_nonneg _) h_loc_12081 hε' h_le_1555 lq)
  rw [← swap] at t₂
  have bounded_bilinear_relation_complexity : dist (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂)
      (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ scaled_pair_sum W (3 / 2 * l) (PrimeLocalAnalysis.exi_114 (fun ω => (Y ω : ZMod (p ^ n)))
      (PrimeLocalAnalysis.exi_114 (fun ω => Y ω / p ^ n) (stable_under_fiber_extension q l₂)))) ≤ 3 * l * √B := by
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, zero_add, h_loc_21341, local_measure_eq_scaled_pair_sum]
    refine (trace_height_sqrt_bound W _ h_loc_8397 local_data).trans ?_
    rw [cc]
    have s₁ := Real.sqrt_le_sqrt t₁
    have s₂ := Real.sqrt_le_sqrt t₂
    have : (0 : ℝ) ≤ 3 / 2 * l := by positivity
    calc 3 / 2 * (l : ℝ) * (_ + _) ≤ 3 / 2 * l * (√B + √B) := mul_le_mul_of_nonneg_left (add_le_add s₁ s₂) this
      _ = 3 * l * √B := by ring
  have q₁ := MetricCone.pairing_mixed_sub_le (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
    (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) 0
  have q₂ := MetricCone.pairing_mixed_sub_le (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂)
    (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ scaled_pair_sum W (3 / 2 * l) (PrimeLocalAnalysis.exi_114 (fun ω => (Y ω : ZMod (p ^ n)))
      (PrimeLocalAnalysis.exi_114 (fun ω => Y ω / p ^ n) (stable_under_fiber_extension q l₂))))
  simp only [MetricCone.bilinear_form_zero_right, MetricCone.bilinear_form_zero_left, sub_zero, add_zero] at q₁ q₂
  have mem_succ_of_bounded_iteration : dist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 = √(n * κ) := zeta_norm_eq_sqrt h h_loc_24666
  rw [mem_succ_of_bounded_iteration] at q₂
  have m₁ := mul_le_mul d₁ prime_measure_cutoff (MetricCone.matrix_norm_nonneg _) (by positivity)
  have m₂ := mul_le_mul_of_nonneg_left bounded_bilinear_relation_complexity (Real.sqrt_nonneg (n * κ))
  have e₁ : 0 ≤ (l : ℝ) * √B * √(n * κ) := by positivity
  have e₂ : 0 ≤ (l : ℝ) * √B * (l * √(Real.log q)) := by positivity
  have hd : dist (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) 0 = MetricCone.isi_100 (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) := rfl
  rw [hd] at q₁
  have f₁ : MetricCone.matrix_family_bilinear_form (zeta ζ (shift E q l₁ l₂ 0)) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) := by
    linarith
  have f₂ : 4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) ≤
      30 * l * √B * (√(n * κ) + l * √(Real.log q)) := by
    ring_nf
    ring_nf at e₁ e₂
    linarith
  linarith

theorem trace_bound_of_fiber_stability (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ image_kernel_factorizations W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hs, his⟩ := finite_box_estimate hE hi
  have lower := inner_zeta_shift h hs his
  have upper := local_measure_entropy_bound h hE hq hl hi hε hε'
  have four := dist_shifted_measure_le h hE hq hi hδ
  have exists_hermitian_quadratic_potential := MetricCone.pairing_mixed_sub_le (zeta ζ (shift E q l₁ l₂ 0)) 0 (ad_sq_sub_two_i_smul_ad_eq_zero ζ (shift E q l₁ l₂) ⊞₂ local_measure_element W l q l₁ l₂)
    (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂)
  simp only [MetricCone.bilinear_form_zero_left, sub_zero, add_zero] at exists_hermitian_quadratic_potential
  have mem_succ_of_bounded_iteration : dist (zeta ζ (shift E q l₁ l₂ 0)) 0 = √(n * κ) := zeta_norm_eq_sqrt h ((PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 hs).1 0)
  rw [mem_succ_of_bounded_iteration] at exists_hermitian_quadratic_potential
  have m := mul_le_mul_of_nonneg_left four (Real.sqrt_nonneg (n * κ))
  linarith

end Ari_102.number_field_zeta_condition
