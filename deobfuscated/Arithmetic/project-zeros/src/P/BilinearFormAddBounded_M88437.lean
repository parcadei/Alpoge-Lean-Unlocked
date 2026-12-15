module
public import P.ResidueDerivationData_M23050
public import P.InvariantPairApproximationTransfer_M74242
public import P.BoxConeOfObservable_M48550
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.MatrixBoundsOfEntrywiseApprox_M14974

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem nonnegative_family_bound_add_pointwise {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (hb : com_125.nonnegative_function_family_bound n b) :
    com_125.nonnegative_function_family_bound n (a + b) := by
  obtain ⟨parabolic_automorphism_of_scale, ⟨A, hA⟩, h_arg_10855, hza⟩ := ha
  obtain ⟨hmb, ⟨B, hB⟩, h_arg_1783, hzb⟩ := hb
  refine ⟨fun j => (parabolic_automorphism_of_scale j).add (hmb j), ⟨A + B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hA j μ) (hB j μ)
  · simp only [Pi.add_apply]; exact add_le_add (h_arg_10855 j μ) (h_arg_1783 j μ)
  · funext μ; simp [hza j hj, hzb j hj]

private theorem nonnegative_family_bound_smul_1 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (t : ℝ≥0) :
    com_125.nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem ball_bound_add_1 {a b : ℕ → ℝ → ℝ≥0} (ha : transfer_invariant_valuation_predicate.is_ball_bound a) (hb : transfer_invariant_valuation_predicate.is_ball_bound b) :
    transfer_invariant_valuation_predicate.is_ball_bound (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

private theorem ball_bound_smul {a : ℕ → ℝ → ℝ≥0} (ha : transfer_invariant_valuation_predicate.is_ball_bound a) (t : ℝ≥0) :
    transfer_invariant_valuation_predicate.is_ball_bound (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

private theorem half_mul_add_le {x y t : ℝ≥0} (hx : x ≤ t) (hy : y ≤ t) : (1 / 2 : ℝ≥0) * (x + y) ≤ t := by
  rw [← NNReal.coe_le_coe]
  have hx' : (x : ℝ) ≤ t := NNReal.coe_le_coe.2 hx
  have hy' : (y : ℝ) ≤ t := NNReal.coe_le_coe.2 hy
  push_cast
  linarith

private theorem exists_large_modulus {q : ℕ} [NeZero q] {T : ℝ} (hT : 2 ≤ T)
    (hq : Real.log q ≤ T ^ (1 / 2000 : ℝ))
    (log_terms_le_fractional_powers : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  set s := T ^ (1 / 2000 : ℝ) with hs
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_mem_894 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have h_loc_4601 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set M := max ((q : ℝ) * T ^ 10) (Real.exp s) with hM
  have hM1 : 1 ≤ M := le_trans (by nlinarith) (le_max_left _ _)
  have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  refine ⟨⌈M⌉₊, ?_, le_trans (le_max_left _ _) hceil, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌈M⌉₊ by linarith)
  · have h1 : Real.exp s ≤ (⌈M⌉₊ : ℝ) := le_trans (le_max_right _ _) hceil
    have h2 := Real.log_le_log (Real.exp_pos s) h1
    rwa [Real.log_exp] at h2
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ M)
      linarith
    have hcpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
    have h_le_2254 : Real.log M ≤ s + 10 * Real.log T := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp s) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]
        linarith
      · rw [hM, max_eq_left h, Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by positivity), Real.log_pow]
        push_cast
        linarith
    have h2 : Real.log 2 ≤ 11 * Real.log T := by
      have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
      linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ T ^ (1 / 1000 : ℝ) := by linarith

private theorem sum_character_unit_1 (u : w.A.M.F) : prime_power_fiber_scaling_finset_sum Finset.univ (fun _ : Unit => u) = u := by
  unfold prime_power_fiber_scaling_finset_sum
  simp [box_zero_eq_top]

private theorem bilinear_form_add_bounded {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (hX' : siegel_uniformization_1 X') (hI : Indep X' Z)
    {b c a d : w.A.M.F} (hb : b ∈ parameter_fiber_set w.A X') (hc : c ∈ parameter_fiber_set w.A X') (ha : bou_100 Z a)
    (hd : bou_100 Z d) : matrix_family_bilinear_form (b ⊞₂ a) (c ⊞₂ d) = matrix_family_bilinear_form b c + matrix_family_bilinear_form a d := by
  have hF : joint_observable_condition (fun _ : Unit => X') := ⟨fun _ => hX'.1, fun c => by
    simp only [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun h => h (), fun h α => by cases α; exact h⟩⟩
  have hI' : Indep (fun ω (_ : Unit) => X' ω) Z :=
    Indep.mono hI (fun ω ω' h => by funext _; exact h) (fun _ _ h => h)
  obtain ⟨-, -, h, -⟩ := independent_box_cone_estimate (W := w.A.toNormalizedMeasureAction) (Z := fun _ : Unit => X') (Z' := Z) hF hI'
    (fun _ => box_cone_of_observable w.A X') (fun _ y hy => ⟨mem_polar_cone_of_action_eq_zero hy.2, hy.1⟩)
    (x := fun _ => b) (x' := fun _ => c) (fun _ => hb) (fun _ => hc) ha hd
  simpa [sum_character_unit_1] using h


private theorem bounded_parameter_sum_2 {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (hX' : siegel_uniformization_1 X') (hI : Indep X' Z)
    {A B C D : w.A.M.F} (coordinate_transform : B ∈ parameter_fiber_set w.A X') (tot_100 : C ∈ parameter_fiber_set w.A X') (transformed_component : bou_100 Z A)
    (specialize_bivariate_coeffs_2 : bou_100 Z D) : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := by
  have cN : B ⊞₂ C ∈ parameter_fiber_set w.A X' := (box_cone_of_observable w.A X').box _ coordinate_transform _ tot_100
  have complexity_functional_splitting : bou_100 Z (A ⊞₂ D) := ModularMeasures.exists_uniform_witt_bound_1 transformed_component specialize_bivariate_coeffs_2
  rw [binary_sum_comm A B]
  have h_loc_12848 : matrix_family_bilinear_form (B ⊞₂ A) (C ⊞₂ D) = matrix_family_bilinear_form B C + matrix_family_bilinear_form A D := bilinear_form_add_bounded hX' hI coordinate_transform tot_100 transformed_component specialize_bivariate_coeffs_2
  have h_loc_10147 : matrix_family_bilinear_form (B ⊞₂ A) (B ⊞₂ A) = matrix_family_bilinear_form B B + matrix_family_bilinear_form A A := bilinear_form_add_bounded hX' hI coordinate_transform coordinate_transform transformed_component transformed_component
  have h_loc_14073 : matrix_family_bilinear_form (C ⊞₂ D) (C ⊞₂ D) = matrix_family_bilinear_form C C + matrix_family_bilinear_form D D := bilinear_form_add_bounded hX' hI tot_100 tot_100 specialize_bivariate_coeffs_2 specialize_bivariate_coeffs_2
  have h_loc_5293 : matrix_family_bilinear_form ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) =
      matrix_family_bilinear_form (B ⊞₂ C) (B ⊞₂ C) + matrix_family_bilinear_form (A ⊞₂ D) (A ⊞₂ D) := bilinear_form_add_bounded hX' hI cN cN complexity_functional_splitting complexity_functional_splitting
  have h_loc_4716 : matrix_family_bilinear_form ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) = matrix_family_bilinear_form (B ⊞₂ C) B + matrix_family_bilinear_form (A ⊞₂ D) A :=
    bilinear_form_add_bounded hX' hI cN coordinate_transform complexity_functional_splitting transformed_component
  have h_loc_14214 : matrix_family_bilinear_form ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (C ⊞₂ D) = matrix_family_bilinear_form (B ⊞₂ C) C + matrix_family_bilinear_form (A ⊞₂ D) D :=
    bilinear_form_add_bounded hX' hI cN tot_100 complexity_functional_splitting specialize_bivariate_coeffs_2
  have hRT := MetricCone.pairing_box_add_of_opposite ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) (C ⊞₂ D)
  have nN := MetricCone.norm_add_sq_1 B C
  have scale_cutoff_1 := MetricCone.norm_add_sq_1 A D
  have coordinate_not_mem := MetricCone.norm_add_sq_1 (B ⊞₂ A) (C ⊞₂ D)
  have ist_101 := MetricCone.pairing_box_add_of_opposite B B C
  have ite_101 := MetricCone.pairing_box_add_of_opposite C B C
  have ite_102 := MetricCone.pairing_box_add_of_opposite A A D
  have fou_104 := MetricCone.pairing_box_add_of_opposite D A D
  have shifted_commutator_sandwich_eq_zero := MetricCone.matrix_family_pairing_comm (B ⊞₂ C) B
  have mul_106 := MetricCone.matrix_family_pairing_comm (B ⊞₂ C) C
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := MetricCone.matrix_family_pairing_comm (A ⊞₂ D) A
  have scaled_product_le_scaled_sq := MetricCone.matrix_family_pairing_comm (A ⊞₂ D) D
  have connected_invariant_open_comparison := MetricCone.matrix_family_pairing_comm C B
  have card_orthogonal_set_le := MetricCone.matrix_family_pairing_comm D A
  have differential_generating_system_seven := MetricCone.matrix_family_pairing_comm ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have s1 := MetricCone.pairing_self_eq_norm_sq (B ⊞₂ A)
  have s2 := MetricCone.pairing_self_eq_norm_sq (C ⊞₂ D)
  have mul_vec_eq_zero_of_det_ne_zero := MetricCone.pairing_self_eq_norm_sq ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have determinant_product_equations_of_pos := MetricCone.pairing_self_eq_norm_sq (B ⊞₂ C)
  have det_102 := MetricCone.pairing_self_eq_norm_sq (A ⊞₂ D)
  have dominates_ackermann_of_graded_generators := MetricCone.pairing_self_eq_norm_sq A
  have inv_seven_mem_valuation_subring := MetricCone.pairing_self_eq_norm_sq B
  have h_loc_5823 := MetricCone.pairing_self_eq_norm_sq C
  have h_loc_2295 := MetricCone.pairing_self_eq_norm_sq D
  have hsq : dist ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_symm_integral]
    linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := (B ⊞₂ A) ⊞₂ (C ⊞₂ D)) (y := (B ⊞₂ C) ⊞₂ (A ⊞₂ D))])


private theorem residue_moment_transfer (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam)
    {h_loc_22486 : ResidueCellEstimate w sc q p} {h_arg_10995 : ResidueCellEstimate w sc q ((1 - lam) • g)} {ζ : ResidueCellEstimate w sc q (p + (1 - lam) • g)}
    (h_loc_16132 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_22486) (h_arg_464 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_10995) (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ) {Z : characteristic_locus → ZMod q} (int_109 : siegel_uniformization_1 Z) :
    dist (h_loc_22486.Y Z ⊞₂ h_arg_10995.Y Z) (ζ.Y Z) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
  obtain ⟨sp, sg, -, -⟩ := H.concatenate_intervals
  obtain ⟨sum_vanishes_iff_on_uniqueness_sets, tg, -, -⟩ := H.tiles
  have key : ∀ j μ, p j μ + (1 - lam) * g j μ ≤ top j μ := fun j μ =>
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.standard_growth_le j μ) (zero_le : (0 : ℝ≥0) ≤ 1 - lam))) (H.le_top j μ)
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (key j μ)
  have hcg : ∀ j μ, (1 - lam) * g j μ ≤ top j μ := fun j μ => le_trans le_add_self (key j μ)
  have rat_cast_single_one := nonnegative_family_bound_smul_1 sg (1 - lam)
  have h_loc_18117 := ball_bound_smul tg (1 - lam)
  have sum_fun_sum_type := nonnegative_family_bound_add_pointwise sp rat_cast_single_one
  have tsum := ball_bound_add_1 sum_vanishes_iff_on_uniqueness_sets h_loc_18117
  have S0 := H.exists_uniform_prime_thresholds p sp sum_vanishes_iff_on_uniqueness_sets hp
  have S1 := H.exists_uniform_prime_thresholds ((1 - lam) • g) rat_cast_single_one h_loc_18117 (fun j μ => by simpa using hcg j μ)
  have paired_coordinate_locus_1 := H.exists_uniform_prime_thresholds (p + (1 - lam) • g) sum_fun_sum_type tsum (fun j μ => by simpa using key j μ)
  have TypeARootRelations := H.exists_uniform_prime_thresholds ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) (nonnegative_family_bound_smul_1 sum_fun_sum_type _)
    (ball_bound_smul tsum _) (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact half_mul_add_le (hp j μ) (hcg j μ))
  have binary_relation_polynomials := H.exists_uniform_prime_thresholds ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + p))
    (nonnegative_family_bound_smul_1 (nonnegative_family_bound_add_pointwise sum_fun_sum_type sp) _) (ball_bound_smul (ball_bound_add_1 tsum sum_vanishes_iff_on_uniqueness_sets) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact half_mul_add_le (key j μ) (hp j μ))
  have obs_100 := H.exists_uniform_prime_thresholds ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + (1 - lam) • g))
    (nonnegative_family_bound_smul_1 (nonnegative_family_bound_add_pointwise sum_fun_sum_type rat_cast_single_one) _) (ball_bound_smul (ball_bound_add_1 tsum h_loc_18117) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact half_mul_add_le (key j μ) (hcg j μ))
  have hlo_156 : (2 : ℝ) ≤ 10 ^ 5000 := le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := le_trans hlo_156 H.exists_small_power_specialization.1
  obtain ⟨Q, h_ne_zero_368, hQq, h_loc_8283, h_le_947⟩ := exists_large_modulus (q := q) polynomial_relation_iff H.augmented_variable H.log_terms_le_fractional_powers
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  obtain ⟨h_arg_7384, h_arg_10096⟩ := TypeARootRelations.2.1
  obtain ⟨h_arg_10906, h_arg_1540⟩ := binary_relation_polynomials.2.1
  obtain ⟨h_arg_3702, h_arg_199⟩ := obs_100.2.1
  have h_loc_19040 := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.invariant_pair_approximation_transfer hQq h_le_947 H.exists_small_power_specialization (S0.1 Q h_loc_8283 h_le_947).some (S1.1 Q h_loc_8283 h_le_947).some
    (paired_coordinate_locus_1.1 Q h_loc_8283 h_le_947).some (TypeARootRelations.1 Q h_loc_8283 h_le_947).some h_arg_10096 (binary_relation_polynomials.1 Q h_loc_8283 h_le_947).some h_arg_1540
    (obs_100.1 Q h_loc_8283 h_le_947).some h_arg_199 h_loc_16132 h_arg_464 hζ
  exact h_loc_19040 Z int_109

theorem residue_moment_add_scaled (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam)
    {h_loc_22486 : ResidueCellEstimate w sc q p} {h_arg_12674 : ResidueCellEstimate w sc q' ((1 - lam) • g')} {h_arg_10995 : ResidueCellEstimate w sc q ((1 - lam) • g)}
    {ζ : ResidueCellEstimate w sc q (p + (1 - lam) • g)}
    (h_loc_16132 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_22486) (h_arg_2282 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_12674) (h_arg_464 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_10995) (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    ∀ v : w.A.M.F, bou_100 Z v → v.mul_volume_ball_le_lintegral_of_circle_average = 0 →
      matrix_family_bilinear_form (h_loc_22486.Y Z ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂ (h_arg_12674.Y X' ⊞₂ h_arg_10995.Y Z)) v ≤ matrix_family_bilinear_form (ζ.Y Z) v + prime_power_residue_family_condition.neg_mul_error_bound sc 2 * isi_100 v := by
  classical
  intro v wed_100 h_arg_6618
  have int_109 : siegel_uniformization_1 Z := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_11117
  have hX' : siegel_uniformization_1 X' := FiniteMeasureModels.uniformization_right h_loc_11117
  have hI : Indep X' Z := (((uniform_pair_iff).1 h_loc_11117).2.2).symm
  set A := h_loc_22486.Y Z with h_arg_14139
  set B := lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' with h_arg_4920
  set C := h_arg_12674.Y X' with h_loc_13171
  set D := h_arg_10995.Y Z with h_arg_1973
  have K := box_cone_of_observable w.A X'
  have coordinate_transform : B ∈ parameter_fiber_set w.A X' := ⟨ModularMeasures.bounded_and_zero_smul (bounded_parameter_set_of_loc hX'.1) lam, ExtendedRiemannHypothesis_1.Inv_100.projection_coloring_eq_zero lam X' hX'⟩
  have tot_100 : C ∈ parameter_fiber_set w.A X' := ⟨h_arg_12674.fix X' hX', h_arg_12674.mean X' hX'⟩
  have cN : B ⊞₂ C ∈ parameter_fiber_set w.A X' := K.box _ coordinate_transform _ tot_100
  have transformed_component : bou_100 Z A := h_loc_22486.fix Z int_109
  have specialize_bivariate_coeffs_2 : bou_100 Z D := h_arg_10995.fix Z int_109
  have complexity_functional_splitting : bou_100 Z (A ⊞₂ D) := ModularMeasures.exists_uniform_witt_bound_1 transformed_component specialize_bivariate_coeffs_2
  have hT : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := bounded_parameter_sum_2 hX' hI coordinate_transform tot_100 transformed_component specialize_bivariate_coeffs_2
  have height_bound_prod : matrix_family_bilinear_form (A ⊞₂ B ⊞₂ (C ⊞₂ D)) v = matrix_family_bilinear_form (A ⊞₂ D) v := by
    rw [hT]
    have h := bilinear_form_add_bounded hX' hI cN K.zero complexity_functional_splitting wed_100
    have h0 : matrix_family_bilinear_form (B ⊞₂ C) (0 : w.A.M.F) = 0 := by simp [MetricCone.matrix_family_bilinear_form, MetricCone.isi_100]
    rw [binary_sum_comm (0 : w.A.M.F) v, box_zero_eq_top, h0, zero_add] at h
    exact h
  have hd : dist (A ⊞₂ D) (ζ.Y Z) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := residue_moment_transfer H h_loc_16132 h_arg_464 hζ int_109
  have hlip := MetricCone.pairing_sub_le_dist_mul_norm v (A ⊞₂ D) (ζ.Y Z)
  have hn := MetricCone.matrix_norm_nonneg v
  have hm := mul_le_mul_of_nonneg_left hd hn
  rw [height_bound_prod, MetricCone.matrix_family_pairing_comm (A ⊞₂ D) v, MetricCone.matrix_family_pairing_comm (ζ.Y Z) v]
  linarith [mul_comm (isi_100 v) (prime_power_residue_family_condition.neg_mul_error_bound sc 2)]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
