module
public import P.BilinearOperationBound_M26065
public import P.LatticePointHeightEstimate_M82320
public import P.ProjectiveValueComparison_M47090
public import P.ThetaSignedValueReindex_M95471
public import P.PairingResidueWeights_M05742
public import P.FiniteIndexBoundsMono_M22007

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeDistribution_2
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

def finite_ball_weights_1 (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r m k : ℕ) : Fin 3 → Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  Fin.cons (fun α => indexed_ball_profile g f r m α) fun _ => fun α => finite_ball_profile_2 g f r k α

theorem finite_profile_zero (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r m k : ℕ) :
    finite_ball_weights_1 g f r m k 0 = fun α => indexed_ball_profile g f r m α := rfl

theorem ball_component_one (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r m k : ℕ) :
    finite_ball_weights_1 g f r m k 1 = fun α => finite_ball_profile_2 g f r k α := rfl

theorem ball_component_two (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r m k : ℕ) :
    finite_ball_weights_1 g f r m k 2 = fun α => finite_ball_profile_2 g f r k α := rfl

theorem nat_eq_of_zmod_eq_of_lt {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem nonnegative_family_bound_smul_3 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := ha
  refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_,
    fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
  · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]

open Classical in
theorem supported_ball_coordinate_bound {w : com_125.FlatUltrafilterModel} {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {n r m k : ℕ} (uniform_intermediate_valuation_condition_1 : m + k = r) (hn : 1 ≤ n)
    {ϖ : ℝ≥0} (hϖ : ϖ ≠ 0) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (h_loc_13194 : r < (P : ℕ))
    (h_loc_19966 : IsSaturated_1.SupportedCountingFunction (P : ℕ) n ϖ (ball_scale_bound_1 g f)) (h_loc_13532 : ∀ j μ, ball_weight_sequence g f j μ = IsSaturated_1.algebraic_independent_of_adjoin_eq_top (ball_scale_bound_1 g f) j μ)
    (hst : ∀ i α, nonnegative_function_family_bound n (finite_ball_weights_1 g f r m k i α))
    (E : characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 E) :
    ultrafilter_prime_weight n ϖ m k g f P (residue_vector_transform k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
            real_place_factor (P : ℕ) (Finset.univ.image fun i => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
              (complex_period_condition.extended_residue_parameter (w := w) P n ![0, 1, 2] marked_fiber_triple ϖ (fun i => bounded_weighted_family_estimate (marked_fiber_triple i)) 0 (finite_ball_weights_1 g f r m k) E)
              (complex_period_condition.projective_reduction_1 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set Z : characteristic_locus → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with h_arg_7554
  have int_109 : siegel_uniformization_1 Z :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.arrowCongr (Equiv.punitProd (Fin (r + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold ultrafilter_prime_weight
  rw [dif_pos h7]
  have hsub := IsSaturated_1.exists_congruent_factor_of_uniform (w.sys P h7) w.exists_int_of_linear_tests h_loc_13194 hn h_loc_19966 uniform_intermediate_valuation_condition_1 int_109 (ϖ := ϖ)
  rw [show (fun o (i : Fin (m + 1)) => residue_vector_transform k m E o ((), i)) = fun ω => IsSaturated_1.fg_adjoin_and_is_transcendence_basis r k m (Z ω) from rfl, hsub]
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have h_loc_2541 : (Finset.univ.image fun i => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)), ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, eq_comm]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : complex_period_condition.projective_reduction_1 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [complex_period_condition.projective_reduction_1]
  have hn3 : IsSaturated_1.projective_residue_finset (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold IsSaturated_1.projective_residue_finset
    simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  have h0 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  have hch : ∀ j u : Fin 3, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := nat_eq_of_zmod_eq_of_lt (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have outside_exceptional_primes : ∀ u : Fin 3, complex_period_condition.extended_residue_parameter (w := w) P n ![0, 1, 2] marked_fiber_triple ϖ (fun i => bounded_weighted_family_estimate (marked_fiber_triple i)) 0
      (finite_ball_weights_1 g f r m k) E (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * bounded_weighted_family_estimate (marked_fiber_triple u)) • optional_residue_weight (w.sys P h7) n (complex_period_condition.sign_order_of_weights 0 (finite_ball_weights_1 g f r m k u) ()) Z (marked_fiber_triple u) := by
    intro u
    have hex : ∃ i, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold complex_period_condition.extended_residue_parameter
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    simp only [Pi.zero_apply]
    unfold complex_period_condition.marked_fiber_observable
    rw [dif_pos h7, Finset.univ_unique, finset_sum_character_singleton]
  have h_loc_448 : ∀ u : Fin 3, u ≠ 0 → ((ϖ * bounded_weighted_family_estimate (marked_fiber_triple u)) • complex_period_condition.sign_order_of_weights (r := r) 0 (finite_ball_weights_1 g f r m k u) () :
      SignOrderData r) = IsSaturated_1.finite_relation_data_of_height_bound r k (ϖ • IsSaturated_1.sign_order_data_of_coefficients (m := m) (fun i => 3 * (m - i)) (ball_scale_bound_1 g f)) := by
    intro u hu
    funext i j μ
    have hi := i.isLt
    have hu' : finite_ball_weights_1 g f r m k u = fun α => finite_ball_profile_2 g f r k α := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    have hcu : bounded_weighted_family_estimate (marked_fiber_triple u) = 3 := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    rw [hu', hcu]
    · by_cases hik : (i : ℕ) < k
      · have h1 : ¬ (k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m) := fun h => by omega
        simp only [complex_period_condition.sign_order_of_weights, Pi.smul_apply, smul_eq_mul, finite_ball_profile_2, if_pos hik, IsSaturated_1.finite_relation_data_of_height_bound, dif_neg h1,
          Pi.zero_apply, mul_zero]
      · have h1 : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m := ⟨by omega, by omega⟩
        simp only [complex_period_condition.sign_order_of_weights, Pi.smul_apply, smul_eq_mul, finite_ball_profile_2, if_neg hik, IsSaturated_1.finite_relation_data_of_height_bound, dif_pos h1,
          IsSaturated_1.sign_order_data_of_coefficients, nsmul_eq_mul, h_loc_13532, add_zero]
        rw [show m - ((i : ℕ) - k) = r - (i : ℕ) by omega]
        simp
        push_cast
        ring
  have h_loc_5537 : ((ϖ * bounded_weighted_family_estimate (marked_fiber_triple 0)) • complex_period_condition.sign_order_of_weights (r := r) 0 (finite_ball_weights_1 g f r m k 0) () : SignOrderData r) =
      ϖ • IsSaturated_1.sign_order_data_of_coefficients (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) (ball_scale_bound_1 g f) := by
    funext i j μ
    simp only [finite_profile_zero]
    by_cases has_fderiv_at_im_of_has_deriv_at : (i : ℕ) ≤ m
    · simp only [complex_period_condition.sign_order_of_weights, Pi.smul_apply, smul_eq_mul, indexed_ball_profile, if_neg (not_lt.mpr has_fderiv_at_im_of_has_deriv_at), if_pos has_fderiv_at_im_of_has_deriv_at,
        IsSaturated_1.sign_order_data_of_coefficients, nsmul_eq_mul, h_loc_13532, add_zero, bounded_weighted_family_estimate, marked_fiber_triple]
      simp
      push_cast
      ring
    · have hmi : m < (i : ℕ) := by omega
      simp only [complex_period_condition.sign_order_of_weights, Pi.smul_apply, smul_eq_mul, indexed_ball_profile, if_pos hmi, if_neg has_fderiv_at_im_of_has_deriv_at,
        IsSaturated_1.sign_order_data_of_coefficients, Pi.zero_apply, mul_zero, zero_smul]
  have hT : ∀ u : Fin 3, sign_order_condition_1 n (complex_period_condition.sign_order_of_weights (r := r) 0 (finite_ball_weights_1 g f r m k u) ()) :=
    fun u i => nonnegative_family_bound_smul_3 (hst u ((), i)) _
  have h_le_4147 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [h_loc_2541, exists_ad_nilpotent_eigenvector_of_row_pairings, complex_period_condition.projective_value_comparison (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, h0]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem], outside_exceptional_primes 2, ← optional_residue_weight_smul (w.sys P h7) (hT 2) _ int_109, h_loc_448 2 (by decide)]
    unfold IsSaturated_1.theta_triple_profile
    simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, h_le_4147]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem], outside_exceptional_primes 1, ← optional_residue_weight_smul (w.sys P h7) (hT 1) _ int_109, h_loc_448 1 (by decide)]
    unfold IsSaturated_1.theta_triple_profile
    simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem], outside_exceptional_primes 0, ← optional_residue_weight_smul (w.sys P h7) (hT 0) _ int_109, h_loc_5537]
    unfold IsSaturated_1.theta_triple_profile
    simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    rfl


theorem cube_le_small_power {Θ T : ℝ} (hΘ : 0 ≤ Θ) (h : Θ ^ 3000 ≤ T) : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
  have h1 : (Θ ^ 3) ^ (1000 : ℕ) ≤ T := by rw [← pow_mul]; simpa using h
  calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = T ^ (1 / 1000 : ℝ) := by norm_num

theorem fifth_error_le_half_sixth (sc : RationalUltrascale) (h2 : 2 ≤ sc.T ^ (1 / 1000 : ℝ)) :
    prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 2 := by
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have pol_110 : 1 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hsplit : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = prime_power_residue_family_condition.neg_mul_error_bound sc 6 * (sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6))⁻¹ := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_neg adj_101.le, ← Real.rpow_add adj_101]
    congr 1
    ring
  have h_loc_15676 : 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6) :=
    h2.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have abv_100 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  rw [hsplit, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ abv_100
  exact inv_anti₀ (by norm_num) h_loc_15676

theorem scaled_parameter_le_small_power {Θ T : ℝ} (hΘ : 100 ≤ Θ) (h : Θ ^ 3000 ≤ T) : 10000 * Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h3 := cube_le_small_power (by linarith) h
  have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := by nlinarith
  have h4 : Θ ^ 3 = Θ ^ 2 * Θ := by ring
  nlinarith

theorem log_cells_disjoint (g : FiniteSetWithZeroAndFinset) {i j : ℕ} (h : i ≠ j) : Disjoint (g.tendsto_centered_value_log i) (g.tendsto_centered_value_log j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro μ h1 h2
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at h1 h2
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    apply mul_le_mul_of_nonneg_left _ g.beta_condition.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hij' g.inv_sq_pos.le
  linarith [h1.2, h2.1]

theorem ball_scale_on_cell (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ}
    (hμ : μ ∈ g.tendsto_centered_value_log i₀) : ball_scale_bound_1 g f μ = f i₀ := by
  classical
  unfold ball_scale_bound_1
  rw [Finset.sum_eq_single i₀ (fun i _ eva_108 => by
      have hni : μ ∉ g.tendsto_centered_value_log i := fun h => Set.disjoint_left.mp (log_cells_disjoint g eva_108) h hμ
      simp [hni])
    (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
  simp [hμ]

theorem ball_scale_eq_zero_off_grid (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) :
    ball_scale_bound_1 g f μ = 0 := by
  classical
  unfold ball_scale_bound_1
  exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem ball_scale_independence_eq (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    ball_weight_sequence g f j μ = IsSaturated_1.algebraic_independent_of_adjoin_eq_top (ball_scale_bound_1 g f) j μ := by
  classical
  by_cases h : ∃ i₀ < g.K, μ ∈ g.tendsto_centered_value_log i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [IsSaturated_1.algebraic_independent_of_adjoin_eq_top, ball_scale_on_cell g f hi₀ hμ]
    unfold ball_weight_sequence
    rw [Finset.sum_eq_single i₀ (fun i _ eva_108 => by
        have hni : μ ∉ g.tendsto_centered_value_log i := fun h => Set.disjoint_left.mp (log_cells_disjoint g eva_108) h hμ
        simp [hni])
      (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
    simp [hμ]
  · simp only [not_exists, not_and] at h
    rw [IsSaturated_1.algebraic_independent_of_adjoin_eq_top, ball_scale_eq_zero_off_grid g f h]
    unfold ball_weight_sequence
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem ball_scale_le_uniform (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) (μ : ℝ) :
    ball_scale_bound_1 g f μ ≤ N := by
  by_cases h : ∃ i₀ < g.K, μ ∈ g.tendsto_centered_value_log i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [ball_scale_on_cell g f hi₀ hμ]
    exact hf i₀
  · simp only [not_exists, not_and] at h
    rw [ball_scale_eq_zero_off_grid g f h]
    exact Nat.zero_le _

theorem ball_weight_sequence_bound (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) : nonnegative_function_family_bound N (ball_weight_sequence g f) := by
  classical
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold ball_weight_sequence
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < f i
    · simp only [hc, ↓reduceIte]
      exact measurable_one.indicator measurableSet_Ioc
    · simp only [hc, ↓reduceIte]
      exact measurable_const
  · rw [ball_scale_independence_eq]
    unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
    split_ifs <;> simp
  · rw [ball_scale_independence_eq, ball_scale_independence_eq]
    unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  · funext μ
    rw [ball_scale_independence_eq]
    unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
    have := ball_scale_le_uniform g f hf μ
    simp [show ¬ j < ball_scale_bound_1 g f μ by omega]

theorem ball_term_zero_or_weight (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r m k : ℕ) (i : Fin 3) (α : Unit × Fin (r + 1)) :
    finite_ball_weights_1 g f r m k i α = 0 ∨ finite_ball_weights_1 g f r m k i α = ball_weight_sequence g f := by
  fin_cases i
  · show indexed_ball_profile g f r m α = 0 ∨ indexed_ball_profile g f r m α = ball_weight_sequence g f
    unfold indexed_ball_profile
    split_ifs <;> simp
  · show finite_ball_profile_2 g f r k α = 0 ∨ finite_ball_profile_2 g f r k α = ball_weight_sequence g f
    unfold finite_ball_profile_2
    split_ifs <;> simp
  · show finite_ball_profile_2 g f r k α = 0 ∨ finite_ball_profile_2 g f r k α = ball_weight_sequence g f
    unfold finite_ball_profile_2
    split_ifs <;> simp

end ExtendedRiemannHypothesis_1.PrimeDistribution_2
