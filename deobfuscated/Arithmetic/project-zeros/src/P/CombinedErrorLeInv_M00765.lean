module
public import P.BilinearOperationBound_M26065
public import P.LatticePointHeightEstimate_M82320
public import P.InvariantPairFamilyEstimate_M15877
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SeparatedScaleBounds_M23067
public import P.RealParameterBound_M90891

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.ResidueMeasure_5
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem witt_complexity_mono_1 {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R R' o : ℝ} (h : wit_102 y R o) (hR : R ≤ R') :
    wit_102 y R' o := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, filtration_level_condition.mono hu hR, hd⟩

theorem marked_triple_abs_le_two (i : Fin 3) : ∀ u : ℤ, marked_fiber_triple i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [marked_fiber_triple] at hu <;> subst hu <;> norm_num

theorem fiber_weight_le_four (v : marked_geometric_fiber) : (bounded_weighted_family_estimate v : ℝ) ≤ 4 := by
  cases v <;> norm_num [bounded_weighted_family_estimate]

theorem standard_triple_lattice_point_1 : lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

theorem unit_lattice_point_bounds {a : ℝ} (ha : 2 ≤ a) :
    (∀ v, (|(![0, 1, 2] : Fin 3 → ℤ) v| : ℝ) ≤ a) ∧ (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ a ∧
      (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ a := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · fin_cases v <;> simp <;> linarith
  · simp; linarith
  · simp; linarith

theorem scale_error_le_neg_mul_error {sc : RationalUltrascale} (hT : (3600 : ℝ) ≤ sc.T) : 60 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hs0 : 0 < sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos adj_101 _
  have e : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    exact Real.rpow_neg adj_101.le _
  have hsr : sc.T ^ ((1 / 3 : ℝ) ^ 5) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_2297 : 60 ≤ Real.sqrt sc.T := by
    have h : Real.sqrt 3600 = 60 := by
      rw [show (3600 : ℝ) = 60 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h]
    exact Real.sqrt_le_sqrt hT
  have h_loc_10516 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt adj_101.le
  rw [e, div_le_iff₀ adj_101, inv_mul_eq_div, le_div_iff₀ hs0]
  nlinarith [mul_le_mul_of_nonneg_right h_le_2297 (Real.sqrt_nonneg sc.T)]

theorem combined_error_le_inv {sc : RationalUltrascale} (hT : (3600 : ℝ) ≤ sc.T) :
    3 * (3 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 20 / sc.T) ≤ 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have h := scale_error_le_neg_mul_error hT
  have e : 3 * (20 / sc.T) = 60 / sc.T := by ring
  linarith

theorem ultrascale_lower_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : (3600 : ℝ) ≤ sc.T :=
  calc (3600 : ℝ) ≤ 10 ^ 4 := by norm_num
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := aev_102.1

theorem scale_pow_le_pow_succ {sc : RationalUltrascale} (hT : (1 : ℝ) ≤ sc.T) (hle_120 : sc.T ≤ sc.G) (n : ℕ) : sc.G ^ n ≤ sc.G ^ (n + 1) :=
  pow_le_pow_right₀ (hT.trans hle_120) (Nat.le_succ n)

theorem log_constant_product_le (m q : ℕ) :
    Real.log (∏ _α : Unit × Fin (m + 1), (q : ℝ)) ≤ (m + 1) * Real.log q := by
  simp [Finset.prod_const, Real.log_pow]

theorem invariant_family_scale_bound {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {q q' : Φ × Fin (m + 1) → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) {k : ℝ} (hρ : (ρ₀ : ℝ) ≤ k)
    (Y : Inv_100 w (∀ α, ZMod (q α))) {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist_le_of_observable_family_close (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map q' v ρ₀ Y)) S (8 * (m + k)) 0 := by
  refine analytic_matrix_bounds_mono (analytic_matrix_bounds_smul_1 (bounded_weighted_family_estimate v) (complex_period_condition.analytic_bounds_coordinate_factor (q' := q') v ρ₀ Y hS)) ?_ (by simp)
  have h4 := fiber_weight_le_four v
  have h0 : (0 : ℝ) ≤ bounded_weighted_family_estimate v := NNReal.coe_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_lt_505 : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg _
  calc (bounded_weighted_family_estimate v : ℝ) * (2 * ((m : ℝ) + ρ₀)) ≤ 4 * (2 * ((m : ℝ) + k)) :=
        mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
    _ = 8 * (m + k) := by ring

theorem affine_line_triple_bound {Γ : Type} [Fintype Γ] {sc : RationalUltrascale} (hT : (1 : ℝ) ≤ sc.T) {ϖ : ℝ≥0} (h_le_632 : sc.T ≤ ϖ) (R : ℕ)
    {z : Fin 3 → Inv_100 w Γ} {S Λ : ℝ} (h : ∀ v, dist_le_of_observable_family_close (z v) S Λ 0) :
    dist_le_of_observable_family_close (Inv_100.smul 3 (has_100 zero_one_two_injective (1, 0) ϖ R z)) S (3 * Λ) (6 / sc.T) := by
  have hϖ : (0 : ℝ) < ϖ := by linarith
  have h_irred : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  refine analytic_matrix_bounds_mono (analytic_matrix_bounds_smul_1 3 (analytic_bounds_family zero_one_two_injective standard_triple_lattice_point_1 (by norm_num) h_irred R h)) (by norm_num) ?_
  have : (2 : ℝ) / ϖ ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) h_le_632
  have e : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have eval_zero_combination_eq_sq : 6 / sc.T = 3 * (2 / sc.T) := by ring
  rw [e, eval_zero_combination_eq_sq]
  linarith

end ExtendedRiemannHypothesis_1.Full_1.ResidueMeasure_5

namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem compare_scaled_measures {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {m k : ℕ} (uniform_intermediate_valuation_condition_1 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (hst : nonnegative_function_family_bound sc.n a) (ha : ∀ j μ, a j μ ≤ 1) {q q' : ℕ} [NeZero q] [NeZero q']
    (J : w.InvariantPairApproximation sc q a) (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (exh_100 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (h_le_632 : sc.T ≤ ϖ) (h_loc_12198 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_loc_22470 : (R : ℝ) ≤ sc.G ^ 4) :
    FiniteIndexData.cartier_image_condition (modular_invariant_family m k J q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ∧
    FiniteIndexData.dist_le_of_observable_family_close (modular_invariant_family m k J q' ϖ R) ((m + 1) * Real.log q) (24 * (m + k)) (6 / sc.T) ∧
    ∀ v : marked_geometric_fiber, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (m + 1) => q') v (marked_fiber_weight_1 k v)
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (m + 1) => q) (marked_fiber_weight_1 k v) fun _ => J))) (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  have hT : (3600 : ℝ) ≤ sc.T := ResidueMeasure_5.ultrascale_lower_bound aev_102
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_le_4804 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have h_loc_3603 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have h_loc_24413 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_ne_zero_1094]
    linarith
  have outside_exceptional_primes : ∀ v : marked_geometric_fiber, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      FiniteIndexData.cartier_image_condition (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (m + 1) => q') v (marked_fiber_weight_1 k v)
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (m + 1) => q) (marked_fiber_weight_1 k v) fun _ => J))) (sc.G ^ 4) (sc.G ^ 20)
        (1 / sc.T) ∧
      wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (m + 1) => q') v (marked_fiber_weight_1 k v)
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (m + 1) => q) (marked_fiber_weight_1 k v) fun _ => J))) (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    intro v wed_100
    have hρ : (marked_fiber_weight_1 k v : ℝ) ≤ k := by cases v <;> simp [marked_fiber_weight_1]
    have hc : (bounded_weighted_family_estimate v : ℝ) + m + marked_fiber_weight_1 k v ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [ResidueMeasure_5.fiber_weight_le_four v]
    exact ⟨complex_period_condition.PrimeConfiguration.invariant_pair_family_estimate aev_102 v wed_100 (bounded_weighted_family_estimate v) (marked_fiber_weight_1 k v) hc (fun _ => J) (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_loc_3603) hcard,
      ResidueMeasure_5.witt_complexity_mono_1 (complex_period_condition.invariant_pair_estimate aev_102 v wed_100 (marked_fiber_weight_1 k v) (bounded_weighted_family_estimate v) hc (fun _ => J) (fun _ => hq')
        (fun _ => exh_100) hcard) h_loc_24413⟩
  refine ⟨?_, ?_, fun v wed_100 => (outside_exceptional_primes v wed_100).2⟩
  · unfold modular_invariant_family siegel_family_average
    refine cartier_image_condition_mono (FiberMatrixMeasure.lattice_point_scale_bound (o := prime_power_residue_family_condition.neg_mul_error_bound sc 5) aev_102 zero_one_two_injective le_rfl (by push_cast; linarith)
      ResidueMeasure_5.standard_triple_lattice_point_1 (ResidueMeasure_5.unit_lattice_point_bounds (by linarith)) ϖ h_le_632 h_loc_12198 R h_loc_22470 _
      (fun i => (outside_exceptional_primes _ (ResidueMeasure_5.marked_triple_abs_le_two i)).2) (fun i => (outside_exceptional_primes _ (ResidueMeasure_5.marked_triple_abs_le_two i)).1))
      (ResidueMeasure_5.scale_pow_le_pow_succ pol_110 sc.cubic_splitting_bound 4) (ResidueMeasure_5.scale_pow_le_pow_succ pol_110 sc.cubic_splitting_bound 30) (ResidueMeasure_5.combined_error_le_inv hT)
  · unfold modular_invariant_family siegel_family_average
    refine analytic_matrix_bounds_mono (ResidueMeasure_5.affine_line_triple_bound pol_110 h_le_632 R fun i => ResidueMeasure_5.invariant_family_scale_bound (marked_fiber_triple i) (marked_fiber_weight_1 k (marked_fiber_triple i))
      (k := k) (by cases marked_fiber_triple i <;> simp [marked_fiber_weight_1]) _ (ResidueMeasure_5.log_constant_product_le m q)) (by linarith) le_rfl

theorem invariant_pair_approximation_bound_2 {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} (pairing_neg_left : ∀ i, f i ≤ sc.n) {r k m : ℕ}
    (hr : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) {Q q' : ℕ} [NeZero Q] [NeZero q']
    (J₁ : ∀ α, w.InvariantPairApproximation sc Q (finite_ball_profile_2 g f r k α)) (CommutingMultiplicative : ∀ α, w.InvariantPairApproximation sc Q (indexed_ball_profile g f r m α))
    (hQ : 3 ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (exh_100 : Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (h_le_632 : sc.T ≤ ϖ) (h_loc_12198 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_loc_22470 : (R : ℝ) ≤ sc.G ^ 4) :
    FiniteIndexData.cartier_image_condition (invariant_approximation_family r k m J₁ CommutingMultiplicative q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ∧
    FiniteIndexData.dist_le_of_observable_family_close (invariant_approximation_family r k m J₁ CommutingMultiplicative q' ϖ R) ((r + 1) * Real.log Q) (24 * r) (6 / sc.T) := by
  have hT : (3600 : ℝ) ≤ sc.T := ResidueMeasure_5.ultrascale_lower_bound aev_102
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by linarith
  have h_le_4804 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have h_loc_2990 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have h_loc_24413 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_ne_zero_1094]
    linarith
  have hc : ∀ v : marked_geometric_fiber, (bounded_weighted_family_estimate v : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun v => by
    have := ResidueMeasure_5.fiber_weight_le_four v
    push_cast
    linarith
  have h_loc_24340 : FiniteIndexData.cartier_image_condition (Inv_100.smul (bounded_weighted_family_estimate none) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') none 0
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 CommutingMultiplicative))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      wit_102 (Inv_100.smul (bounded_weighted_family_estimate none) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') none 0
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 CommutingMultiplicative))) (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    have wed_100 : ∀ u : ℤ, (none : marked_geometric_fiber) = some u → |u| ≤ 2 := fun u h => by cases h
    exact ⟨complex_period_condition.PrimeConfiguration.invariant_pair_family_estimate aev_102 none wed_100 (bounded_weighted_family_estimate none) 0 (hc none) CommutingMultiplicative (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_loc_2990) hcard,
      ResidueMeasure_5.witt_complexity_mono_1 (complex_period_condition.invariant_pair_estimate aev_102 none wed_100 0 (bounded_weighted_family_estimate none) (hc none) CommutingMultiplicative (fun _ => hq')
        (fun _ => exh_100) hcard) h_loc_24413⟩
  have h_loc_5977 : ∀ u : ℤ, |u| ≤ 2 → FiniteIndexData.cartier_image_condition (Inv_100.smul (bounded_weighted_family_estimate (some u)) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q')
        (some u) 0 (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 J₁))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      wit_102 (Inv_100.smul (bounded_weighted_family_estimate (some u)) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') (some u) 0
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 J₁))) (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    intro u hu
    have wed_100 : ∀ u' : ℤ, (some u : marked_geometric_fiber) = some u' → |u'| ≤ 2 := fun u' h => by
      cases h
      exact hu
    exact ⟨complex_period_condition.PrimeConfiguration.invariant_pair_family_estimate aev_102 (some u) wed_100 (bounded_weighted_family_estimate (some u)) 0 (hc (some u)) J₁ (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_loc_2990) hcard,
      ResidueMeasure_5.witt_complexity_mono_1 (complex_period_condition.invariant_pair_estimate aev_102 (some u) wed_100 0 (bounded_weighted_family_estimate (some u)) (hc (some u)) J₁
        (fun _ => hq') (fun _ => exh_100) hcard) h_loc_24413⟩
  have h2 : |(-2 : ℤ)| ≤ 2 := by norm_num
  have h1 : |(-1 : ℤ)| ≤ 2 := by norm_num
  have h_loc_8335 : dist_le_of_observable_family_close (Inv_100.smul (bounded_weighted_family_estimate none) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') none 0
      (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 CommutingMultiplicative))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 :=
    ResidueMeasure_5.invariant_family_scale_bound none 0 (by simp) _ (ResidueMeasure_5.log_constant_product_le r Q)
  have h_loc_697 : ∀ u : ℤ, dist_le_of_observable_family_close (Inv_100.smul (bounded_weighted_family_estimate (some u)) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') (some u) 0
      (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 J₁))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 := fun u =>
    ResidueMeasure_5.invariant_family_scale_bound (some u) 0 (by simp) _ (ResidueMeasure_5.log_constant_product_le r Q)
  refine ⟨?_, ?_⟩
  · unfold invariant_approximation_family siegel_family_average
    refine cartier_image_condition_mono (FiberMatrixMeasure.lattice_point_scale_bound (o := prime_power_residue_family_condition.neg_mul_error_bound sc 5) aev_102 zero_one_two_injective le_rfl (by push_cast; linarith)
      ResidueMeasure_5.standard_triple_lattice_point_1 (ResidueMeasure_5.unit_lattice_point_bounds (by linarith)) ϖ h_le_632 h_loc_12198 R h_loc_22470 _ ?_ ?_)
      (ResidueMeasure_5.scale_pow_le_pow_succ pol_110 sc.cubic_splitting_bound 4) (ResidueMeasure_5.scale_pow_le_pow_succ pol_110 sc.cubic_splitting_bound 30) (ResidueMeasure_5.combined_error_le_inv hT)
    · intro i
      fin_cases i
      exacts [h_loc_24340.2, (h_loc_5977 _ h2).2, (h_loc_5977 _ h1).2]
    · intro i
      fin_cases i
      exacts [h_loc_24340.1, (h_loc_5977 _ h2).1, (h_loc_5977 _ h1).1]
  · unfold invariant_approximation_family siegel_family_average
    refine analytic_matrix_bounds_mono (ResidueMeasure_5.affine_line_triple_bound (Λ := 8 * ((r : ℝ) + 0)) pol_110 h_le_632 R ?_) (by linarith) le_rfl
    intro i
    fin_cases i
    exacts [h_loc_8335, h_loc_697 _, h_loc_697 _]

end ExtendedRiemannHypothesis_1.Full_1
