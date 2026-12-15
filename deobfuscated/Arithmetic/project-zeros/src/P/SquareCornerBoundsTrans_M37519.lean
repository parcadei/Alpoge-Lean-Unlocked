module
public import P.BilinearOperationBound_M26065
public import P.SmulFinsetSumCharacter_M60441
public import P.ExistsChartForParameterFiber_M97304
public import P.InvariantPairEstimate_M07945
public import P.LatticePointHeightEstimate_M82320
public import P.AdjacentNormDifferenceLe_M58997
public import P.ConstantSquareCornerBounds_M88703
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.FiniteIndexBoundsMono_M22007
public import P.SquareCornerBoundsWeightedProduct_M67120

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteDecomposition

theorem square_corner_bounds_trans_1 {Γ : Type} [Fintype Γ] {y y' y'' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e)
    (h' : SquareCornerBounds y' y'' e') : SquareCornerBounds y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem square_corner_bounds_mono {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e) (he : e ≤ e') :
    SquareCornerBounds y y' e' := fun X hX => (h X hX).trans he

theorem smul_finset_sum_character_2 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • prime_power_fiber_scaling_finset_sum s x = prime_power_fiber_scaling_finset_sum s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact MetricCone.smul_zero_1 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [MetricCone.smul_metric_cone_box, ih]

theorem smul_family_corner_bounds {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : padic_coefficient_condition f) (G : ∀ α, Inv_100 w (Γ α)) :
    SquareCornerBounds (Inv_100.smul c (exi_108 f hf (Inv_100.wei_100 G))) (exi_108 f hf (Inv_100.wei_100 fun α => Inv_100.smul c (G α))) 0 := by
  intro X _
  show dist (c • prime_power_fiber_scaling_finset_sum Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [smul_finset_sum_character_2, dist_self]

theorem square_corner_bounds_affine_line {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : padic_coefficient_condition f) (z : Fin k → Inv_100 w Γ) :
    SquareCornerBounds (FiniteIndexData.has_100 hν pt t R fun v => exi_108 f hf (z v)) (exi_108 f hf (FiniteIndexData.has_100 hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

theorem standard_lattice_point : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem marked_fiber_abs_le_two (i : Fin 3) : ∀ u : ℤ, marked_fiber_triple i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [marked_fiber_triple] at hu <;> subst hu <;> norm_num

end FiniteDecomposition

open FiniteDecomposition in
theorem bounded_family_estimate {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {m k : ℕ}
    {q q' : ℕ} [NeZero q] [NeZero q'] {a : Φ → ℕ → ℝ → ℝ≥0} (hst : ∀ φ, nonnegative_function_family_bound sc.n (a φ))
    (ha : ∀ φ j μ, a φ j μ ≤ 1) (J : ∀ φ, w.InvariantPairApproximation sc q (a φ))
    (uniform_intermediate_valuation_condition_1 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (exh_100 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q') {ϖ : ℝ≥0} (h_le_632 : sc.T ≤ ϖ) (h_loc_12198 : (ϖ : ℝ) ≤ sc.G)
    {R' R₁ : ℕ} (hR' : (ϖ : ℝ) * sc.G ^ 2 ≤ R') (hR₁ : Fintype.card Φ * R' ≤ R₁) :
    SquareCornerBounds (siegel_family_average ϖ R₁ fun v => complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Φ × Fin (m + 1) => q') v (marked_fiber_weight_1 k v)
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Φ × Fin (m + 1) => q) (marked_fiber_weight_1 k v) fun α => J α.1))
      (exi_108 (complex_period_condition.scale_box_equiv_1 fun _ : Φ × Fin (m + 1) => q')
        (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : Φ × Fin (m + 1) => q'))
        (Inv_100.wei_100 fun φ => modular_invariant_family m k (J φ) q' ϖ R'))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 6) ∧
    ∀ v : marked_geometric_fiber, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Φ × Fin (m + 1) => q') v (marked_fiber_weight_1 k v)
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Φ × Fin (m + 1) => q) (marked_fiber_weight_1 k v) fun α => J α.1))) (R₁ / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aev_102.1
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by linarith
  have h_loc_17148 : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_ne_zero_1094
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_loc_8932 : ∀ v : marked_geometric_fiber, ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) + m + ((marked_fiber_weight_1 k v : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro v
    cases v <;> simp [bounded_weighted_family_estimate, marked_fiber_weight_1] <;> linarith
  have h_loc_9593 : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  have h_loc_4634 : R' ≤ R₁ := le_trans (Nat.le_mul_of_pos_left R' Fintype.card_pos) hR₁
  have hG' : sc.G ^ 2 ≤ (R' : ℝ) / ϖ := by
    rw [le_div_iff₀ h_ne_zero_1094, mul_comm]
    exact hR'
  have hG₁ : sc.G ^ 2 ≤ (R₁ : ℝ) / ϖ :=
    hG'.trans (div_le_div_of_nonneg_right (by exact_mod_cast h_loc_4634) h_ne_zero_1094.le)
  refine ⟨?_, fun v wed_100 => CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono
    (complex_period_condition.invariant_pair_estimate (Q := fun _ : Φ × Fin (m + 1) => q) (Q' := fun _ : Φ × Fin (m + 1) => q') aev_102 v wed_100
      (marked_fiber_weight_1 k v) (bounded_weighted_family_estimate v) (h_loc_8932 v) (fun α => J α.1) (fun _ => hq') (fun _ => exh_100) hnm) hG₁⟩
  have hz : ∀ (i : Fin 3) (φ : Φ), wit_102 (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i))
      (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (m + 1) => q') (marked_fiber_triple i) (marked_fiber_weight_1 k (marked_fiber_triple i))
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (m + 1) => q) (marked_fiber_weight_1 k (marked_fiber_triple i)) fun _ => J φ)))
      ((R' : ℝ) / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := fun i φ =>
    CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono
      (complex_period_condition.invariant_pair_estimate (Q := fun _ : Unit × Fin (m + 1) => q) (Q' := fun _ : Unit × Fin (m + 1) => q') aev_102
        (marked_fiber_triple i) (marked_fiber_abs_le_two i) (marked_fiber_weight_1 k (marked_fiber_triple i)) (bounded_weighted_family_estimate (marked_fiber_triple i)) (h_loc_8932 _) (fun _ => J φ)
        (fun _ => hq') (fun _ => exh_100) h_loc_9593) hG'
  have h1 : ∀ v : marked_geometric_fiber, SquareCornerBounds
      (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Φ × Fin (m + 1) => q') v (marked_fiber_weight_1 k v)
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Φ × Fin (m + 1) => q) (marked_fiber_weight_1 k v) fun α => J α.1)))
      (exi_108 (complex_period_condition.scale_box_equiv_1 fun _ : Φ × Fin (m + 1) => q')
        (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : Φ × Fin (m + 1) => q'))
        (Inv_100.wei_100 fun φ => Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (m + 1) => q') v (marked_fiber_weight_1 k v)
          (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (m + 1) => q) (marked_fiber_weight_1 k v) fun _ => J φ)))) 0 := by
    intro v
    have e1 := complex_period_condition.square_corner_comparison (q' := fun _ : Φ × Fin (m + 1) => q') v (marked_fiber_weight_1 k v)
      (square_corner_bounds_weighted_product (q := fun _ : Φ × Fin (m + 1) => q)
        (fun α => Inv_100.smul (((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + marked_fiber_weight_1 k v) (J α.1).toEquivariantApproximation.toInv_100))
    have e2 := complex_period_condition.scale_box_transport (q := fun _ : Φ × Fin (m + 1) => q) (q' := fun _ : Φ × Fin (m + 1) => q') v
      (marked_fiber_weight_1 k v) (fun φ => Inv_100.wei_100 fun β : Unit × Fin (m + 1) =>
        Inv_100.smul (((m - (β.2 : ℕ) : ℕ) : ℝ≥0) + marked_fiber_weight_1 k v) (J φ).toEquivariantApproximation.toInv_100)
    have spe_100 := SquareCornerBounds.smul (bounded_weighted_family_estimate v) (square_corner_bounds_trans_1 e1 e2)
    have finite_prime_condition_of_max_valuation_diff := square_corner_bounds_trans_1 spe_100 (smul_family_corner_bounds (bounded_weighted_family_estimate v) _ (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : Φ × Fin (m + 1) => q'))
      (fun φ => complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (m + 1) => q') v (marked_fiber_weight_1 k v)
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (m + 1) => q) (marked_fiber_weight_1 k v) fun _ => J φ)))
    exact square_corner_bounds_mono finite_prime_condition_of_max_valuation_diff (by simp)
  have s2 := SquareCornerBounds.smul 3 (SquareCornerBounds.has_100 zero_one_two_injective standard_lattice_point (by norm_num) h_loc_17148 R₁ fun i => h1 (marked_fiber_triple i))
  have mul_vec_eq_zero_of_det_ne_zero := SquareCornerBounds.smul 3 (square_corner_bounds_affine_line zero_one_two_injective (1, 0) ϖ R₁ _
    (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : Φ × Fin (m + 1) => q'))
    fun i => Inv_100.wei_100 fun φ => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (m + 1) => q') (marked_fiber_triple i)
      (marked_fiber_weight_1 k (marked_fiber_triple i)) (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (m + 1) => q) (marked_fiber_weight_1 k (marked_fiber_triple i)) fun _ => J φ)))
  have determinant_product_equations_of_pos := SquareCornerBounds.smul 3 (SquareCornerBounds.exi_108 (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : Φ × Fin (m + 1) => q'))
    (invariant_family_product_bound zero_one_two_injective standard_lattice_point (by norm_num) h_loc_17148 hR₁ _ fun i φ => hz i φ))
  have det_102 := smul_family_corner_bounds 3 _ (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : Φ × Fin (m + 1) => q'))
    (fun φ => FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R' fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i))
      (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (m + 1) => q') (marked_fiber_triple i) (marked_fiber_weight_1 k (marked_fiber_triple i))
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (m + 1) => q) (marked_fiber_weight_1 k (marked_fiber_triple i)) fun _ => J φ)))
  refine square_corner_bounds_mono (square_corner_bounds_trans_1 (square_corner_bounds_trans_1 (square_corner_bounds_trans_1 s2 mul_vec_eq_zero_of_det_ne_zero) determinant_product_equations_of_pos) det_102) ?_
  obtain ⟨auxiliary_height_bound, evr_100, -, -, -, -⟩ := complex_period_condition.PrimeConfiguration.neg_mul_error_comparison aev_102
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by rw [complex_period_condition.PrimeConfiguration.neg_mul_error_bound_eq]; exact Real.rpow_nonneg (by linarith) _
  have h_loc_3384 : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    rw [complex_period_condition.PrimeConfiguration.neg_mul_error_bound_eq, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hinv : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) h_le_632
  have hC : (Fintype.card Φ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hnm
    exact_mod_cast Fintype.card_le_of_surjective Prod.fst fun φ => ⟨(φ, 0), rfl⟩
  have analytic_geometry : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have mul_vec_mem_kernel : 0 ≤ 1 / (ϖ : ℝ) := by positivity
  have m1 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Fintype.card Φ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC h_le_2983]
  have dot_product_singleton_words : 1 / (ϖ : ℝ) * Fintype.card Φ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC mul_vec_mem_kernel, mul_le_mul_of_nonneg_right (hinv.trans h_loc_3384)
      (le_trans zero_le_one (le_trans (by exact_mod_cast Fintype.card_pos) hC))]
  have eval_zero_combination_eq_sq : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by rw [complex_period_condition.PrimeConfiguration.neg_mul_error_bound_eq]; exact Real.rpow_nonneg (by linarith) _
  have hd : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
  have hd' : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
  push_cast
  rw [hd, hd']
  nlinarith [hinv, evr_100]

end ExtendedRiemannHypothesis_1.Full_1
