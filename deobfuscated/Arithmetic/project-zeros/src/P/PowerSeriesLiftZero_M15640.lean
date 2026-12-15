module
public import P.InvariantPairEstimate_M07945
public import P.UniformizationRowSum_M01645
public import P.ProjectivePairSumNonneg_M17798
public import P.RealLineMeasureUniv_M47574
public import P.HomogeneousSpanEqCoreRelation_M55048

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

section ObservableFiltrationHypotheses

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem power_series_lift_zero {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : exists_unique_power_series_lift (0 : R) Z = Z := by
  have h1 : scalar_step_matrix r (0 : R) = 1 := by
    ext i l
    simp only [scalar_step_matrix, Matrix.one_apply]
    by_cases h : i = l
    · subst h
      simp
    · rw [if_neg h]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hl | hl
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]
      · simp [Nat.choose_eq_zero_of_lt hl]
  simp [exists_unique_power_series_lift, h1]

theorem sum_character_uniform_sections (S : DerivationEmbeddingInvariance D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → SignOrderData r)
    (hb : ∀ φ i, nonnegative_function_family_bound n (b φ i)) {E : characteristic_locus → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun φ => Cone.homogeneous_mem_span_of_degree_gt S n (b φ) fun o l => E o (φ, l)) =
      Cone.homogeneous_mem_span_of_degree_gt S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), sum_filtration_increments S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (com_125.Cone.cone_of_nonnegative_family S (hb q.1 q.2))
  rw [Cone.homogeneous_mem_span_of_degree_gt, h_arg_13434.sum_character_prod_type hu]
  rfl

end ObservableFiltrationHypotheses

theorem sign_order_perturbation_bound {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (a b : Φ → SignOrderData m) (ha : ∀ φ, sign_order_condition_1 n (a φ)) (hb : ∀ φ, sign_order_condition_1 n (b φ)) (c : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hab : ∀ φ i j μ, |(c : ℝ) * (a φ i j μ : ℝ) - (b φ i j μ : ℝ)| ≤ δ)
    {E : characteristic_locus → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    dist (c • complex_period_condition.marked_fiber_observable (w := w) P n a E (some 0)) (complex_period_condition.marked_fiber_observable (w := w) P n b E (some 0)) ≤
      δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) := by
  have hX : 0 ≤ (Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
  rw [show δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) =
      Real.sqrt (δ ^ 2 * ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)))) by
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]]
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [complex_period_condition.marked_fiber_observable, dif_neg h7, MetricCone.smul_zero_1, dist_self]
    exact Real.sqrt_nonneg _
  simp only [complex_period_condition.marked_fiber_observable, dif_pos h7, optional_residue_weight, theta_signed_value, Int.cast_zero, power_series_lift_zero]
  rw [sum_character_uniform_sections _ a (fun φ => ha φ) hE, sum_character_uniform_sections _ b (fun φ => hb φ) hE,
    ← Cone.weighted_span_nnreal_smul _ (fun q => ha q.1 q.2) c hE]
  have hA : ∀ q : Φ × Fin (m + 1), nonnegative_function_family_bound n ((c • fun q : Φ × Fin (m + 1) => a q.1 q.2) q) :=
    fun q => PrimeDistribution_7.family_bound_smul (ha q.1 q.2) c
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [Cone.squared_distance_eq_sum _ hA (fun q => hb q.1 q.2) hE]
  refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * (δ ^ 2 * Real.log (P : ℕ))) fun q _ => ?_).trans
    (le_of_eq ?_)
  · have h1 := Cone.FixedPairDecomposition.subspace_comparison_le_uniform_error_1 (p := (P : ℕ)) (hA q) (hb q.1 q.2) (δ := δ) fun j μ _ => by
      simpa [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul] using hab q.1 q.2 j μ
    rw [IntegrableFunctions_10.real_line_measure_univ_1] at h1
    exact h1
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4
