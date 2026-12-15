module

public import P.DisjointAverageNormDistBounds_M65106
import P.PartialAddInterchange_M65867

@[expose] public section

open Filter Topology
open scoped NNReal
namespace Ari_102.PrimeLocalAnalysis.SymmetricPairing
open MetricCone Had_100
variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {n n' : X} {x : ℕ → X}

theorem elimination_data_partial_sum (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, HomogeneousEliminationData n n' (x i)) : HomogeneousEliminationData n n' (partial_sum x k) := by
  induction k with
  | zero => exact vanishes_iff_of_homogeneous_elimination n n'
  | succ k ih => exact HomogeneousEliminationData.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem partial_sum_pairing_zero (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, HomogeneousEliminationData n n' (x i)) (h0 : ∀ i < k, matrix_family_bilinear_form n (x i) = 0) :
    matrix_family_bilinear_form n (partial_sum x k) = 0 := by
  induction k with
  | zero => exact bilinear_form_zero_right n
  | succ k ih =>
    rw [partial_sum, HomogeneousEliminationData.pairing_add_of_complementary o (elimination_data_partial_sum o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) fun i hi => h0 i (by omega), h0 k (by omega), add_zero]

theorem orthogonal_partial_sum_norm_sq {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, isi_100 (x i) = r)
    (h : ∀ i k, i < k → HomogeneousEliminationData (x k) (x' k) (x i) ∧ matrix_family_bilinear_form (x k) (x i) = 0) (k : ℕ) : isi_100 (partial_sum x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [partial_sum]
  | succ k ih =>
    rw [partial_sum, norm_add_sq_1, ih, hr, matrix_family_pairing_comm,
      partial_sum_pairing_zero (o k) (fun i hi => (h i k hi).1) fun i hi => (h i k hi).2]
    push_cast
    ring

theorem partial_sum_add_const (o : n ⊞₂ n' = 0) (h : ∀ i, HomogeneousEliminationData n n' (x i)) (k : ℕ) :
    partial_sum (fun i => x i ⊞₂ n) k = partial_sum x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [partial_sum]
  | succ k ih =>
    have local_derivation_defect_le := elimination_data_partial_sum o fun i (_ : i < k) => h i
    rw [partial_sum, partial_sum, ih, HomogeneousEliminationData.partial_add_interchange (compatible_pair_smul_1 o k) o (local_derivation_defect_le.bilinear_rat_smul_left k) ((h k).bilinear_rat_smul_left k) local_derivation_defect_le (h k)
      ((elimination_data_of_sum_eq_zero o).smul k), Nat.cast_succ, ← smul_add_smul_same, one_smul]

theorem inductive_mean_smul (c : ℝ≥0) (x : ℕ → X) (k : ℕ) : inductive_mean (fun i => c • x i) k = c • inductive_mean x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [inductive_mean, inductive_mean, ih, MetricCone.stable_subset_smul _ _ _ ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩]

theorem tendsto_inductive_mean_smul (o : n ⊞₂ n' = 0) (h : ∀ i, HomogeneousEliminationData n n' (x i)) {C : ℝ}
    (hC : ∀ k, isi_100 (partial_sum x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (inductive_mean fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have mean : ∀ k, inductive_mean (fun i => x i ⊞₂ n) k = n ⊞₂ inductive_mean x k := fun k => by
    rw [inductive_mean_eq_scaled_sum, inductive_mean_eq_scaled_sum, ← partial_sum_eq_add_bound, ← partial_sum_eq_add_bound, partial_sum_add_const o h, smul_metric_cone_box, binary_sum_comm, smul_smul,
      Nat.cast_succ, inv_mul_cancel₀ (by positivity), one_smul]
  have comparison_value : ∀ k, isi_100 (inductive_mean x k) = √(C * (1 / (k + 1))) := fun k => by
    have := hC (k + 1)
    rw [partial_sum_eq_smul_inductive_mean, gauss_valuation_smul] at this
    push_cast at this
    refine ((Real.sqrt_eq_iff_eq_sq ?_ (matrix_norm_nonneg _)).2 ?_).symm
    · have : 0 ≤ C := by simpa using (sq_nonneg _).trans_eq (hC 1)
      positivity
    · field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have lim : Tendsto (inductive_mean fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [mean, dist_comm _ n, dist_add_right_1, comparison_value]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  simp only [funext (inductive_mean_smul c _)]
  exact (MetricCone.continuous_smul_apply.tendsto (c, n)).comp (tendsto_const_nhds.prodMk_nhds lim)

end Ari_102.PrimeLocalAnalysis.SymmetricPairing
