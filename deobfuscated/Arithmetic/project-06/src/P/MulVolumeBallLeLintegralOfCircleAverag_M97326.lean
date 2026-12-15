module

public import P.Core_M84332

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteSetMeasure
open MetricCone Had_100

section Space
variable {X : Type} [MetricSpace X] [Had_100 X]

theorem projection_mem_of_distance_reduction {D L : Set X} (hC : NonemptyClosedConvexSet (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  obtain ⟨hp, angle⟩ := proj_mem_and_sub_mem hC u
  set p := proj (closure D) u
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 hp
  choose y' hD hL' mab_100 using fun n => h (y n) (hy n)
  have small : Tendsto (fun n => √(dist u (y n) ^ 2 - dist u p ^ 2)) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := u)).dist lim).pow 2).sub_const (dist u p ^ 2) |>.sqrt
    simpa using this
  refine hL.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) ?_ small))
    (.of_forall hL')
  intro n
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ := angle _ (subset_closure (hD n))
  have h₂ := pow_le_pow_left₀ dist_nonneg (mab_100 n) 2
  rw [dist_comm (y' n)]
  linarith
end Space

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem projection_residual_norm_sq {K : Set X} (h : NonemptyClosedConvexSet K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = isi_100 z ^ 2 - isi_100 (proj K z) ^ 2 := by
  rw [dist_sq_eq_symm_integral, (projection_pairing_bounds h hs z).1]; ring

theorem fold_box_mem {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a l ih => exact hb _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem permutation_invariant_fold {K : Set X} (h : AdditivePairingCone K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr := fold_box_mem h.zero h.box fun x (hx : x ∈ l) => hl x (by simp [hx])
    simp only [List.foldr_cons]
    rw [← h.indep_pair_reassoc hb ha hr, ← h.indep_pair_reassoc ha hb hr, binary_sum_comm a b]
  | trans e₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

def quadruple_pair_condition (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, NonemptyClosedConvexSet K ∧ (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧
  (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p

variable {x : ℕ → X} {p : X} {r : ℝ}

theorem quadruple_pair_condition.dist_le_of_approx_minimizers (h : quadruple_pair_condition x p) (hr : ∀ i, isi_100 (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, e⟩ := h 0 i
  obtain ⟨y, hy⟩ := hK.ne
  exact e ▸ (dist_proj_le hK (x i) (by simpa using hs 0 y hy)).trans (hr i)

theorem quadruple_pair_condition.mul_volume_ball_le_lintegral_of_circle_average (h : quadruple_pair_condition x p) (hr : ∀ i, isi_100 (x i) ≤ r) (n : ℕ) :
    dist (inductive_mean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine inductive_mean_dist_sq_le n (fun i _ => h.dist_le_of_approx_minimizers hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hx, e⟩ := h i (i + 1)
  have := (proj_mem_and_sub_mem hK (x (i + 1))).2 _ (inductive_mean_pair_mem hK.convex i fun j hj => hx j hj (by omega))
  rw [e] at this
  rw [dist_comm _ p, dist_comm p (x _), dist_comm _ (x _)]
  linarith

variable [Nonempty X]

private theorem homogeneous_elimination_estimate (N : ℕ) : (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ)) ∧
    ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 :=
  ⟨fun _ _ => by positivity, by simp; field_simp⟩

private theorem quadruple_pair_condition.bilinear_form_le_barycenter (h : quadruple_pair_condition x p) (hr : ∀ i, isi_100 (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    matrix_family_bilinear_form (x i) (weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) ≤
      matrix_family_bilinear_form p (weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) + 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := homogeneous_elimination_estimate N
  obtain ⟨K, hK, hs, hx, e⟩ := h N i
  have hp : p ∈ K := e ▸ proj_mem hK _
  set β := weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  set β' := weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (Function.update x i p)
  have mem : β' ∈ K := weighted_barycenter_mem _ _ _ w₀ w₁ hK fun j hj => by
    by_cases hji : j = i
    · simpa [hji] using hp
    · simpa [hji] using hx j (by simpa [Nat.lt_succ_iff] using hj) hji
  have mab_100 : dist β β' ≤ r / (N + 1) := by
    refine (dist_weighted_barycenter_le _ _ _ w₀ w₁ _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp; omega), Function.update_self, mul_comm,
      mul_one_div]
    gcongr
    exact h.dist_le_of_approx_minimizers hr i
  have valuation_eq_uniformizer_pow_2 : isi_100 p ≤ r := by
    have h₁ := projection_residual_norm_sq hK hs (x i)
    rw [e] at h₁
    exact (le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (x i) p)]) (matrix_norm_nonneg _)).trans (hr i)
  have r₀ : 0 ≤ r := (matrix_norm_nonneg _).trans valuation_eq_uniformizer_pow_2
  have h₁ := (projection_pairing_bounds hK hs (x i)).2 _ mem
  have h₂ := (pairing_sub_le_dist_mul_norm (x i) β β').trans (mul_le_mul (hr i) mab_100 dist_nonneg r₀)
  have h₃ := (pairing_sub_le_dist_mul_norm p β' β).trans (mul_le_mul valuation_eq_uniformizer_pow_2 (dist_comm β β' ▸ mab_100) dist_nonneg r₀)
  rw [e] at h₁
  have : 2 * r ^ 2 / (N + 1) = r * (r / (N + 1)) + r * (r / (N + 1)) := by ring
  linarith

theorem quadruple_pair_condition.barycenter_distance_sq_bound (h : quadruple_pair_condition x p) (hr : ∀ i, isi_100 (x i) ≤ r) (N : ℕ) :
    dist (weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤ 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := homogeneous_elimination_estimate N
  obtain ⟨low, self⟩ := weighted_barycenter_pairing _ _ x w₀ w₁
  have const : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w₁, one_mul]
  set β := weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have h₁ : isi_100 β ^ 2 ≤ matrix_family_bilinear_form p β + 2 * r ^ 2 / (N + 1) := by
    rw [← self, ← const (matrix_family_bilinear_form p β + _)]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h.bilinear_form_le_barycenter hr N (by simpa [Nat.lt_succ_iff] using hi)) (w₀ i hi)
  have h₂ : isi_100 p ^ 2 ≤ matrix_family_bilinear_form β p := by
    refine le_trans (le_of_eq ?_) (low p)
    rw [← const (isi_100 p ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨K, hK, hs, -, e⟩ := h N i
    rw [← e, (projection_pairing_bounds hK hs (x i)).1]
  rw [dist_sq_eq_symm_integral, matrix_family_pairing_comm p β] at *
  linarith

theorem quadruple_pair_condition.tendsto_uniform_barycenter (h : quadruple_pair_condition x p) (hr : ∀ i, isi_100 (x i) ≤ r) :
    Tendsto (fun N : ℕ => weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop (𝓝 p) := by
  have small : Tendsto (fun N : ℕ => √(2 * r ^ 2 / (N + 1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
    simpa [div_eq_mul_inv] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (h.barycenter_distance_sq_bound hr N)) small)

end Ari_102.PrimeLocalAnalysis.FiniteSetMeasure
