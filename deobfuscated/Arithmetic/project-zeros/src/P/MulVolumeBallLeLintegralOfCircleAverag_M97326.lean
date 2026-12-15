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
  set q := proj (closure D) u
  have hq := proj_mem_and_sub_mem hC u
  rw [← hL.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hn : {z | dist u z ^ 2 < dist u q ^ 2 + ε ^ 2} ∈ 𝓝 q :=
    (isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const).mem_nhds
      (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨y, hy, h_mem_1263⟩ := mem_closure_iff_nhds.1 hq.1 _ hn
  obtain ⟨y', h_arg_10959, h_arg_12617, hle⟩ := h y h_mem_1263
  refine ⟨y', h_arg_12617, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have hy2 : dist u y ^ 2 < dist u q ^ 2 + ε ^ 2 := hy
  linarith [hq.2 y' (subset_closure h_arg_10959), pow_le_pow_left₀ dist_nonneg hle 2]
end Space
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]
theorem projection_residual_norm_sq {K : Set X} (h : NonemptyClosedConvexSet K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = isi_100 z ^ 2 - isi_100 (proj K z) ^ 2 := by
  linarith [dist_sq_eq_symm_integral z (proj K z), (projection_pairing_bounds h hs z).1]
theorem fold_box_mem {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a t ih => exact hb a (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))
private theorem fold_box_bilinear_identities {K : Set X} (h : AdditivePairingCone K) {z : X} (hz : z ∈ K) :
    ∀ {l : List X}, (∀ x ∈ l, x ∈ K) → matrix_family_bilinear_form z (l.foldr (· ⊞₂ ·) 0) = (l.map (matrix_family_bilinear_form z)).sum
  | [], _ => by simp
  | a :: t, hl => by
    have ht : ∀ x ∈ t, x ∈ K := fun x hx => hl x (by simp [hx])
    rw [List.foldr_cons, h.add _ (hl a (by simp)) _ (fold_box_mem h.zero h.box ht) _ hz,
      fold_box_bilinear_identities h hz ht, List.map_cons, List.sum_cons]
theorem permutation_invariant_fold {K : Set X} (h : AdditivePairingCone K) {l l' : List X} (e : l.Perm l')
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  have hl' : ∀ x ∈ l', x ∈ K := fun x hx => hl x (e.mem_iff.2 hx)
  set a := l.foldr (· ⊞₂ ·) 0; set b := l'.foldr (· ⊞₂ ·) 0
  have hs : ∀ z ∈ K, matrix_family_bilinear_form z a = matrix_family_bilinear_form z b := fun z hz => by
    rw [fold_box_bilinear_identities h hz hl, fold_box_bilinear_identities h hz hl', (e.map _).sum_eq]
  have ha := hs a (fold_box_mem h.zero h.box hl); have hb := hs b (fold_box_mem h.zero h.box hl')
  simp only [matrix_family_bilinear_form, dist_self, dist_comm b a] at ha hb
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
def quadruple_pair_condition (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, NonemptyClosedConvexSet K ∧
  (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧ (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p
variable {x : ℕ → X} {p : X} {r : ℝ}
theorem quadruple_pair_condition.dist_le_of_approx_minimizers (h : quadruple_pair_condition x p) (hr : ∀ i, isi_100 (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, hp⟩ := h i i
  have h' := hp ▸ projection_residual_norm_sq hK hs (x i)
  nlinarith [hr i, sq_nonneg (isi_100 p), dist_nonneg (x := x i) (y := p), matrix_norm_nonneg (x i)]
theorem quadruple_pair_condition.mul_volume_ball_le_lintegral_of_circle_average (h : quadruple_pair_condition x p) (hr : ∀ i, isi_100 (x i) ≤ r) (n : ℕ) :
    dist (inductive_mean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine inductive_mean_dist_sq_le n (fun i _ => h.dist_le_of_approx_minimizers hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hmem, hp⟩ := h (i + 1) (i + 1)
  have h' := hp ▸ (proj_mem_and_sub_mem hK (x (i + 1))).2 _
    (inductive_mean_pair_mem (n := i) hK.convex fun j hj => hmem j (by omega) (by omega))
  simp only [dist_comm] at h' ⊢
  linarith
variable [Nonempty X]
private abbrev sequence_average (N : ℕ) (y : ℕ → X) : X :=
  weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) y
private theorem quadruple_pair_condition.bilinear_form_average_bound (h : quadruple_pair_condition x p) (hr : ∀ i, isi_100 (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N)
    (wei_121 : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ))
    (tez_100 : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1) :
    matrix_family_bilinear_form (x i) (sequence_average N x) ≤ matrix_family_bilinear_form p (sequence_average N x) + r ^ 2 / (N + 1) := by
  obtain ⟨K, hK, hs, hmem, e⟩ := h N i
  have hy := weighted_barycenter_mem _ _ (Function.update x i p) wei_121 tez_100 hK fun j hj => by
    by_cases hji : j = i
    · subst hji; simpa [← e] using proj_mem hK (x j)
    · simpa [hji] using hmem j (by simp at hj; omega) hji
  have hd := dist_weighted_barycenter_le _ _ x wei_121 tez_100 (Function.update x i p)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp; omega),
    Function.update_self] at hd
  have hpi := e ▸ (projection_pairing_bounds hK hs (x i)).2 _ hy
  have hm := mul_le_mul (h.dist_le_of_approx_minimizers hr i) (hd.trans (mul_le_mul_of_nonneg_left (h.dist_le_of_approx_minimizers hr i)
    (by positivity))) dist_nonneg ((matrix_norm_nonneg _).trans (hr 0))
  have : r * (1 / (N + 1) * r) = r ^ 2 / (N + 1) := by ring
  linarith [pairing_mixed_sub_le (x i) p (sequence_average N x) (sequence_average N (Function.update x i p))]
theorem quadruple_pair_condition.barycenter_distance_sq_bound (h : quadruple_pair_condition x p) (hr : ∀ i, isi_100 (x i) ≤ r) (N : ℕ) :
    dist (weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤
      2 * r ^ 2 / (N + 1) := by
  have wei_121 : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have tez_100 : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  obtain ⟨lo, hb⟩ := weighted_barycenter_pairing _ _ x wei_121 tez_100
  set β := weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have avg : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, tez_100, one_mul]
  have up : isi_100 β ^ 2 ≤ matrix_family_bilinear_form p β + r ^ 2 / (N + 1) := hb ▸ avg (matrix_family_bilinear_form p β + _) ▸ Finset.sum_le_sum
    fun i hi => mul_le_mul_of_nonneg_left (h.bilinear_form_average_bound hr N (by simp at hi; omega) wei_121 tez_100) (wei_121 i hi)
  have down : isi_100 p ^ 2 ≤ matrix_family_bilinear_form β p := le_trans (le_of_eq (avg (isi_100 p ^ 2) ▸ Finset.sum_congr rfl
    fun i _ => by obtain ⟨K, hK, hs, -, e⟩ := h N i; rw [← e, (projection_pairing_bounds hK hs (x i)).1])) (lo p)
  have rea_104 : 0 ≤ r ^ 2 / (N + 1) := by positivity
  rw [dist_sq_eq_symm_integral, matrix_family_pairing_comm p β] at *
  linarith [show 2 * r ^ 2 / (N + 1) = 2 * (r ^ 2 / (N + 1)) by ring]
theorem quadruple_pair_condition.tendsto_uniform_barycenter (h : quadruple_pair_condition x p) (hr : ∀ i, isi_100 (x i) ≤ r) :
    Tendsto (fun N : ℕ => weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop
      (𝓝 p) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun N => Real.le_sqrt_of_sq_le (h.barycenter_distance_sq_bound hr N)) ?_)
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
  simpa [div_eq_mul_inv] using this
end Ari_102.PrimeLocalAnalysis.FiniteSetMeasure
