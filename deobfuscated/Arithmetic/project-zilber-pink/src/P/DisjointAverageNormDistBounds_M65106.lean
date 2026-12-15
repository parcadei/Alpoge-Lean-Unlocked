module

public import P.AdjointSubEqSmulImaginaryUnit_M90368

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

section Cone
variable {X Y : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] [MetricSpace Y] [MetricCone Y]
  [Had_100 Y]
def sequence_condition (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧
    ∀ n, f (x n) = x (Equiv.swap i j n)
def transcendence_under_algebraic_extension (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (inductive_mean x)
def partial_sum (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => partial_sum x n ⊞₂ x n
theorem partial_sum_eq_add_bound (x : ℕ → X) (n : ℕ) : partial_sum x n = large_parameter_bound_add x n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ⊞₂ x n) ih
theorem partial_sum_eq_smul_inductive_mean (x : ℕ → X) (n : ℕ) :
    partial_sum x (n + 1) = ((n : ℝ≥0) + 1) • inductive_mean x n := by
  rw [partial_sum_eq_add_bound, inductive_mean_eq_scaled_sum, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem sum_form_le_partial_sum_form (x : ℕ → X) (n : ℕ) (ξ : X) :
    ∑ i ∈ Finset.range n, matrix_family_bilinear_form (x i) ξ ≤ matrix_family_bilinear_form (partial_sum x n) ξ := by
  simpa only [matrix_family_pairing_comm ξ, partial_sum_eq_add_bound] using sum_pairing_le_pairing_sum ξ x n
variable {x : ℕ → X}

private structure SphericalVarianceBound (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [Had_100 X] in
private theorem map_zero_of_nnreal_homogeneous {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) :
    f 0 = 0 := by
  simpa using hs 0 0
omit [Had_100 X] in
theorem sequence_condition.witt_matrix_residue_comparison (h : sequence_condition x) (i : ℕ) : isi_100 (x i) = isi_100 (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  simpa [isi_100, hx, map_zero_of_nnreal_homogeneous hs] using hf.dist_eq (x 0) 0
omit [MetricCone X] [Had_100 X] in
private theorem dist_eq_of_swap_fixed {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  simpa [hy, hx] using (hf.dist_eq y (x i)).symm
private def disjoint_average_norm_dist_bounds (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; weighted_barycenter (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem sum_shifted_fin_add_cases (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
private theorem sequence_condition.dist_average_eq_dist_first (h : sequence_condition x) {n i : ℕ} (hi : i ≤ n) :
    dist (disjoint_average_norm_dist_bounds x n) (x i) = dist (disjoint_average_norm_dist_bounds x n) (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h i 0
  refine dist_eq_of_swap_fixed hf hx ?_
  haveI : Nonempty X := ⟨0⟩
  have w : ∀ k ∈ Finset.range (n + 1), (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [disjoint_average_norm_dist_bounds, map_weighted_barycenter _ _ _ w (sum_shifted_fin_add_cases n) hf]
  simp only [hx]
  exact weighted_barycenter_reindex _ _ x w (sum_shifted_fin_add_cases n) _ (Equiv.swap i 0) fun k => by
    simp only [Finset.mem_range, Equiv.swap_apply_def]; split_ifs <;> omega
private theorem sequence_condition.average_dist_sq_le_mean_dist_sq (h : sequence_condition x) (n : ℕ) (y : X) :
    dist y (disjoint_average_norm_dist_bounds x n) ^ 2 + dist (disjoint_average_norm_dist_bounds x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  haveI : Nonempty X := ⟨0⟩
  have hs : dist y (disjoint_average_norm_dist_bounds x n) ^ 2 +
      ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (disjoint_average_norm_dist_bounds x n) (x i) ^ 2 ≤ _ :=
    barycenter_variance_le _ _ x (fun _ _ => by positivity) (sum_shifted_fin_add_cases n) y
  rw [Finset.sum_congr rfl fun i hi => congrArg (fun d => 1 / ((n : ℝ) + 1) * d ^ 2)
    (h.dist_average_eq_dist_first (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), ← Finset.sum_mul, sum_shifted_fin_add_cases,
    one_mul] at hs
  rwa [Finset.mul_sum]
private theorem sequence_condition.average_dist_sq_le_radius_sq (h : sequence_condition x) (n : ℕ) {y : X} {r : ℝ}
    (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (disjoint_average_norm_dist_bounds x n) ^ 2 + dist (disjoint_average_norm_dist_bounds x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have := h.average_dist_sq_le_mean_dist_sq n y
  rw [Finset.sum_congr rfl fun i hi =>
    congrArg (· ^ 2) (hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at this
  convert this using 1; push_cast; field_simp
private theorem sequence_condition.cauchy_sequence_of_averages (h : sequence_condition x) : CauchySeq (disjoint_average_norm_dist_bounds x) := by
  have key : ∀ n m, n ≤ m →
      dist (disjoint_average_norm_dist_bounds x m) (disjoint_average_norm_dist_bounds x n) ^ 2 + dist (disjoint_average_norm_dist_bounds x n) (x 0) ^ 2 ≤ dist (disjoint_average_norm_dist_bounds x m) (x 0) ^ 2 :=
    fun n m hnm => h.average_dist_sq_le_radius_sq n fun i hi => h.dist_average_eq_dist_first (hi.trans hnm)
  have hbdd : BddAbove (Set.range fun n => dist (disjoint_average_norm_dist_bounds x n) (x 0) ^ 2) :=
    ⟨isi_100 (x 0) ^ 2, by
      rintro _ ⟨n, rfl⟩
      have := h.average_dist_sq_le_radius_sq n (y := 0) fun i _ => (dist_comm _ _).trans (h.witt_matrix_residue_comparison i)
      nlinarith [sq_nonneg (dist 0 (disjoint_average_norm_dist_bounds x n))]⟩
  have ht := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => by
    nlinarith [key n (n + 1) n.le_succ]) hbdd
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have := key N n hn
  have := le_ciSup hbdd n
  have h2 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h2
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
private theorem sequence_condition.exists_center_of_proper_1 (h : sequence_condition x) : ∃ p, SphericalVarianceBound x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.cauchy_sequence_of_averages
  refine ⟨p, fun i => tendsto_nhds_unique (hp.dist tendsto_const_nhds)
    ((hp.dist tendsto_const_nhds).congr' ?_), fun y r hy => ?_⟩
  · filter_upwards [eventually_ge_atTop i] with n hn using (h.dist_average_eq_dist_first hn).symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  have hu : Tendsto (fun i => if i < N then dist y (x i) ^ 2 else r ^ 2) atTop (𝓝 (r ^ 2)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun i hi => by simp [not_lt.2 hi]⟩)
  refine le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
    (hu.cesaro.comp (tendsto_add_atTop_nat 1)) (.of_forall fun n => (h.average_dist_sq_le_mean_dist_sq n y).trans ?_)
  simp only [Function.comp_apply, Nat.cast_succ, one_div]
  gcongr with i
  split_ifs with hi
  · rfl
  · exact pow_le_pow_left₀ dist_nonneg (hN i (not_lt.1 hi)) 2
omit [MetricCone X] [Had_100 X] in
private theorem SphericalVarianceBound.eq_center_of_eventual_dist_le {p y : X} (hp : SphericalVarianceBound x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ y p])
omit [MetricCone X] [Had_100 X] in
private theorem SphericalVarianceBound.nor_100 {p : X} (hp : SphericalVarianceBound x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p :=
  hp.eq_center_of_eventual_dist_le (hx.mono fun i hi => by rw [← hi, hf.dist_eq, hp.dist_eq])
private theorem SphericalVarianceBound.inductive_mean_dist_sq_le_1 {p : X} (hp : SphericalVarianceBound x p) (h : sequence_condition x) (n : ℕ) :
    dist (inductive_mean x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine inductive_mean_dist_sq_le n (fun i _ => by rw [dist_comm, hp.dist_eq]) fun i _ => ?_
  rw [hp.dist_eq]
  refine hp.var _ _ ((eventually_gt_atTop (i + 1)).mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j (i + 1)
  refine (dist_eq_of_swap_fixed hf hx ?_).le
  rw [isometry_inductive_mean hf]
  exact dist_le_zero.1 (dist_inductive_mean_le (r := 0) i fun k hk => by
    simp [hx, Equiv.swap_apply_of_ne_of_ne (show k ≠ j by omega) (show k ≠ i + 1 by omega)])
private theorem SphericalVarianceBound.tendsto_of_controlled_product {p : X} (hp : SphericalVarianceBound x p) (h : sequence_condition x) :
    Tendsto (inductive_mean x) atTop (𝓝 p) := by
  have := (squeeze_zero (fun n => sq_nonneg _) (fun n => (hp.inductive_mean_dist_sq_le_1 h n).trans_eq
    (div_eq_mul_one_div _ _)) (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2))).sqrt
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa [Real.sqrt_sq dist_nonneg] using this)
private theorem sequence_condition.measure_structure_of_condition (h : sequence_condition x) : SphericalVarianceBound x (transcendence_under_algebraic_extension x) := by
  obtain ⟨p, hp⟩ := h.exists_center_of_proper_1
  rwa [show transcendence_under_algebraic_extension x = p from (hp.tendsto_of_controlled_product h).limUnder_eq]
theorem sequence_condition.inductive_mean_dist_sq_le_1 (h : sequence_condition x) (n : ℕ) :
    dist (inductive_mean x n) (transcendence_under_algebraic_extension x) ^ 2 ≤ dist (x 0) (transcendence_under_algebraic_extension x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]; exact h.measure_structure_of_condition.inductive_mean_dist_sq_le_1 h n
theorem sequence_condition.tendsto_of_controlled_product (h : sequence_condition x) : Tendsto (inductive_mean x) atTop (𝓝 (transcendence_under_algebraic_extension x)) :=
  h.measure_structure_of_condition.tendsto_of_controlled_product h
theorem sequence_condition.fixed_of_eventually_fixed_isometry (h : sequence_condition x) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (transcendence_under_algebraic_extension x) = transcendence_under_algebraic_extension x :=
  h.measure_structure_of_condition.nor_100 hf hx
theorem sequence_condition.algebraic_extension_element_fixed (h : sequence_condition x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (transcendence_under_algebraic_extension x) = transcendence_under_algebraic_extension x :=
  h.fixed_of_eventually_fixed_isometry hf ((eventually_gt_atTop (i + j)).mono fun n hn => by
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
theorem sequence_condition.self_pairing_eq_square (h : sequence_condition x) (i : ℕ) : matrix_family_bilinear_form (x i) (transcendence_under_algebraic_extension x) = isi_100 (transcendence_under_algebraic_extension x) ^ 2 := by
  have key : ∀ a : ℝ≥0, dist (a • transcendence_under_algebraic_extension x) (transcendence_under_algebraic_extension x) ^ 2 + dist (transcendence_under_algebraic_extension x) (x 0) ^ 2 ≤
      dist (a • transcendence_under_algebraic_extension x) (x 0) ^ 2 := fun a =>
    h.measure_structure_of_condition.var _ _ (.of_forall fun k => by
      obtain ⟨f, hf, hs, hx⟩ := h 0 k
      exact (dist_eq_of_swap_fixed hf hx (by rw [hs, h.algebraic_extension_element_fixed hf hx])).ge)
  have e : matrix_family_bilinear_form (x i) (transcendence_under_algebraic_extension x) = matrix_family_bilinear_form (x 0) (transcendence_under_algebraic_extension x) := by
    simp only [matrix_family_bilinear_form, h.witt_matrix_residue_comparison i, dist_comm (x i), h.measure_structure_of_condition.dist_eq i, dist_comm (x 0)]
  have com_109 := key 0
  have mul_106 := key 2
  simp only [dist_sq_eq_symm_integral, gauss_valuation_smul, bilinear_form_smul_left, pairing_self_eq_norm_sq, MetricCone.nnreal_zero_smul, prime_local_map_zero,
    bilinear_form_zero_left] at com_109 mul_106
  rw [e, matrix_family_pairing_comm]
  push_cast at com_109 mul_106
  ring_nf at com_109 mul_106 ⊢
  linarith
theorem sequence_condition.squared_norm_difference_identity (h : sequence_condition x) (i : ℕ) :
    dist (x i) (transcendence_under_algebraic_extension x) ^ 2 = isi_100 (x 0) ^ 2 - isi_100 (transcendence_under_algebraic_extension x) ^ 2 := by
  rw [dist_sq_eq_symm_integral, h.self_pairing_eq_square i, h.witt_matrix_residue_comparison i]; ring
theorem sequence_condition.sequence_limit_norm_le_initial (h : sequence_condition x) : isi_100 (transcendence_under_algebraic_extension x) ≤ isi_100 (x 0) := by
  nlinarith [h.squared_norm_difference_identity 0, sq_nonneg (dist (x 0) (transcendence_under_algebraic_extension x)), matrix_norm_nonneg (transcendence_under_algebraic_extension x), matrix_norm_nonneg (x 0)]
theorem sequence_condition.limit_mem_closed_convex (h : sequence_condition x) {C : Set X} (hC : NonemptyClosedConvexSet C) (hx : ∀ᶠ i in atTop, x i ∈ C) :
    transcendence_under_algebraic_extension x ∈ C := by
  have hq := proj_mem_and_sub_mem hC (transcendence_under_algebraic_extension x)
  rw [← h.measure_structure_of_condition.eq_center_of_eventual_dist_le (y := proj C (transcendence_under_algebraic_extension x)) (hx.mono fun i hi => by
    rw [← h.measure_structure_of_condition.dist_eq i]
    nlinarith [hq.2 _ hi, sq_nonneg (dist (transcendence_under_algebraic_extension x) (proj C (transcendence_under_algebraic_extension x))),
      @dist_nonneg _ _ (proj C (transcendence_under_algebraic_extension x)) (x i), @dist_nonneg _ _ (transcendence_under_algebraic_extension x) (x i)])]
  exact hq.1
theorem bilinear_superlevel_nonempty_closed_convex {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ matrix_family_bilinear_form z ξ) : NonemptyClosedConvexSet {z | t ≤ matrix_family_bilinear_form z ξ} := by
  refine ⟨isClosed_le continuous_const (by unfold matrix_family_bilinear_form isi_100; fun_prop), fun u hu v wed_100 s hs => ?_, ne⟩
  have := pairing_measure_condition ξ u v s hs
  simp only [Set.mem_setOf_eq, matrix_family_pairing_comm _ ξ] at hu wed_100 ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hu), mul_nonneg hs.1 (sub_nonneg.2 wed_100)]
theorem sequence_condition.pairing_lower_bound (h : sequence_condition x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ matrix_family_bilinear_form (x i) ξ) :
    t ≤ matrix_family_bilinear_form (transcendence_under_algebraic_extension x) ξ :=
  h.limit_mem_closed_convex (bilinear_superlevel_nonempty_closed_convex (let ⟨i, hi⟩ := ht.exists; ⟨x i, hi⟩)) ht
theorem sequence_condition.invariant_under_reindexing (h : sequence_condition x) (ι : ℕ ↪ ℕ) : sequence_condition (x ∘ ι) ∧ transcendence_under_algebraic_extension (x ∘ ι) = transcendence_under_algebraic_extension x := by
  have h' : sequence_condition (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by simp [hx, ι.injective.map_swap]⟩
  refine ⟨h', ?_⟩
  have hι := ι.injective.nat_tendsto_atTop
  have v1 := h'.measure_structure_of_condition.var (transcendence_under_algebraic_extension x) _ (.of_forall fun i => (h.measure_structure_of_condition.dist_eq (ι i)).le)
  have v2 := h.measure_structure_of_condition.var (transcendence_under_algebraic_extension (x ∘ ι)) _ (.of_forall fun j => by
    obtain ⟨f, hf, hs, hx⟩ := h j (ι 0)
    refine (dist_eq_of_swap_fixed hf hx (h'.measure_structure_of_condition.nor_100 hf ?_)).le
    filter_upwards [hι.eventually_gt_atTop j, hι.eventually_gt_atTop (ι 0)] with n h1 h2
    simp only [Function.comp_apply, hx, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne'])
  simp only [Function.comp_apply, dist_comm (transcendence_under_algebraic_extension x)] at v1 v2
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ (transcendence_under_algebraic_extension (x ∘ ι)) (transcendence_under_algebraic_extension x)])
theorem sequence_condition.isometry_map_sequence_limit (h : sequence_condition x) {f : X → Y} (hf : Isometry f) : f (transcendence_under_algebraic_extension x) = transcendence_under_algebraic_extension (f ∘ x) :=
  (((hf.continuous.tendsto _).comp h.tendsto_of_controlled_product).congr fun n => isometry_inductive_mean hf x n).limUnder_eq.symm
theorem lower_bound_nonpos {ξ : X} {C t : ℝ} (h : ∀ n, isi_100 (partial_sum x n) ^ 2 ≤ C * n)
    (ht : ∀ i, t ≤ matrix_family_bilinear_form (x i) ξ) :
    t ≤ 0 := by
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (C * isi_100 ξ ^ 2 / t ^ 2)
  have h2 : ∑ i ∈ Finset.range (n + 1), t ≤ _ := Finset.sum_le_sum fun i _ => ht i
  have h3 := abs_le.1 (abs_bilinear_form_le_1 (partial_sum x (n + 1)) ξ)
  have h4 := h (n + 1)
  rw [div_lt_iff₀ (by positivity)] at hn
  simp at h2 h4
  nlinarith [mul_self_le_mul_self (by positivity) (h2.trans (sum_form_le_partial_sum_form x (n + 1) ξ)),
    sq_le_sq' h3.1 h3.2, mul_le_mul_of_nonneg_right h4 (sq_nonneg (isi_100 ξ)),
    mul_lt_mul_of_pos_left hn (by positivity : (0 : ℝ) < n + 1)]

private theorem sequence_condition.center_add_smul_identity (h : sequence_condition x) (r : ℝ≥0) {y : ℕ → X}
    (hyi : ∀ i, y i = r • transcendence_under_algebraic_extension x ⊞₂ x i) : sequence_condition y ∧ transcendence_under_algebraic_extension y = (r + 1) • transcendence_under_algebraic_extension x := by
  have hy : sequence_condition y := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ => ⟨hf, hs, fun n => by
    rw [hyi, hyi, map_cone_add_of_dist_eq hf.lipschitz hs (hf.dist_eq _ _), hs, h.algebraic_extension_element_fixed hf hx, hx]⟩
  refine ⟨hy, ?_⟩
  have two : ∀ z : X, (r + 1) • z = r • z ⊞₂ z := fun z => by rw [← smul_add_smul_same, one_smul]
  have ne : (r + 1 : ℝ≥0) ≠ 0 := by positivity
  have v := hy.measure_structure_of_condition.var ((r + 1) • transcendence_under_algebraic_extension x) (dist (transcendence_under_algebraic_extension x) (x 0)) (.of_forall fun k => by
    rw [two, hyi]
    exact (dist_translate_scaled_sum _ _ _ _).trans_eq (by rw [dist_self, zero_add, h.measure_structure_of_condition.dist_eq]))
  have n0 : dist (transcendence_under_algebraic_extension y) (y 0) ≤ dist (transcendence_under_algebraic_extension x) (x 0) := by
    nlinarith [sq_nonneg (dist ((r + 1) • transcendence_under_algebraic_extension x) (transcendence_under_algebraic_extension y)), @dist_nonneg _ _ (transcendence_under_algebraic_extension y) (y 0),
      @dist_nonneg _ _ (transcendence_under_algebraic_extension x) (x 0)]
  have back : (r + 1)⁻¹ • transcendence_under_algebraic_extension y = transcendence_under_algebraic_extension x := h.measure_structure_of_condition.eq_center_of_eventual_dist_le (.of_forall fun i => by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (r + 1 : ℝ≥0))
    rw [← MetricCone.dist_smul_smul, smul_inv_smul₀ ne]
    have e2 := dist_translate_scaled_sum (r • transcendence_under_algebraic_extension x) (x i) (r • x i) (x i)
    rw [← two, dist_self, add_zero, MetricCone.dist_smul_smul, h.measure_structure_of_condition.dist_eq, ← hyi] at e2
    push_cast
    linarith [dist_triangle (transcendence_under_algebraic_extension y) (y i) ((r + 1) • x i), hy.measure_structure_of_condition.dist_eq i])
  rw [← back, smul_inv_smul₀ ne]
private theorem pairing_smul_add (b y : X) (r : ℝ≥0) : matrix_family_bilinear_form b (r • b ⊞₂ y) = r * isi_100 b ^ 2 + matrix_family_bilinear_form b y := by
  have l := pairing_box_add_of_opposite b (r • b) y
  have u1 := pairing_box_add_of_opposite (r • b ⊞₂ y) (r • b) y
  have mem_subfield_of_algebraic_sequence := pairing_box_add_of_opposite y (r • b) y
  rw [pairing_self_eq_norm_sq, norm_add_sq_1, gauss_valuation_smul, bilinear_form_smul_left, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm (r • b ⊞₂ y) b,
    matrix_family_pairing_comm (r • b ⊞₂ y) y] at u1
  rw [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, matrix_family_pairing_comm y b] at mem_subfield_of_algebraic_sequence
  rw [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq] at l
  rcases eq_zero_or_pos r with h0 | hpos
  · subst h0; simp
  · nlinarith [NNReal.coe_pos.2 hpos]
private theorem norm_sub_sq_eq (b u : X) (r : ℝ≥0) :
    dist (r • b ⊞₂ u) ((r + 1) • b) ^ 2 = isi_100 u ^ 2 + isi_100 b ^ 2 - 2 * matrix_family_bilinear_form b u := by
  rw [dist_sq_eq_symm_integral, norm_add_sq_1, gauss_valuation_smul, gauss_valuation_smul, bilinear_form_smul_left, matrix_family_bilinear_form_smul_right,
    matrix_family_pairing_comm (r • b ⊞₂ u), pairing_smul_add]
  push_cast; ring
private theorem sequence_condition.squared_distance_pairing_bound (h : sequence_condition x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    isi_100 (x n) ^ 2 + isi_100 y ^ 2 - 2 * matrix_family_bilinear_form y (transcendence_under_algebraic_extension x) ≤
      dist (r • transcendence_under_algebraic_extension x ⊞₂ x n) (r • transcendence_under_algebraic_extension x ⊞₂ y) ^ 2 := by
  obtain ⟨hY, hq⟩ := h.center_add_smul_identity r (y := fun i => r • transcendence_under_algebraic_extension x ⊞₂ x i) fun _ => rfl
  have v := (hq ▸ hY.measure_structure_of_condition).var (r • transcendence_under_algebraic_extension x ⊞₂ y) _ (hy.mono fun j hj => by
    obtain ⟨f, hf, hs, hx⟩ := h j n
    simpa [map_cone_add_of_dist_eq hf.lipschitz hs (hf.dist_eq _ _), hs, h.algebraic_extension_element_fixed hf hx, hj f hf hs hx, hx] using
      (hf.dist_eq (r • transcendence_under_algebraic_extension x ⊞₂ y) (r • transcendence_under_algebraic_extension x ⊞₂ x n)).le)
  beta_reduce at v
  rw [dist_comm ((r + 1) • transcendence_under_algebraic_extension x), norm_sub_sq_eq, norm_sub_sq_eq] at v
  rw [dist_comm (r • transcendence_under_algebraic_extension x ⊞₂ x n), h.witt_matrix_residue_comparison n, matrix_family_pairing_comm y]
  linarith [matrix_family_pairing_comm (x 0) (transcendence_under_algebraic_extension x), h.self_pairing_eq_square 0]
omit [MetricCone X] [MetricCone Y] in
private theorem midpoint_contraction_error {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm : dist u (mid u v) = 1 / 2 * dist u v := dist_interpolate_1 u v ht
  have hm' : dist (mid u v) v = (1 - 1 / 2) * dist u v := dist_segment_right_1 u v ht
  have hu := hc.dist_le_mul (mid u v) u
  have wed_100 := hc.dist_le_mul (mid u v) v
  rw [dist_comm (mid u v) u, NNReal.coe_one, one_mul, hm] at hu
  rw [NNReal.coe_one, one_mul, hm'] at wed_100
  nlinarith [dist_midpoint_sq_le (c u) (c v) (c (mid u v)), @dist_nonneg _ _ (c (mid u v)) (c u),
    @dist_nonneg _ _ (c (mid u v)) (c v), @dist_nonneg _ _ u v]
section HomogeneousEliminationData
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : HomogeneousEliminationData n n' y) (hz : HomogeneousEliminationData n n' z)
include o hy
private theorem elimination_data_add_smul (a : ℝ≥0) : HomogeneousEliminationData n n' (y ⊞₂ a • n) :=
  HomogeneousEliminationData.box o hy ((elimination_data_of_sum_eq_zero o).smul a)
private theorem cancel_opposite_rays (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  rw [← (HomogeneousEliminationData.opposite_translations_cancel ((binary_sum_comm _ _).trans o) (elimination_data_add_smul o hy a).symm a t).1,
    HomogeneousEliminationData.presentation_support_restriction (compatible_pair_smul_1 o a) (hy.bilinear_rat_smul_left a)]
include hz
private theorem add_smul_add_smul_1 (a t : ℝ≥0) :
    (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 o t) ((elimination_data_add_smul o hy a).bilinear_rat_smul_left t) (hz.bilinear_rat_smul_left t),
    binary_sum_comm (y ⊞₂ a • n) z, ← HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 o a) (hz.bilinear_rat_smul_left a) (hy.bilinear_rat_smul_left a),
    binary_sum_comm z y, (HomogeneousEliminationData.opposite_translations_cancel o (HomogeneousEliminationData.box o hy hz) a t).1]
end HomogeneousEliminationData

private structure HomogeneousOppositeMap (c : X → Y) (b : X) (b' : Y) : Prop where
  exists_eval_growth_lipschitz : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  witt_matrix_residue_comparison : ∀ y, isi_100 (c y) = isi_100 y
  adj_100 : c b ⊞₂ b' = 0
  par : ∀ y, HomogeneousEliminationData (c b) b' (c y)
  independent_sum_matrix_estimate : ∀ y, matrix_family_bilinear_form (c y) (c b) = matrix_family_bilinear_form y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop
    (𝓝 (dist (c y) (c z)))

namespace HomogeneousOppositeMap
variable {c : X → Y} {b : X} {b' : Y}
private theorem compatible_pair_of_eval_ne_zero (hc : HomogeneousOppositeMap c b b') : b' ⊞₂ c b = 0 :=
  (binary_sum_comm _ _).trans hc.adj_100
private theorem opposite_map_preserves_scaled_sum (hc : HomogeneousOppositeMap c b b') (y : X) (r : ℝ≥0) :
    c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [map_cone_add_of_dist_eq hc.exists_eval_growth_lipschitz hc.smul ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, hc.witt_matrix_residue_comparison, hc.witt_matrix_residue_comparison, hc.smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right,
      hc.independent_sum_matrix_estimate])), hc.smul]
private theorem tendsto_cone_add (hc : HomogeneousOppositeMap c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim := ((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)
  rw [sub_self] at lim
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => (le_abs_self _).trans (Real.abs_le_sqrt
    (y := dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2) ?_))
    (by simpa using lim.sqrt)
  have m := midpoint_contraction_error hc.exists_eval_growth_lipschitz (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.opposite_map_preserves_scaled_sum, hc.opposite_map_preserves_scaled_sum, HomogeneousEliminationData.dist_translate_scaled_sum (compatible_pair_smul_1 hc.adj_100 r) ((hc.par y).bilinear_rat_smul_left r)
    ((hc.par z).bilinear_rat_smul_left r), ← hc.opposite_map_preserves_scaled_sum, ← hc.opposite_map_preserves_scaled_sum] at m
  rw [← add_smul_add_smul_1 hc.adj_100 (hc.par y) (hc.par z), ← hc.opposite_map_preserves_scaled_sum, ← hc.opposite_map_preserves_scaled_sum,
    binary_sum_comm (r • b) y, binary_sum_comm (r • b) z]
  show dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, MetricCone.dist_smul_smul]
  push_cast
  nlinarith [m]
private theorem closure_ray_comparison (hc : HomogeneousOppositeMap c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (wed_100 : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← isClosed_closure.closure_eq]
  refine map_mem_closure₂ continuous_pair_add hu wed_100 ?_
  rintro _ ⟨y, hy, t, rfl⟩ _ ⟨z, hz, s, rfl⟩
  rw [add_smul_add_smul_1 hc.compatible_pair_of_eval_ne_zero (hc.par y).symm (hc.par z).symm]
  refine mem_closure_of_tendsto
    (f := fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (t + s)) • b')
    (b := atTop) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_)
      (hc.tendsto_cone_add y z)))
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
  rw [← cancel_opposite_rays hc.adj_100 (HomogeneousEliminationData.box hc.adj_100 (hc.par y) (hc.par z)) (r + r) (t + s)]
  exact (dist_translate_scaled_sum _ _ _ _).trans_eq (by rw [dist_self, add_zero])
end HomogeneousOppositeMap

private theorem sequence_condition.partial_sum_pairing_nonpos (h : sequence_condition x) {c : X → Y} {b' : Y}
    (hc : HomogeneousOppositeMap c (transcendence_under_algebraic_extension x) b') (n : ℕ) :
    matrix_family_bilinear_form (partial_sum (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  obtain ⟨𝒦, mem⟩ : ∃ 𝒦 : Set X, ∀ y, y ∈ 𝒦 ↔ ∀ᶠ j in atTop, ∀ f : X → X, Isometry f →
      (∀ (a : ℝ≥0) y, f (a • y) = a • f y) → (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y :=
    ⟨setOf _, fun _ => Iff.rfl⟩
  have height_bound_scaled_monomial : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz =>
    (mem _).2 ((((mem y).1 hy).and ((mem z).1 hz)).mono fun j hj f hf hs hx => by
      rw [map_cone_add_of_dist_eq hf.lipschitz hs (hf.dist_eq _ _), hj.1 f hf hs hx, hj.2 f hf hs hx])
  refine closure_minimal (t := {w | matrix_family_bilinear_form w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (by unfold matrix_family_bilinear_form isi_100; fun_prop) continuous_const)
    ((fun m hm => ?_ : ∀ m ≤ n, partial_sum (fun i => c (x i) ⊞₂ b') m ∈
      closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) n le_rfl)
  · rintro _ ⟨y, hy, t, rfl⟩
    have lim := ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.squared_distance_pairing_bound ((mem y).1 hy))
    rw [dist_sq_eq_symm_integral, hc.witt_matrix_residue_comparison, hc.witt_matrix_residue_comparison] at lim
    show matrix_family_bilinear_form _ _ ≤ 0
    rw [HomogeneousEliminationData.pairing_box_add_of_opposite hc.compatible_pair_of_eval_ne_zero (hc.par (x n)).symm (elimination_data_add_smul hc.compatible_pair_of_eval_ne_zero (hc.par y).symm t),
      matrix_family_pairing_comm _ (c (x n)), HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 hc.compatible_pair_of_eval_ne_zero t) ((hc.par y).symm.bilinear_rat_smul_left t)
        ((hc.par (x n)).symm.bilinear_rat_smul_left t),
      matrix_family_pairing_comm _ b', HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 hc.compatible_pair_of_eval_ne_zero t) ((hc.par y).symm.bilinear_rat_smul_left t)
        ((elimination_data_of_sum_eq_zero hc.compatible_pair_of_eval_ne_zero).bilinear_rat_smul_left t)]
    simp only [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, (norm_pairing_dist_of_sum_eq_zero hc.adj_100).1, hc.witt_matrix_residue_comparison, matrix_family_pairing_comm b' (c y),
      eq_neg_of_add_eq_zero_right (hc.par y), eq_neg_of_add_eq_zero_right (hc.par (x n)), hc.independent_sum_matrix_estimate,
      h.self_pairing_eq_square]
    linarith
  induction m with
  | zero => exact subset_closure ⟨0, (mem _).2 (.of_forall fun j f _ hs _ => map_zero_of_nnreal_homogeneous hs),
      0, by simpa [partial_sum] using (hc.smul 0 0).symm⟩
  | succ m ih =>
    refine hc.closure_ray_comparison (fun r => (mem _).2 (.of_forall fun j f hf hs hx => by
      rw [hs, h.algebraic_extension_element_fixed hf hx])) height_bound_scaled_monomial (ih (by omega)) (subset_closure ⟨x m, (mem _).2 ?_, 1, by
        rw [one_smul]⟩)
    filter_upwards [eventually_gt_atTop n] with j hj f hf hs hx
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
private theorem sequence_condition.partial_sum_norm_sq_le (h : sequence_condition x) {c : X → Y} {b' : Y}
    (hc : HomogeneousOppositeMap c (transcendence_under_algebraic_extension x) b') (n : ℕ) :
    isi_100 (partial_sum (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (transcendence_under_algebraic_extension x) ^ 2 := by
  induction n with
  | zero => simp [partial_sum]
  | succ n ih =>
    have pu := hc.par (x n)
    unfold HomogeneousEliminationData at pu
    rw [hc.independent_sum_matrix_estimate, h.self_pairing_eq_square] at pu
    show isi_100 (partial_sum (fun i => c (x i) ⊞₂ b') n ⊞₂ (c (x n) ⊞₂ b')) ^ 2 ≤ _
    rw [norm_add_sq_1, norm_add_sq_1, hc.witt_matrix_residue_comparison, (norm_pairing_dist_of_sum_eq_zero hc.adj_100).1, hc.witt_matrix_residue_comparison, h.squared_norm_difference_identity 0,
      h.witt_matrix_residue_comparison n]
    push_cast
    rw [h.squared_norm_difference_identity 0] at ih
    linarith [h.partial_sum_pairing_nonpos hc n]
end Cone
variable {K : Type} [Field K] {M N : Fin_101.{0} K}
theorem exists_common_compatible_element {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') : NonemptyClosedConvexSet {z | Mri_100.weighted_witt_matrix_condition n n' z} :=
  h.exists_common_compatible_element
theorem nonempty_closed_convex_halfspace (u : M.F) : NonemptyClosedConvexSet {z | 0 ≤ matrix_family_bilinear_form z u} :=
  bilinear_superlevel_nonempty_closed_convex ⟨0, by simp⟩
theorem sequence_condition.sum_sq_dist_le_card_mul_sq {H : ℕ → M.F} (h : sequence_condition H) {c : Fin_101.MeasurePreservingSubmoduleMap M N} {b' : N.F}
    (hc : Fin_101.CompatibleMeasureSubspaces c (transcendence_under_algebraic_extension H) b')
    (n : ℕ) : isi_100 (partial_sum (fun i => c.adjoint_sub_eq_smul_imaginary_unit (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (transcendence_under_algebraic_extension H) ^ 2 :=
  h.partial_sum_norm_sq_le ⟨c.action_map_lipschitz, c.action_smul, c.integral_test_invariant_2, hc.adj_100,
    fun y => hc.adj_100.weighted_condition_iff_elimination.1 (hc.the_104 y), hc.independent_sum_matrix_estimate, hc.dist_eq⟩ n
end Ari_102.PrimeLocalAnalysis
