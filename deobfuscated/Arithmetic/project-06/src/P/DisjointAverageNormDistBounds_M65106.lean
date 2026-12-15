module

public import P.AdjointSubEqSmulImaginaryUnit_M90368

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

section Cone
variable {X Y : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] [MetricSpace Y] [MetricCone Y] [Had_100 Y]
def sequence_condition (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧ ∀ n, f (x n) = x (Equiv.swap i j n)
def transcendence_under_algebraic_extension (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (inductive_mean x)
def partial_sum (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => partial_sum x n ⊞₂ x n
theorem partial_sum_eq_add_bound (x : ℕ → X) (n : ℕ) : partial_sum x n = large_parameter_bound_add x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partial_sum, large_parameter_bound_add, ih]
theorem partial_sum_eq_smul_inductive_mean (x : ℕ → X) (n : ℕ) : partial_sum x (n + 1) = ((n : ℝ≥0) + 1) • inductive_mean x n := by
  rw [inductive_mean_eq_scaled_sum, partial_sum_eq_add_bound, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem sum_form_le_partial_sum_form (x : ℕ → X) (n : ℕ) (ξ : X) : ∑ i ∈ Finset.range n, matrix_family_bilinear_form (x i) ξ ≤ matrix_family_bilinear_form (partial_sum x n) ξ := by
  simpa only [partial_sum_eq_add_bound, matrix_family_pairing_comm ξ] using sum_pairing_le_pairing_sum ξ x n
variable {x : ℕ → X}

private structure SphericalVarianceBound (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [Had_100 X] in
private theorem map_zero_of_nnreal_homogeneous {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) : f 0 = 0 := by
  simpa using hs 0 0

omit [Had_100 X] in
theorem sequence_condition.witt_matrix_residue_comparison (h : sequence_condition x) (i : ℕ) : isi_100 (x i) = isi_100 (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  rw [isi_100, isi_100, ← hf.dist_eq (x 0), hx, map_zero_of_nnreal_homogeneous hs, Equiv.swap_apply_left]

omit [MetricCone X] [Had_100 X] in
private theorem dist_eq_of_swap_fixed {f : X → X} (hf : Isometry f) {i j : ℕ} (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  rw [← hf.dist_eq y, hy, hx, Equiv.swap_apply_left]

private def disjoint_average_norm_dist_bounds (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; weighted_barycenter (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem sum_shifted_fin_add_cases (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_one_div_cancel (by positivity)]

private theorem sequence_condition.dist_average_eq_dist_first (h : sequence_condition x) {n i : ℕ} (hi : i ≤ n) :
    dist (disjoint_average_norm_dist_bounds x n) (x i) = dist (disjoint_average_norm_dist_bounds x n) (x 0) := by
  have : Nonempty X := ⟨0⟩
  obtain ⟨f, hf, -, hx⟩ := h i 0
  refine dist_eq_of_swap_fixed hf hx ?_
  have pos : ∀ k ∈ Finset.range (n + 1), 0 ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [disjoint_average_norm_dist_bounds, map_weighted_barycenter _ _ _ pos (sum_shifted_fin_add_cases n) hf]
  simp only [hx]
  refine weighted_barycenter_reindex _ _ _ pos (sum_shifted_fin_add_cases n) _ (Equiv.swap i 0) fun k => ?_
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp only [Finset.mem_range] <;> omega

private theorem sequence_condition.average_dist_sq_le_mean_dist_sq (h : sequence_condition x) (n : ℕ) (y : X) : dist y (disjoint_average_norm_dist_bounds x n) ^ 2 + dist (disjoint_average_norm_dist_bounds x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  have : Nonempty X := ⟨0⟩
  have var : dist y (disjoint_average_norm_dist_bounds x n) ^ 2 + ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (disjoint_average_norm_dist_bounds x n) (x i) ^ 2 ≤ _ :=
    barycenter_variance_le _ _ x (fun _ _ => by positivity) (sum_shifted_fin_add_cases n) y
  rw [Finset.sum_congr rfl fun i hi => by rw [h.dist_average_eq_dist_first (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
    ← Finset.sum_mul, sum_shifted_fin_add_cases, one_mul, ← Finset.mul_sum] at var
  exact var

private theorem sequence_condition.average_dist_sq_le_radius_sq (h : sequence_condition x) (n : ℕ) {y : X} {r : ℝ} (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (disjoint_average_norm_dist_bounds x n) ^ 2 + dist (disjoint_average_norm_dist_bounds x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have var := h.average_dist_sq_le_mean_dist_sq n y
  rwa [Finset.sum_congr rfl fun i hi => by rw [hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))], Finset.mul_sum,
    ← Finset.sum_mul, sum_shifted_fin_add_cases, one_mul] at var

private theorem sequence_condition.cauchy_sequence_of_averages (h : sequence_condition x) : CauchySeq (disjoint_average_norm_dist_bounds x) := by
  have step : ∀ {n m}, n ≤ m →
      dist (disjoint_average_norm_dist_bounds x m) (disjoint_average_norm_dist_bounds x n) ^ 2 + dist (disjoint_average_norm_dist_bounds x n) (x 0) ^ 2 ≤ dist (disjoint_average_norm_dist_bounds x m) (x 0) ^ 2 :=
    fun hnm => h.average_dist_sq_le_radius_sq _ fun i hi => h.dist_average_eq_dist_first (hi.trans hnm)
  have mono : Monotone fun n => dist (disjoint_average_norm_dist_bounds x n) (x 0) ^ 2 := fun n m hnm => by
    linarith [step hnm, sq_nonneg (dist (disjoint_average_norm_dist_bounds x m) (disjoint_average_norm_dist_bounds x n))]
  have bdd : BddAbove (Set.range fun n => dist (disjoint_average_norm_dist_bounds x n) (x 0) ^ 2) := by
    refine ⟨isi_100 (x 0) ^ 2, Set.forall_mem_range.2 fun n => ?_⟩
    have := h.average_dist_sq_le_radius_sq n (y := 0) fun i _ => (dist_comm _ _).trans (h.witt_matrix_residue_comparison i)
    linarith [sq_nonneg (dist 0 (disjoint_average_norm_dist_bounds x n))]
  have analytic_bound_half_ball := (tendsto_atTop_ciSup mono bdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at analytic_bound_half_ball ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := analytic_bound_half_ball (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  linarith [step hn, (abs_lt.1 (hN n hn)).2]

private theorem sequence_condition.exists_center_of_proper_1 (h : sequence_condition x) : ∃ p, SphericalVarianceBound x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.cauchy_sequence_of_averages
  refine ⟨p, fun i => ?_, fun y r hy => ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hp.dist tendsto_const_nhds) (hp.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop i] with n hn using h.dist_average_eq_dist_first hn
  · have exists_large_parameter_threshold : Tendsto (fun i => max (dist y (x i) ^ 2) (r ^ 2)) atTop (𝓝 (r ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with i hi using (max_eq_right (pow_le_pow_left₀ dist_nonneg hi 2)).symm
    refine le_of_tendsto_of_tendsto' (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
      (exists_large_parameter_threshold.cesaro.comp (tendsto_add_atTop_nat 1)) fun n => (h.average_dist_sq_le_mean_dist_sq n y).trans ?_
    rw [Function.comp_apply, Nat.cast_succ, one_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_max_left _ _) (by positivity)

omit [MetricCone X] [Had_100 X] in
private theorem SphericalVarianceBound.eq_center_of_eventual_dist_le {p y : X} (hp : SphericalVarianceBound x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

omit [MetricCone X] [Had_100 X] in
private theorem SphericalVarianceBound.nor_100 {p : X} (hp : SphericalVarianceBound x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p := by
  refine hp.eq_center_of_eventual_dist_le ?_
  filter_upwards [hx] with i hi
  rw [← hi, hf.dist_eq, hp.dist_eq]

private theorem eventually_swap_eq_self (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

omit [Had_100 X] in
private theorem SphericalVarianceBound.dist_sq_add_dist_sq_bound {p y : X} (hp : SphericalVarianceBound x p) (h : sequence_condition x) {i : ℕ}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ n, f (x n) = x (Equiv.swap j i n)) → f y = y) :
    dist y p ^ 2 + dist p (x i) ^ 2 ≤ dist y (x i) ^ 2 := by
  rw [hp.dist_eq i]
  refine hp.var y _ (hy.mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j i
  exact (dist_eq_of_swap_fixed hf hx (hj f hf hs hx)).le

private theorem SphericalVarianceBound.inductive_mean_dist_sq_le_1 {p : X} (hp : SphericalVarianceBound x p) (h : sequence_condition x) (n : ℕ) :
    dist (inductive_mean x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine inductive_mean_dist_sq_le n (fun i _ => ((dist_comm _ _).trans (hp.dist_eq i)).le) fun i _ => hp.dist_sq_add_dist_sq_bound h ?_
  filter_upwards [eventually_gt_atTop i] with j hj f hf _ hx
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  rw [isometry_inductive_mean hf]
  refine dist_inductive_mean_le i fun k hk => ?_
  rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), dist_self]

private theorem SphericalVarianceBound.tendsto_of_controlled_product {p : X} (hp : SphericalVarianceBound x p) (h : sequence_condition x) : Tendsto (inductive_mean x) atTop (𝓝 p) := by
  have comparison_value : Tendsto (fun n : ℕ => √(dist p (x 0) ^ 2 / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2)).sqrt
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le (hp.inductive_mean_dist_sq_le_1 h n)) comparison_value)

private theorem sequence_condition.measure_structure_of_condition (h : sequence_condition x) : SphericalVarianceBound x (transcendence_under_algebraic_extension x) := by
  obtain ⟨p, hp⟩ := h.exists_center_of_proper_1
  rwa [transcendence_under_algebraic_extension, (hp.tendsto_of_controlled_product h).limUnder_eq]

theorem sequence_condition.inductive_mean_dist_sq_le_1 (h : sequence_condition x) (n : ℕ) :
    dist (inductive_mean x n) (transcendence_under_algebraic_extension x) ^ 2 ≤ dist (x 0) (transcendence_under_algebraic_extension x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]
  exact h.measure_structure_of_condition.inductive_mean_dist_sq_le_1 h n
theorem sequence_condition.tendsto_of_controlled_product (h : sequence_condition x) : Tendsto (inductive_mean x) atTop (𝓝 (transcendence_under_algebraic_extension x)) := h.measure_structure_of_condition.tendsto_of_controlled_product h
theorem sequence_condition.fixed_of_eventually_fixed_isometry (h : sequence_condition x) {f : X → X} (hf : Isometry f) (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (transcendence_under_algebraic_extension x) = transcendence_under_algebraic_extension x := h.measure_structure_of_condition.nor_100 hf hx
theorem sequence_condition.algebraic_extension_element_fixed (h : sequence_condition x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (transcendence_under_algebraic_extension x) = transcendence_under_algebraic_extension x :=
  h.fixed_of_eventually_fixed_isometry hf ((eventually_swap_eq_self i j).mono fun n hn => by rw [hx, hn])
theorem sequence_condition.self_pairing_eq_square (h : sequence_condition x) (i : ℕ) : matrix_family_bilinear_form (x i) (transcendence_under_algebraic_extension x) = isi_100 (transcendence_under_algebraic_extension x) ^ 2 := by
  have difference_eq_sum_self_pairings : ∀ t : ℝ≥0, dist (t • transcendence_under_algebraic_extension x) (transcendence_under_algebraic_extension x) ^ 2 + dist (transcendence_under_algebraic_extension x) (x i) ^ 2 ≤ dist (t • transcendence_under_algebraic_extension x) (x i) ^ 2 := fun t =>
    h.measure_structure_of_condition.dist_sq_add_dist_sq_bound h (.of_forall fun j f hf hs hx => by rw [hs, h.algebraic_extension_element_fixed hf hx])
  have h₀ := difference_eq_sum_self_pairings 0
  have h₂ := difference_eq_sum_self_pairings 2
  simp only [dist_sq_eq_symm_integral, gauss_valuation_smul, bilinear_form_smul_left, pairing_self_eq_norm_sq, matrix_family_pairing_comm (transcendence_under_algebraic_extension x), NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  linarith
theorem sequence_condition.squared_norm_difference_identity (h : sequence_condition x) (i : ℕ) : dist (x i) (transcendence_under_algebraic_extension x) ^ 2 = isi_100 (x 0) ^ 2 - isi_100 (transcendence_under_algebraic_extension x) ^ 2 := by
  rw [dist_sq_eq_symm_integral, h.self_pairing_eq_square, h.witt_matrix_residue_comparison]; ring
theorem sequence_condition.sequence_limit_norm_le_initial (h : sequence_condition x) : isi_100 (transcendence_under_algebraic_extension x) ≤ isi_100 (x 0) :=
  le_of_sq_le_sq (by linarith [h.squared_norm_difference_identity 0, sq_nonneg (dist (x 0) (transcendence_under_algebraic_extension x))]) (matrix_norm_nonneg _)
theorem sequence_condition.limit_mem_closed_convex (h : sequence_condition x) {C : Set X} (hC : NonemptyClosedConvexSet C) (hx : ∀ᶠ i in atTop, x i ∈ C) : transcendence_under_algebraic_extension x ∈ C := by
  have : proj C (transcendence_under_algebraic_extension x) = transcendence_under_algebraic_extension x := by
    refine h.measure_structure_of_condition.eq_center_of_eventual_dist_le (hx.mono fun i hi => ?_)
    have := (lipschitz_with_proj hC).dist_le_mul (transcendence_under_algebraic_extension x) (x i)
    rwa [pro_108 hC hi, NNReal.coe_one, one_mul, h.measure_structure_of_condition.dist_eq] at this
  exact this ▸ proj_mem hC _
theorem bilinear_superlevel_nonempty_closed_convex {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ matrix_family_bilinear_form z ξ) : NonemptyClosedConvexSet {z | t ≤ matrix_family_bilinear_form z ξ} := by
  refine ⟨isClosed_le continuous_const (continuous_bilinear_form_1.comp (Continuous.prodMk_left ξ)), fun y hy z hz s hs => ?_, ne⟩
  have := pairing_measure_condition ξ y z s hs
  simp only [Set.mem_ofPred_eq, matrix_family_pairing_comm _ ξ] at hy hz ⊢
  nlinarith [hs.1, hs.2]
theorem sequence_condition.pairing_lower_bound (h : sequence_condition x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ matrix_family_bilinear_form (x i) ξ) : t ≤ matrix_family_bilinear_form (transcendence_under_algebraic_extension x) ξ :=
  h.limit_mem_closed_convex (bilinear_superlevel_nonempty_closed_convex (ht.exists.elim fun i hi => ⟨x i, hi⟩)) ht
theorem sequence_condition.invariant_under_reindexing (h : sequence_condition x) (ι : ℕ ↪ ℕ) : sequence_condition (x ∘ ι) ∧ transcendence_under_algebraic_extension (x ∘ ι) = transcendence_under_algebraic_extension x := by
  have h' : sequence_condition (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [Function.comp_apply, hx, ι.injective.swap_apply, Function.comp_apply]⟩
  have const : ∀ i, dist (transcendence_under_algebraic_extension (x ∘ ι)) (x i) = dist (transcendence_under_algebraic_extension (x ∘ ι)) (x (ι 0)) := fun i => by
    obtain ⟨f, hf, -, hx⟩ := h i (ι 0)
    refine dist_eq_of_swap_fixed hf hx (h'.fixed_of_eventually_fixed_isometry hf ?_)
    filter_upwards [ι.injective.nat_tendsto_atTop.eventually (eventually_swap_eq_self i (ι 0))] with n hn
    rw [Function.comp_apply, hx, hn]
  refine ⟨h', h.measure_structure_of_condition.eq_center_of_eventual_dist_le (.of_forall fun i => ?_)⟩
  have := h'.measure_structure_of_condition.var (transcendence_under_algebraic_extension x) _ (.of_forall fun k => (h.measure_structure_of_condition.dist_eq (ι k)).le)
  rw [const]
  exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
theorem sequence_condition.isometry_map_sequence_limit (h : sequence_condition x) {f : X → Y} (hf : Isometry f) : f (transcendence_under_algebraic_extension x) = transcendence_under_algebraic_extension (f ∘ x) := by
  have lim : Tendsto (inductive_mean (f ∘ x)) atTop (𝓝 (f (transcendence_under_algebraic_extension x))) :=
    ((hf.continuous.tendsto _).comp h.tendsto_of_controlled_product).congr fun n => isometry_inductive_mean hf x n
  exact lim.limUnder_eq.symm
theorem lower_bound_nonpos {ξ : X} {C t : ℝ} (h : ∀ n, isi_100 (partial_sum x n) ^ 2 ≤ C * n) (ht : ∀ i, t ≤ matrix_family_bilinear_form (x i) ξ) :
    t ≤ 0 := by
  refine le_of_not_gt fun pos => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C * isi_100 ξ ^ 2 / t ^ 2) 0)
  have n0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have exi_138 : C * isi_100 ξ ^ 2 < n * t ^ 2 := (div_lt_iff₀ (by positivity)).1 ((le_max_left _ _).trans_lt hn)
  have low : n * t ≤ isi_100 (partial_sum x n) * isi_100 ξ := by
    have := Finset.card_nsmul_le_sum (Finset.range n) _ t fun i _ => ht i
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this.trans ((sum_form_le_partial_sum_form x n ξ).trans ((le_abs_self _).trans (abs_bilinear_form_le_1 _ _)))
  have sq := pow_le_pow_left₀ (by positivity) low 2
  have := mul_le_mul_of_nonneg_right (h n) (sq_nonneg (isi_100 ξ))
  nlinarith [mul_lt_mul_of_pos_left exi_138 n0]

private theorem sequence_condition.center_add_smul_identity (h : sequence_condition x) (r : ℝ≥0) :
    sequence_condition (fun i => r • transcendence_under_algebraic_extension x ⊞₂ x i) ∧ transcendence_under_algebraic_extension (fun i => r • transcendence_under_algebraic_extension x ⊞₂ x i) = (r + 1) • transcendence_under_algebraic_extension x := by
  have h' : sequence_condition fun i => r • transcendence_under_algebraic_extension x ⊞₂ x i := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [map_cone_add_of_dist_eq hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.algebraic_extension_element_fixed hf hx, hx]⟩
  refine ⟨h', ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = transcendence_under_algebraic_extension fun i => r • transcendence_under_algebraic_extension x ⊞₂ x i := ⟨_, rfl⟩
  have split : ∀ y : X, (r + 1) • y = r • y ⊞₂ y := fun y => by rw [← smul_add_smul_same, one_smul]
  have mab_100 : ∀ i, dist q (r • transcendence_under_algebraic_extension x ⊞₂ x i) ≤ dist (transcendence_under_algebraic_extension x) (x 0) := fun i => by
    have := h'.measure_structure_of_condition.var ((r + 1) • transcendence_under_algebraic_extension x) (dist (transcendence_under_algebraic_extension x) (x 0)) (.of_forall fun k => by
      simpa only [split, dist_self, zero_add, h.measure_structure_of_condition.dist_eq k] using dist_translate_scaled_sum (r • transcendence_under_algebraic_extension x) (transcendence_under_algebraic_extension x) (r • transcendence_under_algebraic_extension x) (x k))
    rw [← h'.measure_structure_of_condition.dist_eq i, ← hq] at this
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
  have ne : r + 1 ≠ 0 := by positivity
  have back : (r + 1)⁻¹ • q = transcendence_under_algebraic_extension x := by
    refine h.measure_structure_of_condition.eq_center_of_eventual_dist_le (.of_forall fun i => ?_)
    refine le_of_mul_le_mul_left (a := ((r + 1 : ℝ≥0) : ℝ)) ?_ (by positivity)
    have h₁ := dist_translate_scaled_sum (r • transcendence_under_algebraic_extension x) (x i) (r • x i) (x i)
    rw [dist_self, MetricCone.dist_smul_smul, h.measure_structure_of_condition.dist_eq i, ← split] at h₁
    have h₂ := dist_triangle q (r • transcendence_under_algebraic_extension x ⊞₂ x i) ((r + 1) • x i)
    rw [← MetricCone.dist_smul_smul, smul_inv_smul₀ ne]
    push_cast
    linarith [mab_100 i]
  rw [← hq, ← back, smul_inv_smul₀ ne]

private theorem pairing_smul_add (b y : X) (r : ℝ≥0) : matrix_family_bilinear_form b (r • b ⊞₂ y) = r * isi_100 b ^ 2 + matrix_family_bilinear_form b y := by
  obtain rfl | ne := eq_or_ne r 0
  · simp
  have e : matrix_family_bilinear_form (r • b) (r • b ⊞₂ y) = isi_100 (r • b) ^ 2 + matrix_family_bilinear_form (r • b) y := by
    rw [matrix_family_bilinear_form, norm_add_sq_1, dist_add_right_1]; ring
  rw [bilinear_form_smul_left, bilinear_form_smul_left, gauss_valuation_smul] at e
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.2 ne) (by linarith)

private theorem sequence_condition.squared_distance_pairing_bound (h : sequence_condition x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    isi_100 (x n) ^ 2 + isi_100 y ^ 2 - 2 * matrix_family_bilinear_form y (transcendence_under_algebraic_extension x) ≤ dist (r • transcendence_under_algebraic_extension x ⊞₂ x n) (r • transcendence_under_algebraic_extension x ⊞₂ y) ^ 2 := by
  obtain ⟨h', e⟩ := h.center_add_smul_identity r
  have le : matrix_family_bilinear_form (r • transcendence_under_algebraic_extension x ⊞₂ x n) (r • transcendence_under_algebraic_extension x ⊞₂ y) ≤ matrix_family_bilinear_form ((r + 1) • transcendence_under_algebraic_extension x) (r • transcendence_under_algebraic_extension x ⊞₂ y) := by
    refine e ▸ h'.pairing_lower_bound (hy.mono fun j hj => ?_)
    obtain ⟨f, hf, hs, hx⟩ := h j n
    have box : ∀ z, f (r • transcendence_under_algebraic_extension x ⊞₂ z) = r • transcendence_under_algebraic_extension x ⊞₂ f z := fun z => by
      rw [map_cone_add_of_dist_eq hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.algebraic_extension_element_fixed hf hx]
    rw [← pairing_preserved hf (map_zero_of_nnreal_homogeneous hs) (r • transcendence_under_algebraic_extension x ⊞₂ x j), box, box, hj f hf hs hx, hx, Equiv.swap_apply_left]
  rw [bilinear_form_smul_left, pairing_smul_add] at le
  rw [dist_sq_eq_symm_integral, norm_add_sq_1, norm_add_sq_1, bilinear_form_smul_left, bilinear_form_smul_left, gauss_valuation_smul, matrix_family_pairing_comm _ (x n), h.self_pairing_eq_square, matrix_family_pairing_comm y]
  push_cast at le
  linarith

omit [MetricCone X] [MetricCone Y] in
private theorem midpoint_contraction_error {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have mat_110 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := hc.dist_le_mul (mid u v) u
  have h₂ := hc.dist_le_mul (mid u v) v
  rw [NNReal.coe_one, one_mul, dist_comm (mid u v), mid, dist_interpolate_1 u v mat_110] at h₁
  rw [NNReal.coe_one, one_mul, mid, dist_segment_right_1 u v mat_110] at h₂
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
  have := dist_midpoint_sq_le (c u) (c v) (c (exists_iterate_stable_prime_subset u v (1 / 2)))
  rw [mid] at ⊢
  linarith

section HomogeneousEliminationData
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : HomogeneousEliminationData n n' y) (hz : HomogeneousEliminationData n n' z)
include o hy
private theorem elimination_data_add_smul (a : ℝ≥0) : HomogeneousEliminationData n n' (y ⊞₂ a • n) := hy.box o ((elimination_data_of_sum_eq_zero o).smul a)
private theorem cancel_opposite_rays (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  have o' : n' ⊞₂ n = 0 := (binary_sum_comm _ _).trans o
  rw [← (HomogeneousEliminationData.opposite_translations_cancel o' (elimination_data_add_smul o hy a).symm a t).1, HomogeneousEliminationData.presentation_support_restriction (compatible_pair_smul_1 o a) (hy.bilinear_rat_smul_left a)]
include hz
private theorem add_smul_add_smul_1 (a t : ℝ≥0) : (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 o t) ((elimination_data_add_smul o hy a).bilinear_rat_smul_left t) (hz.bilinear_rat_smul_left t), binary_sum_comm _ z,
    ← HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 o a) (hz.bilinear_rat_smul_left a) (hy.bilinear_rat_smul_left a), binary_sum_comm z, (HomogeneousEliminationData.opposite_translations_cancel o (hy.box o hz) a t).1]
end HomogeneousEliminationData

private structure HomogeneousOppositeMap (c : X → Y) (b : X) (b' : Y) : Prop where
  exists_eval_growth_lipschitz : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  witt_matrix_residue_comparison : ∀ y, isi_100 (c y) = isi_100 y
  adj_100 : c b ⊞₂ b' = 0
  par : ∀ y, HomogeneousEliminationData (c b) b' (c y)
  independent_sum_matrix_estimate : ∀ y, matrix_family_bilinear_form (c y) (c b) = matrix_family_bilinear_form y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop (𝓝 (dist (c y) (c z)))

namespace HomogeneousOppositeMap
variable {c : X → Y} {b : X} {b' : Y}
private theorem compatible_pair_of_eval_ne_zero (hc : HomogeneousOppositeMap c b b') : b' ⊞₂ c b = 0 := (binary_sum_comm _ _).trans hc.adj_100
private theorem opposite_map_preserves_scaled_sum (hc : HomogeneousOppositeMap c b b') (y : X) (r : ℝ≥0) : c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [map_cone_add_of_dist_eq hc.exists_eval_growth_lipschitz hc.smul, hc.smul]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, hc.witt_matrix_residue_comparison, hc.witt_matrix_residue_comparison, hc.smul, matrix_family_bilinear_form_smul_right,
    matrix_family_bilinear_form_smul_right, hc.independent_sum_matrix_estimate]
private theorem tendsto_cone_add (hc : HomogeneousOppositeMap c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim : Tendsto (fun r : ℝ≥0 => √(dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2)) atTop (𝓝 0) := by
    have := (((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)).sqrt
    rwa [_root_.sub_self, Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => Real.le_sqrt_of_sq_le ?_) lim
  have := midpoint_contraction_error hc.exists_eval_growth_lipschitz (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.opposite_map_preserves_scaled_sum, hc.opposite_map_preserves_scaled_sum, HomogeneousEliminationData.dist_translate_scaled_sum (compatible_pair_smul_1 hc.adj_100 r) ((hc.par y).bilinear_rat_smul_left r) ((hc.par z).bilinear_rat_smul_left r)]
    at this
  rw [← add_smul_add_smul_1 hc.adj_100 (hc.par y) (hc.par z), binary_sum_comm _ y, binary_sum_comm _ z]
  change dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, MetricCone.dist_smul_smul, mul_pow, NNReal.coe_ofNat]
  linarith
private theorem closure_ray_comparison (hc : HomogeneousOppositeMap c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (wed_100 : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← closure_closure]
  refine map_mem_closure₂ (f := MetricCone.box) continuous_pair_add hu wed_100 ?_
  rintro _ ⟨y, hy, s, rfl⟩ _ ⟨z, hz, t, rfl⟩
  have lim : Tendsto (fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (s + t)) • b') atTop
      (𝓝 ((c y ⊞₂ s • b') ⊞₂ (c z ⊞₂ t • b'))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) (hc.tendsto_cone_add y z))
    rw [add_smul_add_smul_1 hc.compatible_pair_of_eval_ne_zero (hc.par y).symm (hc.par z).symm,
      ← cancel_opposite_rays hc.adj_100 ((hc.par y).box hc.adj_100 (hc.par z)) (r + r)]
    exact (dist_translate_scaled_sum _ _ _ _).trans_eq (by rw [dist_self, add_zero])
  exact mem_closure_of_tendsto lim
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
end HomogeneousOppositeMap

private theorem sequence_condition.partial_sum_pairing_nonpos (h : sequence_condition x) {c : X → Y} {b' : Y} (hc : HomogeneousOppositeMap c (transcendence_under_algebraic_extension x) b') (n : ℕ) :
    matrix_family_bilinear_form (partial_sum (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  let 𝒦 : Set X := {y | ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) → f (transcendence_under_algebraic_extension x) = transcendence_under_algebraic_extension x →
    (∀ i < n, f (x i) = x i) → f y = y}
  have difference_eq_sum_self_pairings : ∀ r : ℝ≥0, r • transcendence_under_algebraic_extension x ∈ 𝒦 := fun r f _ hs hb _ => by rw [hs, hb]
  have box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz f hf hs hb hx => by
    rw [map_cone_add_of_dist_eq hf.lipschitzWith hs (hf.dist_eq _ _), hy f hf hs hb hx, hz f hf hs hb hx]
  have mem : ∀ m ≤ n, partial_sum (fun i => c (x i) ⊞₂ b') m ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
    intro m hm
    induction m with
    | zero => exact subset_closure ⟨_, difference_eq_sum_self_pairings 0, 0, by rw [hc.smul]; simp [partial_sum]⟩
    | succ m ih =>
      exact hc.closure_ray_comparison difference_eq_sum_self_pairings box (ih (by omega))
        (subset_closure ⟨x m, fun f _ _ _ hx => hx m hm, 1, by rw [one_smul]⟩)
  refine closure_minimal (t := {w | matrix_family_bilinear_form w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (continuous_bilinear_form_1.comp (Continuous.prodMk_left _)) continuous_const) (mem n le_rfl)
  rintro _ ⟨y, hy, t, rfl⟩
  have var : isi_100 (x n) ^ 2 + isi_100 y ^ 2 - 2 * matrix_family_bilinear_form y (transcendence_under_algebraic_extension x) ≤ dist (c (x n)) (c y) ^ 2 := by
    refine ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.squared_distance_pairing_bound ?_)
    filter_upwards [eventually_ge_atTop n] with j hj f hf hs hx
    refine hy f hf hs (h.algebraic_extension_element_fixed hf hx) fun i hi => ?_
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have next : HomogeneousEliminationData b' (c (transcendence_under_algebraic_extension x)) (c (x n) ⊞₂ b') := (hc.par _).symm.box hc.compatible_pair_of_eval_ne_zero (elimination_data_of_sum_eq_zero hc.compatible_pair_of_eval_ne_zero)
  have level : matrix_family_bilinear_form (c (x n) ⊞₂ b') b' = 0 := by
    have h₁ := hc.par (x n)
    rw [HomogeneousEliminationData, hc.independent_sum_matrix_estimate, h.self_pairing_eq_square] at h₁
    rw [matrix_family_pairing_comm, HomogeneousEliminationData.pairing_add_of_complementary hc.compatible_pair_of_eval_ne_zero (hc.par _).symm (elimination_data_of_sum_eq_zero hc.compatible_pair_of_eval_ne_zero), pairing_self_eq_norm_sq, (norm_pairing_dist_of_sum_eq_zero hc.adj_100).1, hc.witt_matrix_residue_comparison,
      matrix_family_pairing_comm]
    linarith
  have h₂ := hc.par y
  rw [HomogeneousEliminationData, hc.independent_sum_matrix_estimate] at h₂
  rw [dist_sq_eq_symm_integral, hc.witt_matrix_residue_comparison, hc.witt_matrix_residue_comparison, matrix_family_pairing_comm (c _)] at var
  rw [Set.mem_ofPred_eq, matrix_family_pairing_comm, HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 hc.compatible_pair_of_eval_ne_zero t) ((hc.par y).symm.bilinear_rat_smul_left t) (next.bilinear_rat_smul_left t),
    matrix_family_bilinear_form_smul_right, level, matrix_family_pairing_comm, HomogeneousEliminationData.pairing_box_add_of_opposite hc.compatible_pair_of_eval_ne_zero (hc.par _).symm (hc.par y).symm]
  linarith

private theorem sequence_condition.partial_sum_norm_sq_le (h : sequence_condition x) {c : X → Y} {b' : Y} (hc : HomogeneousOppositeMap c (transcendence_under_algebraic_extension x) b') (n : ℕ) :
    isi_100 (partial_sum (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (transcendence_under_algebraic_extension x) ^ 2 := by
  induction n with
  | zero => simp [partial_sum]
  | succ n ih =>
    have one : isi_100 (c (x n) ⊞₂ b') ^ 2 = dist (x 0) (transcendence_under_algebraic_extension x) ^ 2 := by
      have h₁ := hc.par (x n)
      rw [HomogeneousEliminationData, hc.independent_sum_matrix_estimate, h.self_pairing_eq_square] at h₁
      rw [norm_add_sq_1, (norm_pairing_dist_of_sum_eq_zero hc.adj_100).1, hc.witt_matrix_residue_comparison, hc.witt_matrix_residue_comparison, h.witt_matrix_residue_comparison, h.squared_norm_difference_identity]
      linarith
    rw [partial_sum, norm_add_sq_1, one]
    push_cast
    linarith [h.partial_sum_pairing_nonpos hc n]
end Cone
variable {K : Type} [Field K] {M N : Fin_101.{0} K}
theorem exists_common_compatible_element {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') : NonemptyClosedConvexSet {z | Mri_100.weighted_witt_matrix_condition n n' z} := by
  simpa only [h.filtration_split_iff, HomogeneousEliminationData] using nonempty_closed_convex_elimination_locus h
theorem nonempty_closed_convex_halfspace (u : M.F) : NonemptyClosedConvexSet {z | 0 ≤ matrix_family_bilinear_form z u} := bilinear_superlevel_nonempty_closed_convex ⟨0, (bilinear_form_zero_left u).ge⟩
theorem sequence_condition.sum_sq_dist_le_card_mul_sq {H : ℕ → M.F} (h : sequence_condition H) {c : Fin_101.MeasurePreservingSubmoduleMap M N} {b' : N.F} (hc : Fin_101.CompatibleMeasureSubspaces c (transcendence_under_algebraic_extension H) b')
    (n : ℕ) : isi_100 (partial_sum (fun i => c.adjoint_sub_eq_smul_imaginary_unit (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (transcendence_under_algebraic_extension H) ^ 2 :=
  h.partial_sum_norm_sq_le ⟨adjoint_nonexpansive c, adjoint_map_nnreal_smul c, norm_map_1 c, hc.adj_100, fun y => (hc.adj_100.filtration_split_iff _).1 (hc.the_104 y),
    hc.independent_sum_matrix_estimate, hc.dist_eq⟩ n

end Ari_102.PrimeLocalAnalysis
