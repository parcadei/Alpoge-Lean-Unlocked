import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsDifferentiableSubsequenceLimit_M03537
import P.RadicalBoundPosOfUnit_M66511
import P.RadicalBoundPosOfUnit_M43691
import P.AnalyticApproximationOnBalls_M51099

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1

private lemma fiber_integral_shear_invariant (hG : PrimeFamilyEstimates) {N : ℕ} {y : Space_1 N} (hy : y ≠ 0) (V : Space_1 N) {c : ℂ}
    (hc : c ≠ 0) (a : ℂ) : measurable_fiber_integral_sum (c • y) (c • V + a • y) = measurable_fiber_integral_sum y V :=
  (((hG N 0).2 y hy).2 V).2.2.2 c a hc

private lemma norm_coord_sq_le_energy {N : ℕ} (v : Space_1 N) (i : Fin N) : ‖v i‖ ^ 2 ≤ exists_bounded_radical_certificate v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private lemma norm_le_sqrt_of_quadratic_bound {N : ℕ} {v : Space_1 N} {b : ℝ} (h : exists_bounded_radical_certificate v ≤ b) : ‖v‖ ≤ Real.sqrt b :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt ((norm_coord_sq_le_energy v i).trans h))

private lemma quadratic_value_smul_eq_sq_mul {N : ℕ} (c : ℂ) (v : Space_1 N) : exists_bounded_radical_certificate (c • v) = ‖c‖ ^ 2 * exists_bounded_radical_certificate v := by
  simp [exists_bounded_radical_certificate, Finset.mul_sum, mul_pow]

private lemma continuous_complex_coordinate_function {N : ℕ} : Continuous (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  unfold exists_bounded_radical_certificate; fun_prop

private lemma radical_zero_1 {N : ℕ} : exists_bounded_radical_certificate (0 : Space_1 N) = 0 := by simp [exists_bounded_radical_certificate]

private lemma radical_bound_pos_of_unit {N : ℕ} {v : Space_1 N} (wed_100 : v ≠ 0) : 0 < exists_bounded_radical_certificate v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact wed_100 (funext h)
  exact (by positivity : 0 < ‖v i‖ ^ 2).trans_le (norm_coord_sq_le_energy v i)

private lemma tendsto_fiber_integral_sum {N : ℕ} {y V : Space_1 N} (hy : y ≠ 0) {distinguished_filtration sub_mem_iff_valuation_lt : ℕ → Space_1 N}
    (h1 : Tendsto distinguished_filtration atTop (𝓝 y)) (h2 : Tendsto sub_mem_iff_valuation_lt atTop (𝓝 V)) :
    Tendsto (fun k => measurable_fiber_integral_sum (distinguished_filtration k) (sub_mem_iff_valuation_lt k)) atTop (𝓝 (measurable_fiber_integral_sum y V)) := by
  have eva_108 : exists_bounded_radical_certificate y ^ 2 ≠ 0 := (pow_pos (radical_bound_pos_of_unit hy) 2).ne'
  have hn : Continuous (exists_bounded_radical_certificate : Space_1 N → ℝ) := continuous_complex_coordinate_function
  have h_loc_7661 : Continuous (fun p : Space_1 N × Space_1 N => star p.1 ⬝ᵥ p.2) :=
    (continuous_fst.star).dotProduct continuous_snd
  have hnum : Continuous (fun p : Space_1 N × Space_1 N => exists_bounded_radical_certificate p.1 * exists_bounded_radical_certificate p.2 - ‖star p.1 ⬝ᵥ p.2‖ ^ 2) :=
    ((hn.comp continuous_fst).mul (hn.comp continuous_snd)).sub ((continuous_norm.comp h_loc_7661).pow 2)
  have hden : Continuous (fun p : Space_1 N × Space_1 N => exists_bounded_radical_certificate p.1 ^ 2) := (hn.comp continuous_fst).pow 2
  have hd : ContinuousAt (fun p : Space_1 N × Space_1 N => measurable_fiber_integral_sum p.1 p.2) (y, V) :=
    hnum.continuousAt.div hden.continuousAt eva_108
  have h3 : Tendsto (fun k => (distinguished_filtration k, sub_mem_iff_valuation_lt k)) atTop (𝓝 (y, V)) := Filter.Tendsto.prodMk_nhds h1 h2
  have h4 := Filter.Tendsto.comp (ContinuousAt.tendsto hd) h3
  exact h4

private lemma fiber_integral_sum_eq_zero_of_collinear {N : ℕ} (hG : PrimeFamilyEstimates) {y V : Space_1 N} (hy : y ≠ 0)
    (h : ∀ i j, V i * y j = V j * y i) : measurable_fiber_integral_sum y V = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h'; push Not at h'; exact hy (funext h')
  have hV : V = (V i / y i) • y := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h j i
  have h1 := fiber_integral_shear_invariant hG hy 0 one_ne_zero (V i / y i)
  simp only [one_smul, smul_zero, zero_add] at h1
  rw [hV, h1]
  simp [measurable_fiber_integral_sum, dotProduct, exists_bounded_radical_certificate]

private lemma index_eq_of_mem_both_balls : ∃ exists_common_valuation_denominator : ℕ → ℂ, ∀ m m' : ℕ, ∀ z,
    z ∈ ball (exists_common_valuation_denominator m) ((m : ℝ) + 1) → z ∈ ball (exists_common_valuation_denominator m') ((m' : ℝ) + 1) → m = m' := by
  refine ⟨fun m => ((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ), ?_⟩
  have key : ∀ m m' : ℕ, m < m' → ∀ z, z ∈ ball (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m : ℝ) + 1) →
      z ∉ ball (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m' : ℝ) + 1) := by
    intro m m' hmm z h1 h2
    rw [mem_ball] at h1 h2
    have h3 := dist_triangle_left (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) z
    rw [dist_eq_norm (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h3
    have hm : ((m : ℝ) + 1) ≤ (m' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_of_nonpos (by nlinarith)] at h3
    nlinarith
  intro m m' z h1 h2
  rcases lt_trichotomy m m' with h | h | h
  · exact absurd h2 (key m m' h z h1)
  · exact h
  · exact absurd h1 (key m' m h z h2)

theorem continuous_differential_estimate : uniformity_hypothesis_1 := by
  intro hL hH hG h_loc_3728 N S hS h_loc_4955
  obtain ⟨hS0, hSc, h_mem_1862⟩ := hS
  by_contra hcon
  push Not at hcon
  have h_exists_147 : ∀ k : ℕ, ∃ g : ℂ → Space_1 N, DifferentiableOn ℂ g (ball 0 ((k : ℝ) + 1)) ∧
      (∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), g z ∈ S) ∧ measurable_fiber_integral_sum (g 0) (deriv g 0) = 1 ∧
      ∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), measurable_fiber_integral_sum (g z) (deriv g z) ≤ 16 := by
    intro k
    obtain ⟨X, hX, h_loc_9068, h_le_6741⟩ := hcon (64 * ((k : ℝ) + 1) ^ 2)
    exact ContinuousDifferential_3.exists_disk_of_large_derivative hS0 hX h_loc_9068 (by positivity) h_le_6741.le
  choose g hgd h_le_396 hg0 h_arg_10799 using h_exists_147
  have hN : (1 : ℝ) ≤ N := by
    have h0 : g 0 0 ≠ 0 := fun h => hS0 (h ▸ h_le_396 0 0 (mem_ball_self (by positivity)))
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact absurd (Subsingleton.elim _ _) h0
    · exact_mod_cast hN
  have hlift : ∀ m k : ℕ, m < k → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 ((m : ℝ) + 1)) ∧
      (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
        Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ exists_bounded_radical_certificate (exp (h z) • g k z) ∧
        exists_bounded_radical_certificate (exp (h z) • g k z) ≤ N := by
    intro m k uniform_intermediate_valuation_condition_1
    have : (m : ℝ) + 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ uniform_intermediate_valuation_condition_1
    exact AnalyticDirectionalDerivative.analytic_ball_estimate hL hG h_loc_3728 hS0 (by positivity) this (by norm_num)
      (hgd k) (h_le_396 k) (h_arg_10799 k)
  choose! h h_le_545 log_height_linear_family h_loc_13043 using hlift
  set G : ℕ → ℕ → ℂ → Space_1 N := fun m k z => exp (h m k z) • g k z with h_loc_7129
  set ψ : ℕ → ℕ → ℂ → ℂ := fun m k z => h (m + 1) k z - h m k z with h_loc_18013
  have h_loc_6948 : ∀ m k z, G (m + 1) k z = exp (ψ m k z) • G m k z := by
    intro m k z
    simp only [h_loc_7129, h_loc_18013, smul_smul, ← Complex.exp_add, sub_add_cancel]
  have h_loc_19712 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (G m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k uniform_intermediate_valuation_condition_1
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ uniform_intermediate_valuation_condition_1.le))
    exact (h_le_545 m k uniform_intermediate_valuation_condition_1).cexp.smul ((hgd k).mono hsub)
  have h_le_6322 : ∀ m k : ℕ, m < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), G m k z ∈ S := by
    intro m k uniform_intermediate_valuation_condition_1 z hz
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ uniform_intermediate_valuation_condition_1.le))
    exact h_mem_1862 _ (h_le_396 k z (hsub hz)) _ (Complex.exp_ne_zero _)
  have h_diff_43 : ∀ m k : ℕ, m + 1 < k → DifferentiableOn ℂ (ψ m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k uniform_intermediate_valuation_condition_1
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 (((m + 1 : ℕ) : ℝ) + 1) :=
      ball_subset_ball (by push_cast; linarith)
    exact ((h_le_545 (m + 1) k uniform_intermediate_valuation_condition_1).mono hsub).sub (h_le_545 m k (by omega))
  set A : ℕ → ℝ := fun m => Real.log N + 17 * ((m : ℝ) + 2) ^ 2 + 1 with h_arg_14139
  have h_le_5243 : 0 ≤ Real.log N := Real.log_nonneg hN
  have h_ne_zero_1198 : ∀ m, 0 < A m := fun m => by simp only [h_arg_14139]; positivity
  have h_loc_8895 : ∀ m k : ℕ, m + 1 < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), |(ψ m k z).re| ≤ A m := by
    intro m k uniform_intermediate_valuation_condition_1 z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    obtain ⟨l1, u1⟩ := h_loc_13043 m k (by omega) z hz
    obtain ⟨exists_square_decomposition_of_quartic, mem_subfield_of_algebraic_sequence⟩ := h_loc_13043 (m + 1) k uniform_intermediate_valuation_condition_1 z hz'
    change _ ≤ exists_bounded_radical_certificate (G m k z) at l1
    change exists_bounded_radical_certificate (G m k z) ≤ _ at u1
    change _ ≤ exists_bounded_radical_certificate (G (m + 1) k z) at exists_square_decomposition_of_quartic
    change exists_bounded_radical_certificate (G (m + 1) k z) ≤ _ at mem_subfield_of_algebraic_sequence
    set x := (ψ m k z).re
    have hrel : exists_bounded_radical_certificate (G (m + 1) k z) = Real.exp (2 * x) * exists_bounded_radical_certificate (G m k z) := by
      rw [h_loc_6948, quadratic_value_smul_eq_sq_mul, Complex.norm_exp, sq, ← Real.exp_add, two_mul]
    set a := exists_bounded_radical_certificate (G m k z)
    have h_le_1119 : (0 : ℝ) < N := by linarith
    have hN' : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log h_le_1119).symm
    push_cast at exists_square_decomposition_of_quartic
    have up : Real.exp (2 * x + (-(16 + 1) * ((m : ℝ) + 1) ^ 2)) ≤ Real.exp (Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (2 * x) * Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ Real.exp (2 * x) * a :=
            mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le
        _ ≤ N := hrel ▸ mem_subfield_of_algebraic_sequence
    have lo : Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x + Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x) * a := hrel ▸ exists_square_decomposition_of_quartic
        _ ≤ Real.exp (2 * x) * N := mul_le_mul_of_nonneg_left u1 (Real.exp_pos _).le
    rw [Real.exp_le_exp] at up lo
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_le]; simp only [h_arg_14139]; constructor <;> nlinarith
  obtain ⟨exists_common_valuation_denominator, hdisj⟩ := index_eq_of_mem_both_balls
  obtain ⟨idx, hidx⟩ : ∃ idx : ℂ → ℕ, ∀ m : ℕ, ∀ z ∈ ball (exists_common_valuation_denominator m) ((m : ℝ) + 1), idx z = m := by
    classical
    refine ⟨fun z => if hz : ∃ m : ℕ, z ∈ ball (exists_common_valuation_denominator m) ((m : ℝ) + 1) then hz.choose else 0, ?_⟩
    intro m z hz
    have hex : ∃ m : ℕ, z ∈ ball (exists_common_valuation_denominator m) ((m : ℝ) + 1) := ⟨m, hz⟩
    simp only [hex, dite_true]
    exact hdisj _ _ _ hex.choose_spec hz
  set Ω : Set ℂ := ⋃ m : ℕ, ball (exists_common_valuation_denominator m) ((m : ℝ) + 1) with h_arg_14319
  have h_mem_2487 : IsOpen Ω := isOpen_iUnion fun _ => isOpen_ball
  have h_loc_11838 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), z + exists_common_valuation_denominator m ∈ ball (exists_common_valuation_denominator m) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; rwa [mem_ball_zero_iff] at hz
  have hshift : ∀ m : ℕ, ∀ z ∈ ball (exists_common_valuation_denominator m) ((m : ℝ) + 1), z - exists_common_valuation_denominator m ∈ ball (0 : ℂ) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz
  set H : ℕ → ℂ → Space_1 N := fun k z => G (idx z) k (z - exists_common_valuation_denominator (idx z)) with h_arg_11003
  have h_mem_2347 : ∀ m k, ∀ z ∈ ball (exists_common_valuation_denominator m) ((m : ℝ) + 1), H k z = G m k (z - exists_common_valuation_denominator m) := by
    intro m k z hz; simp only [h_arg_11003, hidx m z hz]
  have h_exists_11 : ∀ y ∈ Ω, ∃ m : ℕ, ∃ s > 0, ∃ r < (m : ℝ) + 1, ball y s ⊆ ball (exists_common_valuation_denominator m) ((m : ℝ) + 1) ∧
      ∀ z ∈ ball y s, ‖z - exists_common_valuation_denominator m‖ ≤ r := by
    intro y hy
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    have hd := mem_ball.1 hm
    refine ⟨m, ((m : ℝ) + 1 - dist y (exists_common_valuation_denominator m)) / 2, by linarith, dist y (exists_common_valuation_denominator m) + ((m : ℝ) + 1 - dist y (exists_common_valuation_denominator m)) / 2,
      by linarith, ball_subset_ball' (by linarith), fun z hz => ?_⟩
    rw [← dist_eq_norm]
    linarith [dist_triangle z y (exists_common_valuation_denominator m), mem_ball.1 hz]
  have h_loc_20960 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (H k) (ball (exists_common_valuation_denominator m) ((m : ℝ) + 1)) := by
    intro m k uniform_intermediate_valuation_condition_1
    refine DifferentiableOn.congr ?_ (fun z hz => h_mem_2347 m k z hz)
    exact (h_loc_19712 m k uniform_intermediate_valuation_condition_1).comp (differentiableOn_id.sub_const _) (fun z hz => hshift m z hz)
  obtain ⟨rectangular_matrix_condition, σ1, hσ1, h_arg_2707, h_le_1965⟩ := exists_subseq_tendsto_differentiable_germ.exists_locally_uniform_subsequence hH h_mem_2487 H (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, -⟩ := h_exists_11 y hy
    refine ⟨s, hs, Real.sqrt N, ?_⟩
    filter_upwards [eventually_gt_atTop m] with k hk
    refine ⟨(h_loc_20960 m k hk).mono hsub, fun z hz => ?_⟩
    rw [h_mem_2347 m k z (hsub hz)]
    exact norm_le_sqrt_of_quadratic_bound (h_loc_13043 m k hk _ (hshift m z (hsub hz))).2)
  set Ψ : ℕ → ℂ → ℂ := fun k z => ψ (idx z) (σ1 k) (z - exists_common_valuation_denominator (idx z)) with h_arg_14209
  have h_loc_3876 : ∀ m k, ∀ z ∈ ball (exists_common_valuation_denominator m) ((m : ℝ) + 1), Ψ k z = ψ m (σ1 k) (z - exists_common_valuation_denominator m) := by
    intro m k z hz; simp only [h_arg_14209, hidx m z hz]
  obtain ⟨h_arg_478, σ2, hσ2, h_arg_10548, h_arg_1759⟩ := exists_subseq_tendsto_differentiable_germ.exists_differentiable_subsequence_limit hH h_mem_2487 Ψ (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, hnorm⟩ := h_exists_11 y hy
    have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hrR : 0 < (m : ℝ) + 1 - r := by linarith
    refine ⟨s, hs, 2 * A m * ((m : ℝ) + 1) / ((m : ℝ) + 1 - r) + A m * (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1 - r),
      ?_⟩
    filter_upwards [(hσ1.tendsto_atTop).eventually (eventually_gt_atTop (m + 1))] with k hk
    have hdm : DifferentiableOn ℂ (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) := h_diff_43 m (σ1 k) hk
    refine ⟨DifferentiableOn.congr (hdm.comp (differentiableOn_id.sub_const _)
      (fun z hz => hshift m z (hsub hz))) (fun z hz => h_loc_3876 m k z (hsub hz)), fun z hz => ?_⟩
    rw [h_loc_3876 m k z (hsub hz)]
    set w := z - exists_common_valuation_denominator m
    have hw : w ∈ ball (0 : ℂ) ((m : ℝ) + 1) := hshift m z (hsub hz)
    have hwr : ‖w‖ ≤ r := hnorm z hz
    have hmaps : MapsTo (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) {z | z.re ≤ A m} :=
      fun x hx => (abs_le.1 (h_loc_8895 m (σ1 k) hk x hx)).2
    have hBC := Complex.borelCaratheodory (h_ne_zero_1198 m) hdm hmaps hR hw
    have h_loc_19828 : ‖ψ m (σ1 k) 0‖ ≤ A m := by
      have has_fderiv_at_im_of_has_deriv_at : (ψ m (σ1 k) 0).im = 0 := by
        simp only [h_loc_18013, Complex.sub_im, log_height_linear_family (m + 1) (σ1 k) hk, log_height_linear_family m (σ1 k) (by omega), sub_zero]
      rw [← Complex.re_add_im (ψ m (σ1 k) 0), has_fderiv_at_im_of_has_deriv_at]
      simpa using h_loc_8895 m (σ1 k) hk 0 (mem_ball_self hR)
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
    have h_measurable_7 := h_ne_zero_1198 m
    calc ‖ψ m (σ1 k) w‖ ≤ 2 * A m * ‖w‖ / ((m : ℝ) + 1 - ‖w‖) + ‖ψ m (σ1 k) 0‖ * ((m : ℝ) + 1 + ‖w‖) /
          ((m : ℝ) + 1 - ‖w‖) := hBC
      _ ≤ _ := by gcongr <;> linarith)
  set σ : ℕ → ℕ := fun k => σ1 (σ2 k) with h_arg_14565
  have hσ : StrictMono σ := hσ1.comp hσ2
  have h_loc_13342 : TendstoLocallyUniformlyOn (fun k => H (σ k)) rectangular_matrix_condition atTop Ω := fun u hu x hx => by
    obtain ⟨t, ht, exi_115⟩ := h_le_1965 u hu x hx
    exact ⟨t, ht, hσ2.tendsto_atTop.eventually exi_115⟩
  set L : ℕ → ℂ → Space_1 N := fun m z => rectangular_matrix_condition (z + exists_common_valuation_denominator m) with h_loc_21268
  set Φ : ℕ → ℂ → ℂ := fun m z => h_arg_478 (z + exists_common_valuation_denominator m) with h_arg_2180
  have h_loc_7835 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => G m (σ k) z) atTop (𝓝 (L m z)) := by
    intro m z hz
    have := h_loc_13342.tendsto_at (mem_iUnion.2 ⟨m, h_loc_11838 m z hz⟩)
    refine this.congr fun k => ?_
    rw [h_mem_2347 m _ _ (h_loc_11838 m z hz), add_sub_cancel_right]
  have h_loc_19790 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => ψ m (σ k) z) atTop (𝓝 (Φ m z)) := by
    intro m z hz
    have := h_arg_1759.tendsto_at (mem_iUnion.2 ⟨m, h_loc_11838 m z hz⟩)
    refine this.congr fun k => ?_
    rw [h_loc_3876 m _ _ (h_loc_11838 m z hz), add_sub_cancel_right]
  have h_loc_13903 : ∀ m : ℕ, DifferentiableOn ℂ (L m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    h_arg_2707.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, h_loc_11838 m z hz⟩)
  have h_cont_57 : ∀ m : ℕ, DifferentiableOn ℂ (Φ m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    h_arg_10548.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, h_loc_11838 m z hz⟩)
  have h_loc_11483 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ≠ 0 := by
    intro m z hz h0
    have hlim := (continuous_complex_coordinate_function.tendsto _).comp (h_loc_7835 m z hz)
    have has_independent_restrictions : Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ exists_bounded_radical_certificate (L m z) :=
      ge_of_tendsto hlim ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => (h_loc_13043 m (σ k) hk z hz).1)
    rw [h0, radical_zero_1] at has_independent_restrictions
    exact absurd has_independent_restrictions (not_le.2 (Real.exp_pos _))
  have h_loc_3728 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ∈ S := by
    intro m z hz
    have hmem : L m z ∈ insert 0 S := hSc.mem_of_tendsto (h_loc_7835 m z hz)
      ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => Set.mem_insert_of_mem _ (h_le_6322 m (σ k) hk z hz))
    exact (Set.mem_insert_iff.1 hmem).resolve_left (h_loc_11483 m z hz)
  have hrel : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L (m + 1) z = exp (Φ m z) • L m z := by
    intro m z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    refine tendsto_nhds_unique (h_loc_7835 (m + 1) z hz') ?_
    simp only [h_loc_6948]
    exact ((Complex.continuous_exp.tendsto _).comp (h_loc_19790 m z hz)).smul (h_loc_7835 m z hz)
  obtain ⟨f, hfd, bracket_cartan_lowering, c, a, hc, eq_zero_of_rat_mul_integral, hfd0⟩ :=
    DifferentiableMeasure.analytic_approximation_on_balls (fun y hy c hc => h_mem_1862 y hy c hc) L Φ h_loc_13903 h_loc_3728 h_cont_57 hrel
  have h_loc_14538 : (0 : ℂ) ∈ ball (0 : ℂ) (((0 : ℕ) : ℝ) + 1) := mem_ball_self (by norm_num)
  have h_loc_14361 := h_loc_11483 0 0 h_loc_14538
  have h_loc_18954 : measurable_fiber_integral_sum (L 0 0) (deriv (L 0) 0) = 1 := by
    have hU : ball (exists_common_valuation_denominator 0) (((0 : ℕ) : ℝ) + 1) ⊆ Ω := subset_iUnion (fun m : ℕ => ball (exists_common_valuation_denominator m) ((m : ℝ) + 1)) 0
    have hderiv := ((h_loc_13342.mono hU).deriv ((hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)).mono
      fun k hk => h_loc_20960 0 (σ k) hk) isOpen_ball).tendsto_at (h_loc_11838 0 0 h_loc_14538)
    have h_le_6417 : deriv (L 0) 0 = deriv rectangular_matrix_condition (0 + exists_common_valuation_denominator 0) := by
      simp only [h_loc_21268]; exact deriv_comp_add_const _ _ _
    rw [h_le_6417]
    refine tendsto_nhds_unique (tendsto_fiber_integral_sum h_loc_14361 (h_loc_7835 0 0 h_loc_14538) hderiv) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk
    have exi_115 : H (σ k) =ᶠ[𝓝 (0 + exists_common_valuation_denominator 0)] fun z => G 0 (σ k) (z - exists_common_valuation_denominator 0) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (h_loc_11838 0 0 h_loc_14538)) fun z hz => h_mem_2347 0 _ z hz
    simp only [Function.comp_apply]
    rw [exi_115.deriv_eq, deriv_comp_sub_const, zero_add, sub_self]
    have h_diff_42 : DifferentiableAt ℂ (h 0 (σ k)) 0 :=
      (h_le_545 0 (σ k) hk).differentiableAt (isOpen_ball.mem_nhds h_loc_14538)
    have h_diff_56 : DifferentiableAt ℂ (g (σ k)) 0 :=
      (hgd (σ k)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    have hD : HasDerivAt (fun z => exp (h 0 (σ k) z) • g (σ k) z) _ 0 :=
      h_diff_42.hasDerivAt.cexp.smul h_diff_56.hasDerivAt
    simp only [h_loc_7129]
    rw [hD.deriv, fiber_integral_shear_invariant hG (fun h0 => hS0 (h0 ▸ h_le_396 (σ k) 0 (mem_ball_self (by positivity))))
      _ (Complex.exp_ne_zero _), hg0]
  have h_ne_zero_1264 : f 0 ≠ 0 := fun h0 => hS0 (h0 ▸ bracket_cartan_lowering 0)
  have to_homogeneous_elimination_data : ∀ i j, deriv f 0 i * f 0 j = deriv f 0 j * f 0 i := by
    intro i j
    have hD := (hfd 0).hasDerivAt
    have hi := (hasDerivAt_pi.1 hD i).mul_const (f 0 j)
    have hj := (hasDerivAt_pi.1 hD j).mul_const (f 0 i)
    have heq : (fun z => f z i * f 0 j) = fun z => f z j * f 0 i := funext fun z => h_loc_4955 f hfd bracket_cartan_lowering z 0 i j
    rw [heq] at hi
    exact hi.unique hj
  have house_zero_2 := fiber_integral_sum_eq_zero_of_collinear hG h_ne_zero_1264 to_homogeneous_elimination_data
  rw [eq_zero_of_rat_mul_integral, hfd0, fiber_integral_shear_invariant hG h_loc_14361 _ hc, h_loc_18954] at house_zero_2
  exact one_ne_zero house_zero_2

end w_arith.Hyperbolic_1
