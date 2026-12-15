module
public import P.LocalExponentSumSubCorrection_M52190
public import P.ErrorBoundTransform_M77087
public import P.ScaleFactor_M09715
public import P.BallScaleBound_M18546
public import P.GaloisMeasureCondition_M05108
public import P.ExistsMeasureScaleExponents_M03521
public import P.IndexedWeightProfileBound_M43006
public import P.MeasureIndexBounds_M81098
public import P.WindowWidthPos_M36656
public import P.DistResidueMapLe_M30227

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125

set_option maxHeartbeats 800000 in
theorem galois_measure_implication (hL : galois_measure_condition_1) (hP : galois_profile_base_change_bound) (hR : galois_measure_condition) : galois_number_field_condition_7 := by
  obtain ⟨h_loc_23990, h_mem_884, h_loc_6093⟩ := exists_galois_exponent hP
  obtain ⟨h_arg_1232, h_arg_6368, h_loc_24806⟩ := galois_measure_scale_bound hL hP hR
  have hκ : 10 ≤ max h_loc_23990 h_arg_1232 := le_trans h_mem_884 (le_max_left _ _)
  obtain ⟨c, c', hc, h_loc_2028⟩ := exists_measure_scale_exponents (max h_loc_23990 h_arg_1232) hκ
  refine ⟨c, c', by omega, ?_⟩
  intro w m ℓ sc sc₁ g L commute_adjoin_of_commute_pow hℓ hn hn₁ hω₁ hT₁ he₁ hτ₁ hG₁ h_loc_492 h_loc_480 h_loc_24559 h_loc_2635 h_loc_3706 h_le_3233 h_cont_3 hη
    vr j₀ wd M a h_loc_306 htop hT
  obtain ⟨h, k, S, G, projective_scalar_extension, root_relations, hτ, he, h_arg_9067, h_arg_2538⟩ :=
    h_loc_2028 m ℓ sc g L commute_adjoin_of_commute_pow hℓ hn h_loc_24559 h_loc_2635 h_loc_3706 h_le_3233 h_cont_3 hη h_loc_306 htop hT
  change MeasureParameterBounds (max h_loc_23990 h_arg_1232) sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G wd at projective_scalar_extension
  have admissible_submodule := projective_scalar_extension.mono h_mem_884 (le_max_left _ _)
  have h_loc_24019 := projective_scalar_extension.mono h_arg_6368 (le_max_right _ _)
  have hlo : sc.lo = (⌊sc.lo⌋₊ : ℝ) := h_loc_2635.2.2.2.2.2.2.1
  have h_loc_7458 : sc.Y ≤ 4 * (⌊sc.lo⌋₊ : ℝ) := h_loc_24559.trans_eq (congrArg (fun t => 4 * t) hlo)
  have h_loc_20933 := projective_scalar_extension.million_le_measure_size
  have par_101 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) h_loc_20933
    exact_mod_cast this
  have h_loc_18223 := projective_scalar_extension.window_width_pos
  have h_lt_203 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) h_loc_20933
  have h_lt_942 : 0 < (m : ℝ) ^ 2 * wd := by positivity
  have h_lt_1269 : 0 < (m : ℝ) * wd := by positivity
  have hj := MeasureParameterBounds.ball_scale_bound_pos g L
  have h_le_2002 := projective_scalar_extension.log_bound_3
  have nor_101 : 2 ≤ c := by omega
  have h_loc_16949 : LipschitzCutoff (1 / 20) (interval_kernel (200 * ℓ) (1 / 20)) :=
    scaled_error_lipschitz_cutoff (by norm_num) (by norm_num) (by linarith)
  have hK : 2 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η) := by
    have := projective_scalar_extension.top_le; linarith
  obtain ⟨iA, is_term_binary_apply, hE⟩ := lipschitz_cutoff_ball_estimate (A := 2 ^ h) (m := m) (j₀ := g.ball_scale_bound L)
    (M := (m : ℝ) * wd) (a := (m : ℝ) ^ 2 * wd) h_loc_16949 g Nat.one_le_two_pow par_101 hj projective_scalar_extension.ball_scale_mul_le
    projective_scalar_extension.eight_mul_width_le_sq_mul_width projective_scalar_extension.beta_le_ball_scale_third hK projective_scalar_extension.scale_eq_4
  have h_le_1681 : finite_ball_bound_condition g L m h ℓ wd iA is_term_binary_apply := hE
  have h_loc_6248 := projective_scalar_extension.exponential_scale_window h_le_1681.1
  set A := 2 ^ h with h_arg_14139
  set rr : ℕ → ℝ := fun α => g.β * Real.exp (is_term_binary_apply α * g.η) / ((m : ℝ) ^ 2 * wd) with h_loc_5812
  simp only [M, a]
  have h_ne_zero_861 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hpc : (200 : ℝ) ≤ ℓ ^ c := le_trans h_le_2002 (le_self_pow₀ (by linarith) (by omega))
  have hsr : ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 = ∑ α : Fin A, (A : ℝ) * rr α :=
    (finite_fiber_sum (fun p => rr p.1)).trans (by simp)
  have hcard : ((A * A : ℕ) : ℝ) = ∑ _α : Fin A, (A : ℝ) := by simp
  refine ⟨A * A, fun x => rr (finProdFinEquiv.symm x).1, fun x => (tower_constants_at h_loc_6248 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt), fun x => iA (finProdFinEquiv.symm x).1, fun x => is_term_binary_apply (finProdFinEquiv.symm x).1,
    fun x => profile_weight m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2, measure_scale m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_arg_14139]; positivity
  · exact projective_scalar_extension.dyadic_square_le_scale_cube.trans root_relations
  · have hk := (measure_scale_bounds_1 h_loc_6248).1
    have exh_100 := projective_scalar_extension.log_size_le_scale_pow nor_101
    have hlm : 0 < Real.log m := Real.log_pos (by linarith)
    calc (m : ℝ) / ℓ ^ c ≤ m / (2000 * Real.log m) :=
          div_le_div_of_nonneg_left h_lt_203.le (by positivity) exh_100
      _ ≤ measure_scale m := hk
  · exact (measure_scale_bounds_1 h_loc_6248).2
  · intro x
    obtain ⟨hr1, rea_104⟩ := h_loc_6248.mem_iff_sub_const_bounded _ (finProdFinEquiv.symm x).1.isLt
    refine ⟨by linarith, rea_104, ?_, h_loc_6248.tiles _ (finProdFinEquiv.symm x).1.isLt⟩
    rw [tower_constants_n h_loc_6248 (finProdFinEquiv.symm x).1.isLt]
    exact finite_count_bound_le_twice h_loc_6248 _ (finProdFinEquiv.symm x).2.isLt
  · intro x
    exact h_loc_6248.top_eq _ (finProdFinEquiv.symm x).1.isLt
  · intro x i h1 h2
    exact ball_iteration_eq_one h_loc_6248 (finProdFinEquiv.symm x).1.isLt _ h1 h2
  · intro x i hi
    beta_reduce at hi
    obtain ⟨h1, h2, -⟩ := h_loc_6248.tiles _ (finProdFinEquiv.symm x).1.isLt
    show finite_ball_iteration_bound g L m A k wd (rr (finProdFinEquiv.symm x).1) (is_term_binary_apply (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 i = 0
    unfold finite_ball_iteration_bound
    rw [if_neg (by omega), if_neg (by omega)]
  · intro x
    obtain ⟨-, -, h1, h2, -, -⟩ := h_le_1681.1 _ (finProdFinEquiv.symm x).1.isLt
    have hee := exp_eta_le g
    have h_loc_2626 : (30 : ℝ) ≤ c := by exact_mod_cast (by omega : 30 ≤ c)
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c)
      have h4 := mul_le_mul_of_nonneg_left h_loc_2626 h_lt_1269.le
      linarith
    · have h3 := mul_le_mul_of_nonneg_left hee (by linarith : (0 : ℝ) ≤ 1.3 * ((m : ℝ) * wd))
      have h4 := mul_le_mul_of_nonneg_right h_loc_2626 h_lt_1269.le
      linarith
  · intro x
    exact measurable_profile_weight h_loc_6248 _ _
  · intro x μ hμ
    have hμ' : g.ball_scale_bound L ≤ μ := hμ
    obtain ⟨h1, h2⟩ := profile_weight_bounds h_loc_6248 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ'
    refine ⟨h1, h2.trans (min_le_min le_rfl ?_)⟩
    have hμp : 0 < μ := lt_of_lt_of_le hj hμ'
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left h_lt_1269.le hc1) hμp.le
  · intro x μ μ' hμ hμμ'
    exact profile_weight_growth_bound h_loc_6248 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ μ' hμ hμμ'
    exact mul_profile_weight_mono h_loc_6248 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ hμ hμ'
    exact profile_weight_le_tower_scale h_loc_6248 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμ'
  · intro μ hμ
    have hμ' : 2 * g.ball_scale_bound L ≤ μ := hμ
    constructor
    · have key : ∀ α : Fin A, (A : ℝ) * rr α * measure_scale m * real_measure_profile (μ / wd) - 200 * A ≤
          ∑ a : Fin A, rr α * profile_weight m A wd (rr α) a (rr α * μ) := by
        intro α
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a => profile_weight m A wd (rr α) a (rr α * μ))]
        have h1 := profile_weight_sum_lower h_loc_6248 α.isLt hμ'
        obtain ⟨hr1, rea_104⟩ := h_loc_6248.mem_iff_sub_const_bounded _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right rea_104 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * measure_scale m * real_measure_profile (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * measure_scale m * real_measure_profile (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * measure_scale m * real_measure_profile (μ / wd) - ((A * A : ℕ) : ℝ) * ℓ ^ c
          ≤ ∑ α : Fin A, ((A : ℝ) * rr α * measure_scale m * real_measure_profile (μ / wd) - 200 * A) := by
            rw [hsr, hcard, e1, e2, Finset.sum_sub_distrib]
            exact sub_le_sub le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_ne_zero_861])
        _ ≤ ∑ α : Fin A, ∑ a : Fin A, rr α * profile_weight m A wd (rr α) a (rr α * μ) :=
            Finset.sum_le_sum fun α _ => key α
        _ = ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * profile_weight m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 (rr (finProdFinEquiv.symm x).1 * μ) :=
            (finite_fiber_sum (fun p => rr p.1 * profile_weight m A wd (rr p.1) p.2 (rr p.1 * μ))).symm
    · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * (tower_constants_at h_loc_6248 α a α.isLt).real_scale_1 (rr α * μ) ≤
          (A : ℝ) * rr α * measure_scale m * real_measure_profile (μ / wd) + 200 * A := by
        intro α
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun a => (tower_constants_at h_loc_6248 α a α.isLt).real_scale_1 (rr α * μ))]
        have h1 := tower_scale_sum_upper h_loc_6248 α.isLt hμ'
        obtain ⟨hr1, rea_104⟩ := h_loc_6248.mem_iff_sub_const_bounded _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right rea_104 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * measure_scale m * real_measure_profile (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * measure_scale m * real_measure_profile (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * (tower_constants_at h_loc_6248 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).real_scale_1 (rr (finProdFinEquiv.symm x).1 * μ)
          = ∑ α : Fin A, ∑ a : Fin A, rr α * (tower_constants_at h_loc_6248 α a α.isLt).real_scale_1 (rr α * μ) :=
            finite_fiber_sum (fun p => rr p.1 * (tower_constants_at h_loc_6248 p.1 p.2 p.1.isLt).real_scale_1 (rr p.1 * μ))
        _ ≤ ∑ α : Fin A, ((A : ℝ) * rr α * measure_scale m * real_measure_profile (μ / wd) + 200 * A) :=
            Finset.sum_le_sum fun α _ => key α
        _ ≤ (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * measure_scale m * real_measure_profile (μ / wd) + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
            rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
            exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_ne_zero_861])
  · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * ((tower_constants_at h_loc_6248 α a α.isLt).n : ℝ) ≤
        4 * ((A : ℝ) * rr α) * measure_scale m + 200 * A := by
      intro α
      rw [← Finset.mul_sum]
      have hn' : ∀ a : Fin A, ((tower_constants_at h_loc_6248 α a α.isLt).n : ℝ) = finite_count_bound m A k a := fun a => by
        rw [tower_constants_n h_loc_6248]
      simp only [hn']
      rw [Fin.sum_univ_eq_sum_range (fun a => (finite_count_bound m A k a : ℝ))]
      have h1 := finite_count_sum_le h_loc_6248
      obtain ⟨hr1, rea_104⟩ := h_loc_6248.mem_iff_sub_const_bounded _ α.isLt
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
      have h3 := mul_le_mul_of_nonneg_right rea_104 (by linarith : (0 : ℝ) ≤ 100 * A)
      linarith only [h2, h3]
    have e1 : 4 * (∑ α : Fin A, (A : ℝ) * rr α) * measure_scale m =
        ∑ α : Fin A, 4 * ((A : ℝ) * rr α) * measure_scale m := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
    calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * ((tower_constants_at h_loc_6248 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n : ℝ)
        = ∑ α : Fin A, ∑ a : Fin A, rr α * ((tower_constants_at h_loc_6248 α a α.isLt).n : ℝ) :=
          finite_fiber_sum (fun p => rr p.1 * ((tower_constants_at h_loc_6248 p.1 p.2 p.1.isLt).n : ℝ))
      _ ≤ ∑ α : Fin A, (4 * ((A : ℝ) * rr α) * measure_scale m + 200 * A) :=
          Finset.sum_le_sum fun α _ => key α
      _ ≤ 4 * (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * measure_scale m + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
          rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
          exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_ne_zero_861])
  · intro representation_mem_of_pair _ inv_height_bound_iff_mul_mem h_loc_18040 h_le_1475 hgq unit_scale_pair_approx JB
    have bounded_field_representation_one := projective_scalar_extension.one_le_scaled_sq_width
    have h_loc_1478 := scaled_pow_le_pow h_le_2002 (le_max_left h_loc_23990 h_arg_1232) hκ hc
    have h_loc_13969 := scaled_pow_le_pow h_le_2002 (le_max_right h_loc_23990 h_arg_1232) hκ hc
    constructor
    · have h_loc_15676 : ∀ x : Fin (A * A), polynomial_scale_bound h_loc_23990 sc.ω m ℓ S wd 1 (inv_height_bound_iff_mul_mem (tower_constants_at h_loc_6248 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) := by
        intro x
        obtain ⟨h1, h2, -⟩ := hgq x
        refine (h_arg_2538 _ (by exact_mod_cast h1) ?_).mono (le_max_left _ _) bounded_field_representation_one
        have h2' : ((inv_height_bound_iff_mul_mem (tower_constants_at h_loc_6248 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) ≤ representation_mem_of_pair := by exact_mod_cast h2
        exact (Real.log_le_log (by positivity) h2').trans h_le_1475
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x : Fin (A * A), Real.exp ((200 * ℓ) ^ (h_loc_23990 + 3)) ≤ ((inv_height_bound_iff_mul_mem (tower_constants_at h_loc_6248 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) := by
        intro x
        obtain ⟨-, -, h3⟩ := hgq x
        have : (200 * ℓ) ^ (h_loc_23990 + 3) ≤ ℓ ^ c := by
          have := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (h_loc_23990 + 3); linarith
        push_cast
        exact (Real.exp_le_exp.2 this).trans h3
      have h_linIndep_45 : ∀ x x' : Fin (A * A), (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm x').2 →
          inv_height_bound_iff_mul_mem (tower_constants_at h_loc_6248 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 = inv_height_bound_iff_mul_mem (tower_constants_at h_loc_6248 (finProdFinEquiv.symm x').1 (finProdFinEquiv.symm x').2 (finProdFinEquiv.symm x').1.isLt).n + 1 := by
        intro x x' hxx'
        rw [tower_constants_n h_loc_6248, tower_constants_n h_loc_6248, hxx']
      have hPa := h_loc_6093 w sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G wd sc₁ iA is_term_binary_apply finProdFinEquiv.symm
        (fun x => inv_height_bound_iff_mul_mem (tower_constants_at h_loc_6248 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) admissible_submodule h_le_1681 hω₁ hn₁ (h_loc_492.trans hlo) (by rw [h_loc_480]; exact h_loc_7458)
        (by rw [hT₁]; exact root_relations.trans hT) (by rw [hτ₁]; exact hτ) (by rw [he₁]; exact he) h_loc_15676 parabolic_lie_automorphism_exp_of_nilpotent_ad h_linIndep_45 unit_scale_pair_approx
      intro X hX
      refine FlatUltrafilterModel.WeightedFiberEstimate.mono w (hPa X hX) root_relations ?_ le_rfl
      refine add_le_add (le_of_eq (Finset.sum_congr rfl ?_)) ?_
      · intro x _
        beta_reduce
        rw [← h_loc_6248.top_eq _ (finProdFinEquiv.symm x).1.isLt]; push_cast; ring
      · rw [Fintype.card_fin]
        calc ((A * A : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (h_loc_23990 + 3)
            = ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ (h_loc_23990 + 3)) := by ring
          _ ≤ ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * ℓ ^ c :=
            mul_le_mul_of_nonneg_left h_loc_1478 (mul_nonneg (Nat.cast_nonneg _) h_lt_942.le)
    · have h_loc_15676 := (h_arg_9067 representation_mem_of_pair h_loc_18040 h_le_1475).mono (le_max_right _ _) bounded_field_representation_one
      have hPb := h_loc_24806 w sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G wd sc iA is_term_binary_apply rr h_loc_6248 finProdFinEquiv.symm representation_mem_of_pair h_loc_24019 h_le_1681
        rfl hn hlo h_loc_7458 (root_relations.trans hT) hτ he h_loc_15676 JB
      intro X hX
      refine FlatUltrafilterModel.WeightedFiberEstimate.mono w (hPb X hX) root_relations ?_ le_rfl
      rw [Fintype.card_fin]
      have h_loc_24386 : 0 ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) := by positivity
      have hp0 := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (h_arg_1232 + 3)
      calc ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (200 * ℓ) ^ (h_arg_1232 + 3)
          ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (4 * (200 * ℓ) ^ (h_arg_1232 + 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) h_loc_24386
        _ ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * ℓ ^ c := mul_le_mul_of_nonneg_left h_loc_13969 h_loc_24386

end com_125
