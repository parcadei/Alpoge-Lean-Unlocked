import P.MatrixBoundsOfEntrywiseApprox_M26085

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.P
open Matrix Complex Filter Topology Metric
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation differential_continuity_condition_36)
variable {D : IsHypersurfacePresentation} {ι : Type}

theorem count_1 {x w : ι → ℝ} {a : ℝ} {c k : ℕ} (a0 : 0 ≤ a) (hk : 2 * c + 2 ≤ k) (p : ∀ i, 0 ≤ x i ∧ 1 ≤ a * x i ∧
    w i ≤ a * (1 + x i) ^ c) (h : ∀ T, 1 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, x i ≤ T) → (s.card : ℝ) ≤ a * T ^ c)
    (s : Finset ι) : ∑ i ∈ s, w i / x i ^ k ≤
      a * (a * 2 ^ c * (1 + a) ^ k) * ∑ m ∈ s.image fun i => ⌈x i⌉₊, 1 / (m : ℝ) ^ 2 := by
  have q : ∀ i, 0 < x i := fun i => pos_of_mul_pos_right (one_pos.trans_le (p i).2.1) a0
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem (fun i => ⌈x i⌉₊) hi), Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  obtain ⟨i₀, -, e⟩ := Finset.mem_image.1 hm
  have m1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 ((Nat.ceil_pos.2 (q i₀)).trans_eq e)
  refine (Finset.sum_le_card_nsmul _ _ (a * 2 ^ c * (1 + a) ^ k / m ^ (c + 2)) fun i hi => ?_).trans ?_
  · have e : ⌈x i⌉₊ = m := (Finset.mem_filter.1 hi).2
    have a1 : x i ≤ m := e ▸ Nat.le_ceil _
    have a2 : (m : ℝ) ≤ (1 + a) * x i := by
      have := Nat.ceil_lt_add_one (p i).1
      rw [e] at this
      linarith [(p i).2.1]
    have a3 := q i
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ a * (2 * m) ^ c * m ^ (c + 2) := mul_le_mul_of_nonneg_right ((p i).2.2.trans (by gcongr; linarith))
          (by positivity)
      _ = a * 2 ^ c * m ^ (2 * c + 2) := by ring
      _ ≤ a * 2 ^ c * ((1 + a) * x i) ^ k := mul_le_mul_of_nonneg_left
          ((pow_le_pow_right₀ m1 hk).trans (by gcongr)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (h m m1 _ fun i hi =>
      (Nat.le_ceil _).trans_eq (congrArg _ (Finset.mem_filter.1 hi).2))
      (by positivity)).trans_eq ?_
    field_simp
    ring

theorem fin (c : HomogeneousConePresentation D) {j : ι → complex_coordinate_condition D.n ℝ → ℂ} (hj : ∀ i, D.DifferentiablePointGerm (j i)) {C : ℝ} {n : ℕ} (C0 : 0 ≤ C)
    (lo : ∀ y ∈ D.X, ∀ i, 1 ≤ C * (1 + ‖y‖) ^ n * ‖j i y‖) (group_action_of_lie_data : ∀ y ∈ D.X, ∀ T, 1 ≤ T → {i | ‖j i y‖ ≤ T}.Finite)
    {K : Set (complex_coordinate_condition D.n ℝ)} (shifted_commutator_sandwich_eq_zero : K ⊆ D.X) (mul_106 : IsCompact K) {T : ℝ} (T1 : 1 ≤ T) : {i | ∃ y ∈ K, ‖j i y‖ ≤ T}.Finite := by
  have ne : ∀ y ∈ D.X, ∀ i, 0 < ‖j i y‖ := fun y hy i =>
    pos_of_mul_pos_right (one_pos.trans_le (lo y hy i)) (by positivity)
  refine mul_106.induction_on (p := fun K => {i | ∃ y ∈ K, ‖j i y‖ ≤ T}.Finite) (by simp)
    (fun s t h a => a.subset fun i ⟨y, b, e⟩ => ⟨y, h b, e⟩)
    (fun s t a b => (a.union b).subset fun i ⟨y, b, e⟩ => b.imp (fun h => ⟨y, h, e⟩) fun h => ⟨y, h, e⟩) fun x hx => ?_
  obtain ⟨evr_100, blm_100, -⟩ := c.bij.2 x (shifted_commutator_sandwich_eq_zero hx)
  obtain ⟨r, p, s, K', a1, a2, a3⟩ := mab_100 c evr_100
  obtain ⟨R, hR⟩ := a2.isBounded.exists_norm_le
  have norm_sq_mul_pow_le_sum_of_squares : ∀ i, ∀ v ∈ ball (c.cd x) r, ‖(j i (c.pt v))⁻¹‖ ≤ C * (1 + R) ^ n := fun i v wed_100 => by
    have := hR _ (a3 wed_100)
    rw [norm_inv, inv_le_iff_one_le_mul₀ (ne _ (a1 (a3 wed_100)) i)]
    exact (lo _ (a1 (a3 wed_100)) i).trans (by gcongr)
  generalize C * (1 + R) ^ n = A at norm_sq_mul_pow_le_sum_of_squares
  have l : Tendsto c.cd (𝓝[K] x) (𝓝 (c.cd x)) := (c.ana_103.2 x (shifted_commutator_sandwich_eq_zero hx)).mono shifted_commutator_sandwich_eq_zero
  refine ⟨_, (l.eventually (ball_mem_nhds _ p)).and (((l.dist (tendsto_const_nhds (x := c.cd x))).const_mul
    ((A + A) / r)).eventually_lt_const (show _ < (2 * T)⁻¹ by simp; linarith) |>.and self_mem_nhdsWithin),
      (group_action_of_lie_data x (shifted_commutator_sandwich_eq_zero hx) (2 * T) (by linarith)).subset fun i ⟨y, ⟨h1, h2, h3⟩, e⟩ => ?_⟩
  have z := (dist_le_div_mul_dist_of_mapsTo_ball (f := fun v => (j i (c.pt v))⁻¹) (R₂ := A + A)
    ((((pull_differentiable_germ_iff c).1 (hj i)).mono s).inv fun v wed_100 => norm_pos_iff.1 (ne _ (a1 (a3 wed_100)) i))
    (fun v wed_100 => mem_closedBall_iff_norm.2 (norm_sub_le_of_le (norm_sq_mul_pow_le_sum_of_squares i v wed_100) (norm_sq_mul_pow_le_sum_of_squares i _ (mem_ball_self p)))) h1).trans_lt h2
  simp only [blm_100, (c.bij.2 y (shifted_commutator_sandwich_eq_zero h3)).2.1, dist_eq_norm] at z
  have w := (norm_sub_norm_le _ _).trans_lt z
  have u := inv_anti₀ (ne y (shifted_commutator_sandwich_eq_zero h3) i) e
  rw [norm_inv, norm_inv, mul_inv] at w
  refine (inv_le_inv₀ (by linarith) (ne x (shifted_commutator_sandwich_eq_zero hx) i)).1 ?_
  rw [mul_inv]
  linarith

theorem analytic_matrix_of_continuity (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_36) : analytic_matrix_condition_2 := fun D ι g f C c hf h k hk => by
  classical
  obtain ⟨ch, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans ((h _ exists_bounded_polynomial_coefficients).2 1 le_rfl ∅ (by simp))) (by positivity)
  have sz := Real.summable_one_div_nat_pow.2 one_lt_two
  have key := fun y (hy : y ∈ D.X) => count_1 (x := fun i => ‖D.automorphy_factor_pow_ne_zero_and_continuous (g i) y‖) (w := fun i => ‖f i y‖) (a := C * (1 + ‖y‖) ^ c)
    (by positivity) hk (fun i => ⟨norm_nonneg _, ((h y hy).1 i).1, ((h y hy).1 i).2.trans_eq (by rw [mul_pow, mul_assoc])⟩)
      fun T a s b => ((h y hy).2 T a s b).trans_eq (by rw [mul_pow, mul_assoc])
  simp only [← norm_pow, ← norm_div] at key
  have mul_106 := fun y hy s => (key y hy s).trans (mul_le_mul_of_nonneg_left
    (sz.sum_le_tsum _ fun _ _ => by positivity) (by positivity))
  have cont_diff_at_smul_fderiv_apply := fun y hy => summable_of_sum_le (fun _ => norm_nonneg _) (mul_106 y hy)
  have tendsto_coeff_sum_smul : ∀ K ⊆ D.X, IsCompact K → ∀ ε > 0, ∃ s : Finset ι, ∀ s' ≥ s, ∀ y ∈ K,
      ∑' i : {i // i ∉ s'}, ‖f i y / D.automorphy_factor_pow_ne_zero_and_continuous (g i) y ^ k‖ ≤ ε := fun K shifted_commutator_sandwich_eq_zero mul_106 ε p => by
    obtain ⟨R, local_pair_relation, hR⟩ := mul_106.isBounded.exists_pos_norm_le
    obtain ⟨s₀, e⟩ := summable_iff_vanishing_norm.1 (sz.mul_left
      (C * (1 + R) ^ c * (C * (1 + R) ^ c * 2 ^ c * (1 + C * (1 + R) ^ c) ^ k))) ε p
    have group_action_of_lie_data := fin ch (fun i => (automorphy_factor_mem cn (g i)).1) C0 (fun y hy i => ((h y hy).1 i).1) (fun y hy T a => by
      by_contra z
      obtain ⟨m, b⟩ := exists_nat_gt (C * ((1 + ‖y‖) * T) ^ c)
      obtain ⟨s, s1, s2⟩ := Set.Infinite.exists_subset_card_eq z m
      exact b.not_ge (s2 ▸ (h y hy).2 T a s fun i hi => s1 hi)) shifted_commutator_sandwich_eq_zero mul_106 (le_max_left (1 : ℝ) (s₀.sup id : ℕ))
    refine ⟨group_action_of_lie_data.toFinset, fun s' hs y hy => Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun u => ?_⟩
    have a := key y (shifted_commutator_sandwich_eq_zero hy) (u.map (Function.Embedding.subtype _))
    have b := e ((u.map (Function.Embedding.subtype _)).image fun i => ⌈‖D.automorphy_factor_pow_ne_zero_and_continuous (g i) y‖⌉₊) (Finset.disjoint_left.2 (by
      simp only [Finset.mem_image, Finset.mem_map]
      rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩ z
      exact i.2 (hs (group_action_of_lie_data.mem_toFinset.2 ⟨y, hy, le_max_of_le_right ((Nat.le_ceil _).trans
        (Nat.cast_le.2 (Finset.le_sup (f := id) z)))⟩))))
    have := hR y hy
    rw [Finset.sum_map] at a
    rw [← Finset.mul_sum] at b
    exact a.trans (le_trans (by gcongr) ((le_abs_self _).trans b.le))
  refine ⟨⟨differentiable_germ_of_uniform_limit ch (l := atTop) (differentiable_germ_linear_combination_3 fun i => differentiable_germ_div_pow (hf i) (automorphy_factor_mem cn (g i)).1 (fun y hy z => by
      have := ((h y hy).1 i).1
      rw [z, norm_zero, mul_zero] at this
      exact this.not_gt one_pos) k) fun K shifted_commutator_sandwich_eq_zero mul_106 => tendstoUniformlyOn_iff.2 fun ε p => ?_,
    C * (C * 2 ^ c * (1 + C) ^ k) * ∑' m : ℕ, 1 / (m : ℝ) ^ 2, c * (k + 2), fun y hy => ?_⟩,
    fun K shifted_commutator_sandwich_eq_zero mul_106 ε p => (tendsto_coeff_sum_smul K shifted_commutator_sandwich_eq_zero mul_106 ε p).imp fun s e y hy => ⟨cont_diff_at_smul_fderiv_apply y (shifted_commutator_sandwich_eq_zero hy), e s le_rfl y hy⟩⟩
  · obtain ⟨s, e⟩ := tendsto_coeff_sum_smul K shifted_commutator_sandwich_eq_zero mul_106 _ (half_pos p)
    filter_upwards [eventually_ge_atTop s] with s' hs y hy
    beta_reduce
    rw [← (cont_diff_at_smul_fderiv_apply y (shifted_commutator_sandwich_eq_zero hy)).of_norm.sum_add_tsum_subtype_compl s', dist_eq_norm, add_sub_cancel_left]
    exact ((norm_tsum_le_tsum_norm ((cont_diff_at_smul_fderiv_apply y (shifted_commutator_sandwich_eq_zero hy)).subtype _)).trans (e s' hs y hy)).trans_lt (half_lt_self p)
  · refine ((norm_tsum_le_tsum_norm (cont_diff_at_smul_fderiv_apply y hy)).trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (mul_106 y hy))).trans ?_
    have a := one_le_pow₀ (n := c) (one_le_log_norm_discr_sum y)
    rw [pow_mul, mul_right_comm _ _ (_ ^ (k + 2))]
    generalize (1 + ‖y‖) ^ c = T at a
    refine mul_le_mul_of_nonneg_right (le_of_le_of_eq (b := C * T * (C * T * 2 ^ c * ((1 + C) * T) ^ k))
      (by gcongr; linarith) (by rw [mul_pow]; ring)) (tsum_nonneg fun _ => by positivity)

end finite_scale_index.analytic_on_complex_ball.P
