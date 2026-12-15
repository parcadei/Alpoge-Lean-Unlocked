module
public import P.ModularMatrix_M26446
public import P.EventuallyZeroOfRepresentsZero_M07243
public import P.ImLowerUnipotentSmul_M00700
public import P.ExistsQPolynomialNonvanishing_M16355
public import P.ExistsUniformHorizontalBound_M18440
public import P.PowerSeriesCoeffBoundOfAnalytic_M20378
public import P.PowerSeriesLeadingTermEstimate_M45565
public import P.CountableNonzeroOfMeromorphicGermZero_M81802
public import P.ExpBoundOfScaleSeparation_M51278

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

namespace meromorphic_reduction_1

theorem countable_preimage_q_param {s : Set ℂ} (hs : s.Countable) :
    {τ : ℍ | Function.Periodic.qParam 1 τ ∈ s}.Countable := by
  have hinj : Set.InjOn (fun τ : ℍ ↦ (Function.Periodic.qParam 1 τ, ⌊τ.re⌋)) Set.univ := by
    intro τ _ τ' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h.1
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hτ : (τ : ℂ) = τ' + n := by
      refine mul_left_cancel₀ h2 ?_
      simp only [Complex.ofReal_one, div_one] at hn
      rw [hn]
      ring
    have twisted_real_part_cosine_bound : τ.re = τ'.re + n := by simpa using congrArg Complex.re hτ
    have form_nonneg_of_mem : n = 0 := by
      have h3 := h.2
      rw [twisted_real_part_cosine_bound, Int.floor_add_intCast] at h3
      omega
    ext
    simp [hτ, form_nonneg_of_mem]
  refine ((hs.prod (Set.countable_univ : (Set.univ : Set ℤ).Countable)).preimage_of_injOn
    (hinj.mono (Set.subset_univ _))).mono fun τ hτ ↦ ?_
  exact ⟨hτ, trivial⟩

theorem represents_analytic_function_of_has_sum {β : ℕ → ℤ} {f : ℂ → ℂ}
    (h : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (β n : ℂ) * q ^ n) (f q)) :
    represents_analytic_function ((PowerSeries.mk β).map (Int.castRingHom ℂ)) f :=
  represents_analytic_of_eventually_has_sum (by filter_upwards [h] with q hq; simpa using hq)

theorem modular_relation_q_expansion (h_mem_2304 : modular_relation_vanishing) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (dedekind_valuation : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (double_le_scaled_pow : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (h_loc_13516 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ) (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (m D : ℕ) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (c : Fin m × Fin (D + 1) → ℤ) (hc : c ≠ 0) :
    ∑ x, c x • (PowerSeries.mk b ^ (x.1 : ℕ) * PowerSeries.mk (b' 0) ^ (x.2 : ℕ) *
      PowerSeries.mk (b' 1) ^ (D - x.2)) ≠ 0 := by
  intro house_zero_2
  have h_loc_5077 : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      dedekind_valuation i q (mem_ball_zero_iff.mp hq)
  set Φ : ℂ → ℂ := fun q ↦ ∑ x : Fin m × Fin (D + 1),
    (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)) with hΦ
  have h_loc_14809 : represents_analytic_function 0 Φ := by
    have h := represents_analytic_function.pol_100 Finset.univ
      (fun x ↦ c x • ((PowerSeries.mk b).map (Int.castRingHom ℂ) ^ (x.1 : ℕ) *
        (PowerSeries.mk (b' 0)).map (Int.castRingHom ℂ) ^ (x.2 : ℕ) *
          (PowerSeries.mk (b' 1)).map (Int.castRingHom ℂ) ^ (D - x.2)))
      (fun x q ↦ (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)))
      fun x _ ↦
      ((((represents_analytic_function_of_has_sum hb).pow (x.1 : ℕ)).mul
        ((represents_analytic_function_of_has_sum (h_loc_5077 0)).pow (x.2 : ℕ))).mul
          ((represents_analytic_function_of_has_sum (h_loc_5077 1)).pow (D - x.2))).point_condition_zsmul (c x)
    have h0 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) house_zero_2
    simp only [map_sum, map_zsmul, map_mul, map_pow, map_zero] at h0
    rw [h0] at h
    exact h
  have h_loc_5540 : MeromorphicOn Φ (Metric.ball 0 1) := by
    have h_loc_6669 : ∀ i, MeromorphicOn (U i) (Metric.ball 0 1) := fun i ↦
      (analytic_on_ball_of_has_sum 1 _ _ (dedekind_valuation i)).meromorphicOn
    intro q hq
    exact MeromorphicAt.fun_sum fun x _ ↦ (MeromorphicAt.const _ q).mul
      ((((hu q hq).pow _).mul ((h_loc_6669 0 q hq).pow _)).mul ((h_loc_6669 1 q hq).pow _))
  have int_109 := countable_nonzero_of_meromorphic_germ_zero Φ h_loc_5540
    (h_loc_14809.eventually_zero_of_represents_zero.filter_mono nhdsWithin_le_nhds)
  set P : Fin m → ℍ → ℂ := fun i τ ↦ ∑ k : Fin (D + 1), (c (i, k) : ℂ) *
    U 0 (Function.Periodic.qParam 1 τ) ^ (k : ℕ) * U 1 (Function.Periodic.qParam 1 τ) ^ (D - k)
    with hP
  have h_loc_16955 : ∀ i, ∀ (σ : SL(2, ℤ)) (τ : ℍ), P i (σ • τ) =
      ((σ 1 0 : ℤ) * (τ : ℂ) + (σ 1 1 : ℤ)) ^ (12 * D) * P i τ := by
    intro i σ τ
    simp only [hP, double_le_scaled_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) + (D - k) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.is_lt)
    have hj : ∀ j : ℂ, j ^ (12 * D) = j ^ (12 * (k : ℕ)) * j ^ (12 * (D - k)) := fun j ↦ by
      rw [← pow_add, ← mul_add, hk]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hj]
    ring
  have hsub : {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0} ⊆
      {τ : ℍ | Function.Periodic.qParam 1 τ ∈ {q : ℂ | ‖q‖ < 1 ∧ Φ q ≠ 0}} := by
    intro τ hτ
    refine ⟨Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using τ.im_pos), ?_⟩
    have heq : ∑ i, P i τ * w τ ^ (i : ℕ) = Φ (Function.Periodic.qParam 1 τ) := by
      simp only [hP, hΦ, hw, Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    exact heq ▸ hτ
  have h_linIndep_45 := h_mem_2304 w m (12 * D) γ P h_loc_16955 hinj ((countable_preimage_q_param int_109).mono hsub)
  obtain ⟨⟨i₀, k₀⟩, hx⟩ := Function.ne_iff.mp hc
  have hc' : (fun k : Fin (D + 1) ↦ (c (i₀, k) : ℂ)) ≠ 0 := fun h ↦
    hx (by simpa using congrFun h k₀)
  refine h_linIndep_45 ((countable_preimage_q_param (h_loc_13516 D _ hc')).mono fun τ hτ ↦ ?_)
  exact ⟨Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using τ.im_pos), hτ i₀⟩


theorem modular_matrix_denominator (M : ℕ) (τ : ℍ) :
    (((modular_matrix_2 M) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((modular_matrix_2 M) 1 1 : ℤ) : ℂ) =
      (M : ℂ) * τ + 1 := by
  simp [modular_matrix_2]

theorem meromorphic_fourier_family_estimate (h_loc_22808 : meromorphic_weierstrass_condition) (h_loc_6248 : meromorphic_weierstrass_condition_3)
    (h_mem_2304 : modular_relation_vanishing) (C : ℝ) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (dedekind_valuation : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (double_le_scaled_pow : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (h_loc_369 : ∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖U i q‖ ≤ C / Y ^ 12)
    (h_loc_13516 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (M : ℕ) (hM : 1 ≤ M) (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ)
    (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (hinv : ∀ τ : ℍ, w (modular_matrix_2 M • τ) = w τ) (m : ℕ) (hm : 1 ≤ m) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (B : Polynomial ℂ) (A : ℂ → ℂ) (hB0 : B.eval 0 = 1)
    (hA : AnalyticOnNhd ℂ A (Metric.closedBall 0 (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))))))
    (hAB : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → B.eval q ≠ 0 →
      A q = B.eval q * u q)
    (Y : ℝ) (h_mem_1528 : 1 / (8 * (M : ℝ) ^ 2) ≤ Y) (h_le_6454 : Y ≤ 1 / (4 * (M : ℝ) ^ 2))
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀) (hK : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖B.eval (Function.Periodic.qParam 1 τ)‖ ≤
        K₀ * ‖B.eval (Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ))‖)
    (complex_transform_relation matrix_action_bound : ℝ) (hSA : 1 ≤ complex_transform_relation) (hSB : 1 ≤ matrix_action_bound)
    (h_le_13 : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖A q‖ ≤ complex_transform_relation)
    (hBS : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖B.eval q‖ ≤ matrix_action_bound)
    (D : ℕ) (hD : 1 ≤ D) :
    2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      (log 3 + 2 * log m + 2 * log (complex_transform_relation ^ m * matrix_action_bound ^ m) + 2 * Y * (m * log K₀)) +
        D * (2 * log (max C 1 / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + 2 * log (D + 1) := by
  set C₁ := max C 1 with hC₁
  have h_le_5999 : 1 ≤ C₁ := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1
  have h_lt_1171 : 0 < Y := lt_of_lt_of_le (by positivity) h_mem_1528
  have h_loc_20480 : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h_le_6454
    linarith
  have h_lt_904 : Y ≤ 1 / 4 := by nlinarith
  have h_le_3625 : Y ≤ 1 := by linarith
  have h_lt_125 : 0 < (M : ℝ) * Y := by positivity
  have h_loc_20748 : (M : ℝ) * Y ≤ 1 := by nlinarith
  set r₀ := exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) with hr₀
  set r := exp (-2 * π * Y) with hr
  have h_loc_24420 : 0 < r := exp_pos _
  have h_le_3874 : r ≤ r₀ := exp_le_exp.mpr (by nlinarith [pi_pos])
  have h_le_1400 : r₀ < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc r₀ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  have hr1 : r ≤ 1 := h_le_3874.trans h_le_1400.le
  have h_le_2209 : 1 ≤ m * (D + 1) / 2 := (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
  have h_le_495 : 2 * (m * (D + 1) / 2) ≤ m * (D + 1) := Nat.mul_div_le _ 2
  have hcard : Fintype.card (Fin m × Fin (D + 1)) = m * (D + 1) := by simp
  obtain ⟨a, ha⟩ : ∃ a : Fin m × Fin (D + 1) → PowerSeries ℤ,
      a = fun x ↦ PowerSeries.mk b ^ (x.1 : ℕ) *
      PowerSeries.mk (b' 0) ^ (x.2 : ℕ) * PowerSeries.mk (b' 1) ^ (D - x.2) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin m × Fin (D + 1) → ℂ → ℂ, f = fun x q ↦ A q ^ (x.1 : ℕ) *
      B.eval q ^ (m - x.1) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin m × Fin (D + 1) → ℂ → ℂ, g = fun x q ↦ u q ^ (x.1 : ℕ) *
      U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2) := ⟨_, rfl⟩
  have hfg : ∀ x q, ‖q‖ ≤ r₀ → f x q = B.eval q ^ m * g x q := by
    intro x q hq
    have hi : (x.1 : ℕ) < m := x.1.is_lt
    simp only [hf, hg]
    by_cases h_loc_10351 : B.eval q = 0
    · rw [h_loc_10351, zero_pow (by omega), zero_pow (by omega)]
      simp
    · rw [hAB q hq h_loc_10351, mul_pow]
      have ten_101 : B.eval q ^ m = B.eval q ^ (x.1 : ℕ) * B.eval q ^ (m - x.1) := by
        rw [← pow_add, Nat.add_sub_cancel' hi.le]
      rw [ten_101]
      ring
  have h_loc_5077 : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      dedekind_valuation i q (mem_ball_zero_iff.mp hq)
  have h_loc_1653 : ∀ x, represents_analytic_function ((a x).map (Int.castRingHom ℂ)) (g x) := fun x ↦ by
    have h := (((represents_analytic_function_of_has_sum hb).pow (x.1 : ℕ)).mul
      ((represents_analytic_function_of_has_sum (h_loc_5077 0)).pow (x.2 : ℕ))).mul
        ((represents_analytic_function_of_has_sum (h_loc_5077 1)).pow (D - x.2))
    simpa only [ha, hg, map_mul, map_pow] using h
  obtain ⟨pair_indexed_matrix, weight_le⟩ : ∃ pair_indexed_matrix : PowerSeries ℂ, pair_indexed_matrix = (B : PowerSeries ℂ) ^ m := ⟨_, rfl⟩
  have h_loc_391 : PowerSeries.constantCoeff pair_indexed_matrix = 1 := by
    rw [weight_le, map_pow, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, hB0,
      one_pow]
  have h_loc_4467 : Metric.closedBall (0 : ℂ) r₀ ∈ 𝓝 0 := Metric.closedBall_mem_nhds 0 (exp_pos _)
  have h_loc_21286 : ∀ x, represents_analytic_function (pair_indexed_matrix * (a x).map (Int.castRingHom ℂ)) (f x) := fun x ↦ by
    rw [weight_le]
    exact (((polynomial_represents_analytic_function B).pow m).mul (h_loc_1653 x)).congr
      (eventually_of_mem h_loc_4467 fun q hq ↦ (hfg x q (mem_closedBall_zero_iff.mp hq)).symm)
  have h_analytic_47 : ∀ i, AnalyticOnNhd ℂ (U i) (Metric.ball 0 1) := fun i ↦
    analytic_on_ball_of_has_sum 1 _ _ (dedekind_valuation i)
  have h_analytic_41 : ∀ x, AnalyticOnNhd ℂ (f x) (Metric.closedBall 0 r) := fun x q hq ↦ by
    have hq' : ‖q‖ ≤ r := mem_closedBall_zero_iff.mp hq
    have h1 : q ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have h2 : q ∈ Metric.closedBall (0 : ℂ) r₀ := mem_closedBall_zero_iff.mpr (hq'.trans h_le_3874)
    rw [hf]
    exact ((((hA q h2).pow _).mul ((B.differentiable.analyticAt q).pow _)).mul
      ((h_analytic_47 0 q h1).pow _)).mul ((h_analytic_47 1 q h1).pow _)
  set h_loc_18180 := complex_transform_relation ^ m * matrix_action_bound ^ m * (C₁ / Y ^ 12) ^ D with h_arg_10098
  have h_loc_13304 : 1 ≤ C₁ / Y ^ 12 :=
    (one_le_div (pow_pos h_lt_1171 12)).mpr ((pow_le_one₀ h_lt_1171.le h_le_3625).trans h_le_5999)
  have h_le_4567 : 1 ≤ h_loc_18180 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hSA)
      (one_le_pow₀ hSB)) (one_le_pow₀ h_loc_13304)
  have bracket_cartan_lowering : ∀ x q, ‖q‖ ≤ r → ‖f x q‖ ≤ h_loc_18180 := by
    intro x q hq
    have tan_101 : ‖q‖ ≤ r₀ := hq.trans h_le_3874
    have hU : ∀ i, ‖U i q‖ ≤ C₁ / Y ^ 12 := fun i ↦
      (h_loc_369 i Y h_lt_1171 h_le_3625 q hq).trans (by gcongr; exact le_max_left _ _)
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have h1 : ‖A q‖ ^ (x.1 : ℕ) ≤ complex_transform_relation ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (h_le_13 q tan_101) _).trans
        (pow_le_pow_right₀ hSA x.1.is_lt.le)
    have h2 : ‖B.eval q‖ ^ (m - x.1) ≤ matrix_action_bound ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (hBS q tan_101) _).trans
        (pow_le_pow_right₀ hSB (Nat.sub_le _ _))
    have h3 : ‖U 0 q‖ ^ (x.2 : ℕ) ≤ (C₁ / Y ^ 12) ^ (x.2 : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 0) _
    have h4 : ‖U 1 q‖ ^ (D - x.2) ≤ (C₁ / Y ^ 12) ^ (D - x.2) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 1) _
    calc ‖f x q‖ = ‖A q‖ ^ (x.1 : ℕ) * ‖B.eval q‖ ^ (m - x.1) * ‖U 0 q‖ ^ (x.2 : ℕ) *
          ‖U 1 q‖ ^ (D - x.2) := by simp [hf, norm_pow]
      _ ≤ complex_transform_relation ^ m * matrix_action_bound ^ m * (C₁ / Y ^ 12) ^ (x.2 : ℕ) * (C₁ / Y ^ 12) ^ (D - x.2) := by
          gcongr
      _ = h_loc_18180 := by rw [h_arg_10098, mul_assoc (complex_transform_relation ^ m * matrix_action_bound ^ m), ← pow_add, hk]
  set e₀ := m * (D + 1) / 2 with he₀
  set S := h_loc_18180 / r ^ e₀ with hS
  have h_le_534 : r ^ e₀ ≤ 1 := pow_le_one₀ h_loc_24420.le hr1
  have hS1 : 1 ≤ S := by
    rw [hS, le_div_iff₀ (pow_pos h_loc_24420 _)]
    nlinarith
  have h_loc_16179 : ∀ x, ∀ j < e₀,
      ‖PowerSeries.coeff j (pair_indexed_matrix * (a x).map (Int.castRingHom ℂ))‖ ≤ S := by
    intro x j hj
    refine (power_series_coeff_bound_of_analytic r h_loc_18180 h_loc_24420 (f x) _ (h_analytic_41 x) (bracket_cartan_lowering x)
      (h_loc_21286 x).power_series_radius_estimate j).trans ?_
    exact div_le_div_of_nonneg_left (by linarith) (pow_pos h_loc_24420 _)
      (pow_le_pow_of_le_one h_loc_24420.le hr1 hj.le)
  obtain ⟨c, hc0, hcb, h_le_1258⟩ := h_loc_6248 (Fin m × Fin (D + 1)) e₀ S a pair_indexed_matrix h_le_2209
    (by rw [hcard]; exact h_le_495) hS1 h_loc_391 h_loc_16179
  have hane : (∑ x, c x • a x) ≠ 0 := by
    rw [ha]
    exact modular_relation_q_expansion h_mem_2304 U b' dedekind_valuation double_le_scaled_pow h_loc_13516 w u b hu hw hb m D γ hinj c hc0
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun q ↦ ∑ x, (c x : ℂ) * f x q := ⟨_, rfl⟩
  have h_loc_17857 : represents_analytic_function (pair_indexed_matrix * (∑ x, c x • a x).map (Int.castRingHom ℂ)) F := by
    have h := represents_analytic_function.pol_100 Finset.univ (fun x ↦ c x • (pair_indexed_matrix * (a x).map (Int.castRingHom ℂ)))
      (fun x q ↦ (c x : ℂ) * f x q) fun x _ ↦ (h_loc_21286 x).point_condition_zsmul (c x)
    have heq : pair_indexed_matrix * (∑ x, c x • a x).map (Int.castRingHom ℂ) =
        ∑ x, c x • (pair_indexed_matrix * (a x).map (Int.castRingHom ℂ)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_zsmul, mul_smul_comm]
    rw [heq, hF]
    exact h
  have h_mem_281 : AnalyticOnNhd ℂ F (Metric.closedBall 0 r) := fun q hq ↦ by
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun x _ ↦ analyticAt_const.mul (h_analytic_41 x q hq)
  obtain ⟨e, G, he, h_mem_309, hne_106, hFG⟩ := power_series_leading_term_estimate r h_loc_24420 F pair_indexed_matrix _ e₀ h_mem_281 h_loc_391
    hane h_le_1258 h_loc_17857.power_series_radius_estimate
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, Φ = fun q ↦ ∑ x, (c x : ℂ) * g x q := ⟨_, rfl⟩
  have h_loc_15775 : ∀ q, ‖q‖ ≤ r₀ → F q = B.eval q ^ m * Φ q := by
    intro q hq
    simp only [hF, hΦ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hfg x q hq]; ring
  have h_loc_26 : ∀ τ : ℍ, Φ (Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ)) =
      ((M : ℂ) * τ + 1) ^ (12 * D) * Φ (Function.Periodic.qParam 1 τ) := by
    intro τ
    have hu' : u (Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ)) =
        u (Function.Periodic.qParam 1 τ) := by
      rw [← hw, ← hw]
      exact hinv τ
    have hU' : ∀ i, U i (Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ)) =
        ((M : ℂ) * τ + 1) ^ 12 * U i (Function.Periodic.qParam 1 τ) := fun i ↦ by
      rw [double_le_scaled_pow i (modular_matrix_2 M) τ, modular_matrix_denominator]
    simp only [hΦ, hg, hu', hU', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have hj : ∀ j : ℂ, j ^ (12 * D) = j ^ (12 * (x.2 : ℕ)) * j ^ (12 * (D - x.2)) := fun j ↦ by
      rw [← pow_add, ← mul_add, hk]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hj]
    ring
  have h_loc_14150 : ∀ τ : ℍ, τ.im = Y → ‖Function.Periodic.qParam 1 τ‖ ≤ r₀ := fun τ hτ ↦ by
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, hτ, div_one]
    exact h_le_3874
  have h_loc_8637 : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ)‖ ≤ r₀ := fun τ hτ hx ↦ by
    have has_fderiv_at_im_of_has_deriv_at := modular_shear_im_lower_bound M hM τ (hτ ▸ hx)
    rw [hτ] at has_fderiv_at_im_of_has_deriv_at
    have hle : 1 / (8 * (M : ℝ) ^ 2) ≤ (modular_matrix_2 M • τ : ℍ).im :=
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans has_fderiv_at_im_of_has_deriv_at
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, div_one, hr₀]
    exact exp_le_exp.mpr (by nlinarith [pi_pos])
  set K := K₀ ^ m / ((M : ℝ) * Y) ^ (12 * D) with h_loc_10744
  have hK1 : 1 ≤ K := by
    rw [h_loc_10744, le_div_iff₀ (pow_pos h_lt_125 _), one_mul]
    exact (pow_le_one₀ h_lt_125.le h_loc_20748).trans (one_le_pow₀ hK₀)
  have h_exists_154 : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ))‖ := by
    intro τ hτ hx
    rw [← hFG, ← hFG, h_loc_15775 _ (h_loc_14150 τ hτ), h_loc_15775 _ (h_loc_8637 τ hτ hx), h_loc_26 τ, norm_mul, norm_mul,
      norm_mul, norm_pow, norm_pow, norm_pow]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK τ hτ hx) m
    have h2 : ((M : ℝ) * Y) ^ (12 * D) ≤ ‖(M : ℂ) * τ + 1‖ ^ (12 * D) :=
      pow_le_pow_left₀ h_lt_125.le (hτ ▸ im_le_norm_modular_denom M τ) _
    have hX : 0 < ((M : ℝ) * Y) ^ (12 * D) := pow_pos h_lt_125 _
    calc ‖B.eval (Function.Periodic.qParam 1 τ)‖ ^ m * ‖Φ (Function.Periodic.qParam 1 τ)‖
        ≤ (K₀ * ‖B.eval (Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ))‖) ^ m *
            ‖Φ (Function.Periodic.qParam 1 τ)‖ := by gcongr
      _ = K * (‖B.eval (Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ))‖ ^ m *
            (((M : ℝ) * Y) ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          rw [h_loc_10744, mul_pow, div_mul_eq_mul_div, eq_div_iff hX.ne']
          ring
      _ ≤ K * (‖B.eval (Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ))‖ ^ m *
            (‖(M : ℂ) * τ + 1‖ ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          gcongr
  have h_lt_1189 : 0 < S := lt_of_lt_of_le one_pos hS1
  have form_nonneg_of_mem : (0 : ℝ) < m * (D + 1) := by positivity
  set SmoothHypersurfaces_1 := ((m : ℝ) * (D + 1)) * (3 * ((m : ℝ) * (D + 1)) * S) * h_loc_18180 with h_mem_130
  have hbound : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖q ^ e * G q‖ ≤ SmoothHypersurfaces_1 := by
    intro q hq
    rw [← hFG, hF]
    calc ‖∑ x, (c x : ℂ) * f x q‖ ≤ ∑ x, ‖(c x : ℂ) * f x q‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Fin m × Fin (D + 1), 3 * ((m : ℝ) * (D + 1)) * S * h_loc_18180 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [norm_mul]
        have hcx : ‖(c x : ℂ)‖ ≤ 3 * ((m : ℝ) * (D + 1)) * S := by
          have h := hcb x
          rw [hcard] at h
          simpa [Complex.norm_intCast] using h
        exact mul_le_mul hcx (bracket_cartan_lowering x q hq) (norm_nonneg _) (by positivity)
      _ = SmoothHypersurfaces_1 := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, h_mem_130]
        push_cast
        ring
  have h_loc_25179 := h_loc_22808 M e Y SmoothHypersurfaces_1 K G hM h_lt_1171 h_le_6454 hK1 h_mem_309 hne_106 hbound h_exists_154
  have h_loc_19016 : 0 ≤ 1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y := by
    have h4 : 4 * Y ≤ 1 / (M : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h5 : 2 * Y ^ 2 ≤ 2 * Y * (1 / 4) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_lt_904 h_lt_1171.le) (by norm_num)
    linarith
  have lie_bracket_eq_zero_of_ne : (e₀ : ℝ) ≤ e := by exact_mod_cast he
  have hLHS : 2 * π * (e₀ : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) ≤
      2 * π * (e : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) := by
    gcongr
  have h_lt_407 : 0 < h_loc_18180 := lt_of_lt_of_le one_pos h_le_4567
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D + 1 := by positivity
  have h_le_4945 : log ((m : ℝ) * (D + 1)) = log m + log (D + 1) := Real.log_mul hm0.ne' hD0.ne'
  have h_loc_7613 : log h_loc_18180 = log (complex_transform_relation ^ m * matrix_action_bound ^ m) + D * log (C₁ / Y ^ 12) := by
    rw [h_arg_10098, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_le_6265 : log S = log h_loc_18180 + e₀ * (2 * π * Y) := by
    rw [hS, Real.log_div h_lt_407.ne' (pow_pos h_loc_24420 _).ne', Real.log_pow, hr, Real.log_exp]
    ring
  have h_loc_10863 : log SmoothHypersurfaces_1 = log 3 + 2 * (log m + log (D + 1)) + 2 * log (complex_transform_relation ^ m * matrix_action_bound ^ m) +
      2 * (D * log (C₁ / Y ^ 12)) + e₀ * (2 * π * Y) := by
    rw [h_mem_130, Real.log_mul (by positivity) h_lt_407.ne', Real.log_mul form_nonneg_of_mem.ne' (by positivity),
      Real.log_mul (by positivity) h_lt_1189.ne', Real.log_mul (by norm_num) form_nonneg_of_mem.ne', h_le_4945, h_le_6265,
      h_loc_7613]
    ring
  have h_loc_23058 : log K = m * log K₀ + 12 * D * log (1 / (M * Y)) := by
    rw [h_loc_10744, Real.log_div (by positivity) (pow_pos h_lt_125 _).ne', Real.log_pow, Real.log_pow,
      one_div, Real.log_inv]
    push_cast
    ring
  rw [h_loc_10863, h_loc_23058] at h_loc_25179
  linarith

end meromorphic_reduction_1

theorem meromorphic_reduction_holds : meromorphic_reduction_1 := by
  intro h_loc_22808 h_loc_6248 hLP h_le_822 h_mem_2304
  obtain ⟨C, U, b', dedekind_valuation, double_le_scaled_pow, h_loc_369, h_loc_13516⟩ := hLP
  obtain ⟨C', hC'⟩ := exists_uniform_parameter_bound_1 (max C 1)
  refine ⟨C', fun M w hM hw hinv m γ hinj ↦ ?_⟩
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have h_le_6454 : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have h_le_7617 : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log (max C 1 / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le h_le_6454).trans (le_max_right _ _)))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr h_le_7617)
    refine hC' M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact meromorphic_reduction_1.analytic_on_ball_of_has_sum ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have h_le_1400 : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := h_le_822 u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 h_le_1400
  obtain ⟨Y, h_mem_1528, h_le_6454, h_loc_22259⟩ := exists_q_polynomial_nonvanishing M hM B hB0
  have h_lt_1171 : 0 < Y := lt_of_lt_of_le (by positivity) h_mem_1528
  obtain ⟨K₀, hK₀, hK⟩ := exists_uniform_horizontal_bound M hM Y h_lt_1171 B
    fun τ hτ ↦ (h_loc_22259 τ hτ).2
  obtain ⟨complex_transform_relation, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨matrix_action_bound, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine hC' M m Y (log 3 + 2 * log m + 2 * log (max complex_transform_relation 1 ^ m * max matrix_action_bound 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM h_mem_1528 h_le_6454 fun D hD ↦ ?_
  exact meromorphic_reduction_1.meromorphic_fourier_family_estimate h_loc_22808 h_loc_6248 h_mem_2304 C U b' dedekind_valuation double_le_scaled_pow h_loc_369 h_loc_13516 M hM w u b hu hwu hb
    hinv m hm γ hinj B A hB0 hA hAB Y h_mem_1528 h_le_6454 K₀ hK₀ hK (max complex_transform_relation 1) (max matrix_action_bound 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD

end Corollaries_1
