import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_elimination_base_hypothesis.AnalyticTaylorSeries

open w_arith.Hyperbolic_1

variable {N n : ℕ}

private def continuous_pairing_functional (l : Space_1 N) : Space_1 N →L[ℂ] ℂ := ∑ i, l i • ContinuousLinearMap.proj i

private lemma continuous_pairing_eq_dot_product (l w : Space_1 N) : continuous_pairing_functional l w = l ⬝ᵥ w := by
  simp [continuous_pairing_functional, dotProduct]

private lemma fderiv_polynomial_eval_1 (P : MvPolynomial (Fin N) ℂ) (y : Space_1 N) :
    HasFDerivAt (fun x : Space_1 N => MvPolynomial.eval x P) (continuous_pairing_functional (prime_factors_at_chart P y)) y := by
  induction P using MvPolynomial.induction_on generalizing y with
  | C a =>
    have : continuous_pairing_functional (prime_factors_at_chart (MvPolynomial.C a) y) = 0 := by
      ext w; simp [continuous_pairing_eq_dot_product, prime_factors_at_chart, dotProduct]
    simpa [this] using hasFDerivAt_const a y
  | add p q hp hq =>
    convert (hp y).add (hq y) using 1
    · funext x; simp
    · ext w; simp [continuous_pairing_eq_dot_product, prime_factors_at_chart, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : HasFDerivAt (fun x : Space_1 N => x i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y :=
      hasFDerivAt_apply i y
    convert (hp y).mul h2 using 1
    · funext x; simp
    · ext w
      simp [continuous_pairing_eq_dot_product, prime_factors_at_chart, dotProduct, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring

private lemma deriv_mem_homogeneous_opposite {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (C : Cone N n)
    {f : G → Space_1 N} {f' : G →L[ℂ] Space_1 N} {w : G} (hf : HasFDerivAt f f' w)
    (h_mem_1423 : ∀ᶠ w' in 𝓝 w, f w' ∈ C.homogeneous_system_of_integral_extension) (e : G) : C.HomogeneousOppositeMap (f w) (f' e) := by
  intro j
  have h1 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j))
      ((continuous_pairing_functional (prime_factors_at_chart (C.eqn j) (f w))).comp f') w := (fderiv_polynomial_eval_1 _ _).comp w hf
  have h0 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j)) (0 : G →L[ℂ] ℂ) w := by
    apply (hasFDerivAt_const (0 : ℂ) w).congr_of_eventuallyEq
    filter_upwards [h_mem_1423] with w' hw' using hw'.2 j
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h0)
  simpa [continuous_pairing_eq_dot_product] using this

private lemma dot_deriv_eq_of_affine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : G → Space_1 N} {f' : G →L[ℂ] Space_1 N} {w : G} (hf : HasFDerivAt f f' w) (l : Space_1 N)
    (μ : G →L[ℂ] ℂ) (k : ℂ) (h : ∀ᶠ w' in 𝓝 w, l ⬝ᵥ f w' = μ w' + k) (e : G) : l ⬝ᵥ f' e = μ e := by
  have h1 : HasFDerivAt (fun w' => l ⬝ᵥ f w') ((continuous_pairing_functional l).comp f') w := by
    convert (continuous_pairing_functional l).hasFDerivAt.comp w hf using 1
    funext w'; simp [continuous_pairing_eq_dot_product]
  have h2 : HasFDerivAt (fun w' => l ⬝ᵥ f w') μ w :=
    (μ.hasFDerivAt.add_const k).congr_of_eventuallyEq h
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h2)
  simpa [continuous_pairing_eq_dot_product] using this

private lemma lifted_field_basis_smul (intermediate_field_matrix_2 : analytic_section_differentiability_condition) (C : Cone N n) {p : Space_1 N} {D : Fin (n + 1) → Space_1 N}
    (h : C.IntegralDifferentialBasis p D) {c : ℂ} (hc : c ≠ 0) : C.IntegralDifferentialBasis (c • p) (c • D) := by
  obtain ⟨hp, htan, hli⟩ := h
  have hs := ((intermediate_field_matrix_2 N n C).2.2 p hp).1 c hc
  refine ⟨hs.1, fun a => ?_, ?_⟩
  · intro j
    have := hs.2 (D a) (htan a) j
    simp [dotProduct_smul, this]
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg b
    have := hli (fun b => g b * c) (by simpa [mul_smul] using hg) b
    exact (mul_eq_zero.mp this).resolve_right hc

private lemma norm_dot_product_le_1 (l w : Space_1 N) : ‖l ⬝ᵥ w‖ ≤ N * ‖l‖ * ‖w‖ := by
  calc ‖l ⬝ᵥ w‖ ≤ ∑ i, ‖l i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖l‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm l i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = N * ‖l‖ * ‖w‖ := by simp [mul_assoc]

private lemma analytic_at_dot_product {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {f g : G → Space_1 N}
    {x : G} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun p => f p ⬝ᵥ g p) x := by
  have e : (fun p => f p ⬝ᵥ g p) = ∑ i : Fin N, fun p => f p i * g p i := by
    funext p; simp [dotProduct]
  rw [e]
  refine Finset.analyticAt_sum (𝕜 := ℂ) _ fun i _ => ?_
  have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt
  exact ((hp _).comp hf).mul ((hp _).comp hg)

private def coordinate_extension_linear_map : Space_1 n →L[ℂ] Space_1 (n + 1) :=
  ContinuousLinearMap.pi fun a => Fin.cases (motive := fun _ => Space_1 n →L[ℂ] ℂ) 0
    (fun j => ContinuousLinearMap.proj j) a

private lemma coordinate_extension_zero (w : Space_1 n) : coordinate_extension_linear_map w 0 = 0 := by simp [coordinate_extension_linear_map]

private lemma coordinate_extension_succ (w : Space_1 n) (j : Fin n) : coordinate_extension_linear_map w j.succ = w j := by simp [coordinate_extension_linear_map]

private lemma norm_coordinate_extension_le (w : Space_1 n) : ‖coordinate_extension_linear_map w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun a => ?_
  cases a using Fin.cases with
  | zero => simp [coordinate_extension_zero]
  | succ j => rw [coordinate_extension_succ]; exact norm_le_pi_norm w j

private lemma differentiable_coordinate_family {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) → Space_1 N} {y : Space_1 N} {L : Fin (n + 1) → Space_1 N}
    (ι : G →L[ℂ] Space_1 (n + 1)) {w : G} (hE : DifferentiableAt ℂ E (y, L, ι w)) :
    HasFDerivAt (fun w' => E (y, L, ι w'))
      ((fderiv ℂ E (y, L, ι w)).comp ((0 : G →L[ℂ] Space_1 N).prod ((0 : G →L[ℂ] (Fin (n + 1) → Space_1 N)).prod ι)))
      w :=
  hE.hasFDerivAt.comp w (HasFDerivAt.prodMk (hasFDerivAt_const y w)
    (HasFDerivAt.prodMk (hasFDerivAt_const L w) ι.hasFDerivAt))

private lemma analytic_cone_restriction (C : Cone N n) {h_cont_107 : ℝ}
    {E : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) → Space_1 N} {y : Space_1 N} {L : Fin (n + 1) → Space_1 N}
    (hE : ∀ v ∈ closedBall (0 : Space_1 (n + 1)) h_cont_107, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.homogeneous_system_of_integral_extension ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a)
    {v : Space_1 (n + 1)} (wed_100 : v ∈ ball (0 : Space_1 (n + 1)) h_cont_107) :
    C.IntegralDifferentialBasis (E (y, L, v)) (fun a => fderiv ℂ E (y, L, v) (0, 0, Pi.single a 1)) := by
  have hd := differentiable_coordinate_family (G := Space_1 (n + 1)) (ContinuousLinearMap.id ℂ _)
    (hE v (ball_subset_closedBall wed_100)).1.differentiableAt
  have h_loc_19040 : ∀ᶠ v' in 𝓝 v, v' ∈ closedBall (0 : Space_1 (n + 1)) h_cont_107 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds wed_100) ball_subset_closedBall
  have h_loc_16134 : ∀ a b, L a ⬝ᵥ fderiv ℂ E (y, L, v) (0, 0, Pi.single b 1) = if a = b then 1 else 0 := by
    intro a b
    have := dot_deriv_eq_of_affine hd (L a) (ContinuousLinearMap.proj a) (L a ⬝ᵥ y)
      (h_loc_19040.mono fun v' hv' => by
        have := (hE v' hv').2.2 a
        rw [dotProduct_sub] at this
        simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply]
        linear_combination this) (Pi.single b 1)
    simpa [Pi.single_apply] using this
  refine ⟨(hE v (ball_subset_closedBall wed_100)).2.1, fun a => ?_, ?_⟩
  · have := deriv_mem_homogeneous_opposite C hd (h_loc_19040.mono fun v' hv' => (hE v' hv').2.1) (Pi.single a 1)
    simpa using this
  · rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := congrArg (continuous_pairing_functional (L a)) hg
    simpa [map_sum, continuous_pairing_eq_dot_product, h_loc_16134] using this

theorem exists_smooth_family_extension (intermediate_field_matrix_2 : analytic_section_differentiability_condition) (h_le_3895 : AnalyticLocalSection) (C : Cone N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ∀ (X : ℂ → Space_1 N) B L (V : ℂ → Space_1 N) Y, C.analytic_frame_condition T X B L → analytic_growth_bound T V →
      C.SmoothHomogeneousFamily ρ T X V Y → ∃ F : ℂ → ℂ → Fin (n + 1) → Space_1 N, ∀ t ∈ ball (0 : ℂ) ρ₁,
        (∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) ∧
          C.IntegralDifferentialBasis (Y t z) (F t z)) ∧ F t 0 = F 0 0 := by
  obtain ⟨h_cont_107, h_loc_19504, E, hE⟩ := h_le_3895 N n C (T + N * T + 1)
  set K : ℝ := (N + 1) * (|T| + 1) * ((|T| + 1) * (1 + ρ + ρ ^ 2)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min ρ (min (1 / (2 * K)) (h_cont_107 / (4 * K))), by positivity, min_le_left _ _, ?_⟩
  intro X B L V Y hX hV hY
  set ρ₁ := min ρ (min (1 / (2 * K)) (h_cont_107 / (4 * K))) with h_le_7006
  have h_lt_351 : 0 < ρ₁ := by positivity
  have hsub : ball (0 : ℂ) ρ₁ ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  obtain ⟨hfr, h_le_6741, h_loc_7283, h_ne_zero_1086⟩ := hX
  obtain ⟨h_mem_543, W, R, hW, hR⟩ := hY
  have hT : 0 ≤ T := le_trans (norm_nonneg _) (hV.2.1 0 (mem_closedBall_self zero_le_one))
  have h_loc_17465 : (0 : ℝ) ≤ N * T := mul_nonneg (Nat.cast_nonneg _) hT
  have h_loc_16134 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, L z a ⬝ᵥ X z = if a = 0 then 1 else 0 := by
    intro z hz a
    simpa using (hfr z hz).2 a 0
  have h_le_3234 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, ‖L z a‖ ≤ T := fun z hz a =>
    le_trans (norm_le_pi_norm (L z) a) (h_ne_zero_1086.2.1 z hz)
  have h_le_3967 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ N * T * ‖X z‖ := by
    intro z hz
    have h1 := norm_dot_product_le_1 (L z 0) (X z)
    rw [h_loc_16134 z hz 0] at h1
    simp only [↓reduceIte, norm_one] at h1
    calc (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := h1
      _ ≤ N * T * ‖X z‖ := by gcongr; exact h_le_3234 z hz 0
  have h_loc_84 : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, L z, 0) = X z ∧ ∀ v ∈ closedBall (0 : Space_1 (n + 1)) h_cont_107,
      AnalyticAt ℂ E (X z, L z, v) ∧ E (X z, L z, v) ∈ C.homogeneous_system_of_integral_extension ∧ ∀ a, L z a ⬝ᵥ (E (X z, L z, v) - X z) = v a := by
    intro z hz
    have h_loc_21766 : ‖X z‖ ≤ T := h_le_6741.2.1 z hz
    refine hE (X z) (Fin.cons (X z) (B z)) (L z) (hfr z hz).1 (by linarith)
      (by nlinarith [norm_nonneg (X z), h_le_3967 z hz]) ?_ (by linarith [h_ne_zero_1086.2.1 z hz]) (hfr z hz).2
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => ?_
    cases a using Fin.cases with
    | zero => simp only [Fin.cons_zero]; linarith
    | succ j =>
      simp only [Fin.cons_succ]
      linarith [norm_le_pi_norm (B z) j, h_loc_7283.2.1 z hz]
  have hYX : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Y t z - X z‖ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ := by simpa using ht
    rw [(hR t ht).2.1 z hz]
    have e1 : ‖t • V z‖ ≤ ‖t‖ * T := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hV.2.1 z hz) (norm_nonneg _)
    have e2 : ‖t ^ 2 • W z‖ ≤ ‖t‖ ^ 2 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left (hW.2.1 z hz) (by positivity)
    have spe_100 : ‖t ^ 3 • R t z‖ ≤ ‖t‖ ^ 3 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left ((hR t ht).1.2.1 z hz) (by positivity)
    have e : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by abel
    rw [e]
    have h0 := norm_nonneg t
    have h1 : ‖t‖ ^ 2 ≤ ‖t‖ * ρ := by nlinarith
    have hsq : ‖t‖ ^ 2 ≤ ρ ^ 2 := by nlinarith
    have h2 : ‖t‖ ^ 3 ≤ ‖t‖ * ρ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsq h0]
    calc _ ≤ ‖t • V z‖ + ‖t ^ 2 • W z‖ + ‖t ^ 3 • R t z‖ := norm_add₃_le
      _ ≤ ‖t‖ * T + ‖t‖ ^ 2 * T + ‖t‖ ^ 3 * T := by linarith
      _ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hT, mul_le_mul_of_nonneg_right h2 hT]
  obtain ⟨c, hc⟩ : ∃ c : ℂ → ℂ → ℂ, ∀ t z, c t z = L z 0 ⬝ᵥ Y t z := ⟨_, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℂ → Space_1 n, ∀ t z j, u t z j = L z j.succ ⬝ᵥ Y t z / c t z :=
    ⟨fun t z j => L z j.succ ⬝ᵥ Y t z / c t z, fun _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ → Fin (n + 1) → Space_1 N, ∀ t z,
      F t z = c t z • fun a => fderiv ℂ E (X z, L z, coordinate_extension_linear_map (u t z)) (0, 0, Pi.single a 1) :=
    ⟨_, fun _ _ => rfl⟩
  have hlo_168 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      c t z ≠ 0 ∧ coordinate_extension_linear_map (u t z) ∈ ball (0 : Space_1 (n + 1)) h_cont_107 := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ₁ := by simpa using ht
    have h1 : ‖t‖ < 1 / (2 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : ‖t‖ < h_cont_107 / (4 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1 h2
    have h_loc_13903 : ∀ a, ‖L z a ⬝ᵥ (Y t z - X z)‖ ≤ K * ‖t‖ := by
      intro a
      have hq : 0 ≤ 1 + ρ + ρ ^ 2 := by positivity
      have key : (N : ℝ) * T * T ≤ (N + 1) * (T + 1) * (T + 1) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hT, sq_nonneg T]
      calc _ ≤ N * ‖L z a‖ * ‖Y t z - X z‖ := norm_dot_product_le_1 _ _
        _ ≤ N * T * (‖t‖ * (T * (1 + ρ + ρ ^ 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h_le_3234 z hz a) (Nat.cast_nonneg _)) (hYX t (hsub ht) z hz)
            (norm_nonneg _) h_loc_17465
        _ = ‖t‖ * (1 + ρ + ρ ^ 2) * (N * T * T) := by ring
        _ ≤ ‖t‖ * (1 + ρ + ρ ^ 2) * ((N + 1) * (T + 1) * (T + 1)) := by gcongr
        _ = K * ‖t‖ := by rw [hK, abs_of_nonneg hT]; ring
    have commute_adjoin_of_commute_pow : c t z - 1 = L z 0 ⬝ᵥ (Y t z - X z) := by
      rw [hc, dotProduct_sub, h_loc_16134 z hz 0]; simp
    have uniform_point_valuation_bound : (1 : ℝ) / 2 ≤ ‖c t z‖ := by
      have h3 := h_loc_13903 0
      rw [← commute_adjoin_of_commute_pow] at h3
      have h4 := norm_sub_norm_le (1 : ℂ) (c t z)
      rw [norm_sub_rev, norm_one] at h4
      linarith
    have h_loc_1941 : c t z ≠ 0 := by
      intro h; rw [h, norm_zero] at uniform_point_valuation_bound; linarith
    refine ⟨h_loc_1941, ?_⟩
    have valuation_polynomial_data : ‖u t z‖ ≤ 2 * K * ‖t‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      have hj : L z j.succ ⬝ᵥ Y t z = L z j.succ ⬝ᵥ (Y t z - X z) := by
        rw [dotProduct_sub, h_loc_16134 z hz j.succ]; simp [Fin.succ_ne_zero]
      rw [hu, norm_div, div_le_iff₀ (by linarith), hj]
      nlinarith [h_loc_13903 j.succ, mul_le_mul_of_nonneg_left uniform_point_valuation_bound (by positivity : (0 : ℝ) ≤ 2 * K * ‖t‖)]
    rw [mem_ball_zero_iff]
    linarith [norm_coordinate_extension_le (u t z)]
  have blo_104 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2 • E (X p.2, L p.2, coordinate_extension_linear_map (u p.1 p.2))) (t, z) ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) := by
    intro t ht z hz
    obtain ⟨h_loc_1941, wed_100⟩ := hlo_168 t ht z hz
    have h_loc_20638 : AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) := (h_mem_543 t (hsub ht) z hz).1
    have h_loc_14464 : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2) (t, z) := (h_ne_zero_1086.1 z hz).comp analyticAt_snd
    have h_loc_12507 : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (t, z) := (h_le_6741.1 z hz).comp analyticAt_snd
    have h_loc_11844 : ∀ a, AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2 a) (t, z) := fun a =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => Space_1 N) a).analyticAt _).comp h_loc_14464
    have h_loc_24499 : AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2) (t, z) := by
      simp only [hc]; exact analytic_at_dot_product (h_loc_11844 0) h_loc_20638
    have h_le_5357 : AnalyticAt ℂ (fun p : ℂ × ℂ => u p.1 p.2) (t, z) := by
      have e : (fun p : ℂ × ℂ => u p.1 p.2) = fun p j => L p.2 j.succ ⬝ᵥ Y p.1 p.2 / c p.1 p.2 := by
        funext p j; exact hu _ _ _
      rw [e]
      exact AnalyticAt.pi fun j => (analytic_at_dot_product (h_loc_11844 j.succ) h_loc_20638).div h_loc_24499 h_loc_1941
    have hlo_100 : AnalyticAt ℂ (fun p : ℂ × ℂ => (X p.2, L p.2, coordinate_extension_linear_map (u p.1 p.2))) (t, z) :=
      h_loc_12507.prod (h_loc_14464.prod ((coordinate_extension_linear_map.analyticAt _).comp h_le_5357))
    have h_loc_3274 : AnalyticAt ℂ E (X z, L z, coordinate_extension_linear_map (u t z)) := ((h_loc_84 z hz).2 _ (ball_subset_closedBall wed_100)).1
    have h_loc_5482 : AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, L p.2, coordinate_extension_linear_map (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq h_loc_3274 hlo_100 rfl
    have h_ne_zero_248 : AnalyticAt ℂ (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, coordinate_extension_linear_map (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq h_loc_3274.fderiv hlo_100 rfl
    refine ⟨h_loc_24499.smul h_loc_5482, ?_⟩
    have hD : ∀ a, AnalyticAt ℂ
        (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, coordinate_extension_linear_map (u p.1 p.2)) (0, 0, Pi.single a 1)) (t, z) :=
      fun a => ((ContinuousLinearMap.apply ℂ (Space_1 N)
        (((0 : Space_1 N), (0 : Fin (n + 1) → Space_1 N), (Pi.single a 1 : Space_1 (n + 1))))).analyticAt _).comp
          h_ne_zero_248
    have e : (fun p : ℂ × ℂ => F p.1 p.2) = fun p => c p.1 p.2 •
        fun a => fderiv ℂ E (X p.2, L p.2, coordinate_extension_linear_map (u p.1 p.2)) (0, 0, Pi.single a 1) := by
      funext p; exact hF _ _
    rw [e]
    exact h_loc_24499.smul (AnalyticAt.pi hD)
  have local_valuation_transfer_of_variable_family : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ ball (0 : ℂ) ρ₁,
      Y t z = c t z • E (X z, L z, coordinate_extension_linear_map (u t z)) := by
    intro z hz
    have h_mem_121 : X z ∈ C.homogeneous_system_of_integral_extension := (hfr z hz).1.1
    have h_mem_2114 : ∀ w ∈ ball (0 : Space_1 n) h_cont_107, coordinate_extension_linear_map w ∈ closedBall (0 : Space_1 (n + 1)) h_cont_107 := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      rw [mem_closedBall_zero_iff]
      exact (norm_coordinate_extension_le w).trans hw.le
    set χ : Space_1 n → Space_1 N := fun w => E (X z, L z, coordinate_extension_linear_map w) with hχ
    have h_analytic_11 : ∀ w ∈ ball (0 : Space_1 n) h_cont_107, ∀ a,
        L z a ⬝ᵥ χ w = coordinate_extension_linear_map w a + (if a = 0 then 1 else 0) := by
      intro w hw a
      have := ((h_loc_84 z hz).2 _ (h_mem_2114 w hw)).2.2 a
      rw [dotProduct_sub, h_loc_16134 z hz a] at this
      show L z a ⬝ᵥ E (X z, L z, coordinate_extension_linear_map w) = _
      linear_combination this
    have h_loc_9567 : ∀ w ∈ ball (0 : Space_1 n) h_cont_107, HasFDerivAt χ ((fderiv ℂ E (X z, L z, coordinate_extension_linear_map w)).comp
        ((0 : Space_1 n →L[ℂ] Space_1 N).prod ((0 : Space_1 n →L[ℂ] (Fin (n + 1) → Space_1 N)).prod coordinate_extension_linear_map))) w :=
      fun w hw => differentiable_coordinate_family coordinate_extension_linear_map ((h_loc_84 z hz).2 _ (h_mem_2114 w hw)).1.differentiableAt
    have h_loc_21700 : AnalyticAt ℂ χ 0 := by
      have h0 := ((h_loc_84 z hz).2 (coordinate_extension_linear_map 0) (h_mem_2114 0 (mem_ball_self h_loc_19504))).1
      exact AnalyticAt.comp_of_eq h0 (analyticAt_const.prod (analyticAt_const.prod (coordinate_extension_linear_map.analyticAt 0))) rfl
    have h_le_4882 : χ 0 = X z := by
      show E (X z, L z, coordinate_extension_linear_map 0) = X z
      rw [map_zero]; exact (h_loc_84 z hz).1
    have h_loc_9368 : ∀ᶠ w in 𝓝 (0 : Space_1 n), C.IntegralDifferentialBasis (χ w) (first_jet_vectors χ w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self h_loc_19504)] with w hw
      have h_mem_1423 : ∀ᶠ w' in 𝓝 w, χ w' ∈ C.homogeneous_system_of_integral_extension := by
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using ((h_loc_84 z hz).2 _ (h_mem_2114 w' hw')).2.1
      have h_mem_2021 : χ w ∈ C.homogeneous_system_of_integral_extension := h_mem_1423.self_of_nhds
      have hfd := h_loc_9567 w hw
      have h_loc_17015 : ∀ e a, L z a ⬝ᵥ fderiv ℂ χ w e = coordinate_extension_linear_map e a := by
        intro e a
        rw [hfd.fderiv]
        refine dot_deriv_eq_of_affine hfd (L z a) ((ContinuousLinearMap.proj a).comp coordinate_extension_linear_map)
          (if a = 0 then 1 else 0) ?_ e
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
        rw [h_analytic_11 w' hw' a]; rfl
      refine ⟨h_mem_2021, fun b => ?_, ?_⟩
      · cases b using Fin.cases with
        | zero =>
          obtain ⟨V', hV'⟩ := ((intermediate_field_matrix_2 N n C).2.2 _ h_mem_2021).2.1
          simpa [first_jet_vectors] using hV'.2.1 0
        | succ j =>
          simp only [first_jet_vectors, Fin.cons_succ]
          rw [hfd.fderiv]
          exact deriv_mem_homogeneous_opposite C hfd h_mem_1423 (drop_nonpos_of_zero_direction j)
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have key : ∀ a, g 0 * (coordinate_extension_linear_map w a + if a = 0 then 1 else 0) +
            ∑ j : Fin n, g j.succ * coordinate_extension_linear_map (drop_nonpos_of_zero_direction j) a = 0 := by
          intro a
          have := congrArg (continuous_pairing_functional (L z a)) hg
          rw [map_sum, Fin.sum_univ_succ] at this
          simpa [continuous_pairing_eq_dot_product, first_jet_vectors, h_analytic_11 w hw a, h_loc_17015] using this
        have hg0 : g 0 = 0 := by simpa [coordinate_extension_zero] using key 0
        intro b
        cases b using Fin.cases with
        | zero => exact hg0
        | succ k =>
          have := key k.succ
          simpa [coordinate_extension_succ, hg0, drop_nonpos_of_zero_direction, Pi.single_apply, Fin.succ_ne_zero] using this
    have hcov := ((intermediate_field_matrix_2 N n C).2.2 (X z) h_mem_121).2.2.2.2 χ 0 h_loc_21700 h_le_4882 h_loc_9368 (ball (0 : Space_1 n) h_cont_107)
      (isOpen_ball.mem_nhds (mem_ball_self h_loc_19504))
    have h_mem_707 : ∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ (fun t => Y t z) t := fun t ht =>
      AnalyticAt.comp_of_eq (h_mem_543 t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl
    have h_mem_1528 : Y 0 z = X z := by simpa using (hR 0 (mem_ball_self hρ)).2.1 z hz
    have htend : Tendsto (fun t => Y t z) (𝓝 0) (𝓝[C.homogeneous_system_of_integral_extension] (X z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (h_mem_707 0 (mem_ball_self hρ)).continuousAt
        rwa [ContinuousAt, h_mem_1528] at this
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with t ht using (h_mem_543 t ht z hz).2
    have exi_115 : (fun t => Y t z) =ᶠ[𝓝 0] fun t => c t z • E (X z, L z, coordinate_extension_linear_map (u t z)) := by
      filter_upwards [htend.eventually hcov, isOpen_ball.mem_nhds (mem_ball_self hρ)] with t hw ht
      obtain ⟨w, hw, c', h_le_5722⟩ := hw
      have hc' : c t z = c' := by
        rw [hc, h_le_5722, dotProduct_smul, h_analytic_11 w hw 0, coordinate_extension_zero]; simp
      have h_ne_zero_1184 : c' ≠ 0 := by
        rintro rfl
        have := (h_mem_543 t ht z hz).2.1
        rw [h_le_5722, zero_smul] at this
        exact this rfl
      have hu' : u t z = w := by
        funext j
        rw [hu, hc', h_le_5722, dotProduct_smul, h_analytic_11 w hw j.succ, coordinate_extension_succ]
        simp only [Fin.succ_ne_zero, ↓reduceIte, add_zero, smul_eq_mul]
        field_simp
      show Y t z = c t z • E (X z, L z, coordinate_extension_linear_map (u t z))
      rw [hu', hc', h_le_5722]
    intro t ht
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun t ht => h_mem_707 t (hsub ht))
      (fun t ht => AnalyticAt.comp_of_eq (blo_104 t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl)
      (convex_ball 0 ρ₁).isPreconnected (mem_ball_self h_lt_351) exi_115 ht
  have h_mem_714 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = Y 0 0 := fun t ht =>
    ((hR t (hsub ht)).2.2.1).trans ((hR 0 (mem_ball_self hρ)).2.2.1).symm
  refine ⟨F, fun t ht => ⟨fun z hz => ⟨(blo_104 t ht z hz).2, ?_⟩, ?_⟩⟩
  · obtain ⟨h_loc_1941, wed_100⟩ := hlo_168 t ht z hz
    rw [hF, local_valuation_transfer_of_variable_family z hz t ht]
    exact lifted_field_basis_smul intermediate_field_matrix_2 C (analytic_cone_restriction C (h_loc_84 z hz).2 wed_100) h_loc_1941
  · have hc0 : c t 0 = c 0 0 := by rw [hc, hc, h_mem_714 t ht]
    have hu0 : u t 0 = u 0 0 := by funext j; rw [hu, hu, h_mem_714 t ht, hc0]
    rw [hF, hF, hc0, hu0]

end w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_elimination_base_hypothesis.AnalyticTaylorSeries
