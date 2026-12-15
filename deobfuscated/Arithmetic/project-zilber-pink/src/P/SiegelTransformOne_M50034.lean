module
public import P.PolynomialCutoff_M19553

public import P.PolynomialRelationCondition_M49949

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

private theorem exists_constant_subsequence {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ b, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) = b := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber f
  have h : ∃ᶠ n in atTop, f n = b :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hb)
  obtain ⟨φ, hφ, h_loc_7993⟩ := extraction_of_frequently_atTop h
  exact ⟨b, φ, hφ, h_loc_7993⟩

private theorem siegel_transform_one {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegel_transform 1 τ = τ := by
  have h_loc_5274 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j
    simp [toBlocks₂₁, one_apply]
  have h_loc_5346 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j
    simp [toBlocks₂₂, one_apply]
  simp [siegel_transform, siegel_matrix_transform, period_matrix_action, h_loc_5274, h12, h21, h_loc_5346]

private theorem period_matrix_bound_of_tendsto {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ}
    (hsymm : ∀ k, (τ k).IsSymm) (h_loc_10644 : ∀ k, period_matrix_bound_2 c (τ k))
    (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j))) : Siegel_1 σ := by
  have has_fderiv_at_im_of_has_deriv_at : ∀ i j, Tendsto (fun k => (τ k i j).im) atTop (𝓝 (σ i j).im) := fun i j =>
    (Complex.continuous_im.tendsto _).comp (hlim i j)
  have hsym : σ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((hlim j i).congr fun k => (hsymm k).apply i j) (hlim i j)
  have hdiag : ∀ i, c ≤ (σ i i).im := fun i => ge_of_tendsto' (has_fderiv_at_im_of_has_deriv_at i i) fun k => (h_loc_10644 k).1 i
  have h_loc_13741 : ∀ m : Fin g → ℝ,
      c * ∑ i, (σ i i).im * m i ^ 2 ≤ m ⬝ᵥ σ.map Complex.im *ᵥ m := by
    intro m
    refine le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => (has_fderiv_at_im_of_has_deriv_at i i).mul_const _)) ?_
      fun k => (h_loc_10644 k).2.2.1 m
    simp only [dotProduct, mulVec, Matrix.map_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => (has_fderiv_at_im_of_has_deriv_at i j).mul tendsto_const_nhds)
  refine ⟨hsym, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [hsym.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have hi' : m i ≠ 0 := hi
    have h1 : 0 < (σ i i).im * m i ^ 2 := mul_pos (hc.trans_le (hdiag i)) (by positivity)
    have h2 : (σ i i).im * m i ^ 2 ≤ ∑ j, (σ j j).im * m j ^ 2 :=
      Finset.single_le_sum (f := fun j => (σ j j).im * m j ^ 2)
        (fun j _ => mul_nonneg (hc.le.trans (hdiag j)) (sq_nonneg _)) (Finset.mem_univ i)
    rw [star_trivial]
    nlinarith [h_loc_13741 m]

private noncomputable def upper_triangular_entry_1 {g : ℕ} (Δ : Matrix (Fin g) (Fin g) ℂ)
    (p : upper_triangular_indices g) : ℂ :=
  if p.1.1 = p.1.2 then Δ p.1.1 p.1.2 / 2 else Δ p.1.1 p.1.2

private theorem sum_upper_triangular_basis {g : ℕ} {Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) :
    ∑ p, upper_triangular_entry_1 Δ p • upper_triangular_basis_matrix p = Δ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, upper_triangular_basis_matrix, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases le_or_gt i j with hij | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
    · by_cases h : i = j
      · subst h
        simp [upper_triangular_entry_1]
        ring
      · simp [upper_triangular_entry_1, h, Ne.symm h]
    · rintro ⟨⟨a, b⟩, hab⟩ _ eva_108
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact eva_108 rfl
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        obtain rfl : a = b := le_antisymm hab hij
        exact eva_108 rfl
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [upper_triangular_entry_1, hij.ne, hij.ne', hΔ.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ _ eva_108
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (hab.trans_lt hij) (lt_irrefl _)
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact eva_108 rfl
      simp [h1, h2]
    · simp

private theorem characteristic_tendsto {g M : ℕ} (hsmooth : polynomial_relation_condition_8)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : Siegel_1 σ)
    (hsymm : ∀ k, (τ k).IsSymm) (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j)))
    (c : Der_100 g M) :
    Tendsto (fun k => theta_value_at_level M (τ k) c) atTop (𝓝 (theta_value_at_level M σ c)) := by
  obtain ⟨ε, hε, -, hdiff⟩ := hsmooth g M σ hσ
  have hcont : ContinuousAt (fun t => theta_value_at_level M (upper_triangular_deformation σ t) c) 0 :=
    (hdiff c).continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
  have ht : Tendsto (fun k => upper_triangular_entry_1 (τ k - σ)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    have h0 : Tendsto (fun k => (τ k - σ) p.1.1 p.1.2) atTop (𝓝 0) := by
      simpa using (hlim p.1.1 p.1.2).sub_const (σ p.1.1 p.1.2)
    unfold upper_triangular_entry_1
    split_ifs
    · simpa using h0.div_const 2
    · exact h0
  have h_le_6533 : upper_triangular_deformation σ 0 = σ := by simp [upper_triangular_deformation]
  have h := hcont.tendsto.comp ht
  simp only [Function.comp_def, h_le_6533] at h
  refine h.congr fun k => ?_
  rw [upper_triangular_deformation, sum_upper_triangular_basis ((hsymm k).sub hσ.1), add_sub_cancel]

private def uniform_characteristic_bound (g M : ℕ) (c C δ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
    (∃ c' : Der_100 g M, δ ≤ ‖theta_value_at_level M τ c'‖) ∧
    (∀ c' : Der_100 g M, ‖theta_value_at_level M τ c'‖ ≤ C) ∧
    ∀ T : Finset (Der_100 g M), admissible_rank_indices M T →
      ‖eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

private theorem phase_twist_bound {g M : ℕ} {c C δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hsmooth : polynomial_relation_condition_8) (noe_100 : uniform_characteristic_bound g M c C δ)
    (π : Der_100 g M ≃ Der_100 g M) {ζ : Der_100 g M → ℂ}
    (hζ : ∀ c', ‖ζ c'‖ = 1) {T : Finset (Der_100 g M)}
    (h_loc_16457 : admissible_rank_indices M (T.map π.toEmbedding))
    {u : ℕ → Der_100 g M → ℂ} {x : Der_100 g M → ℂ}
    (h_loc_24253 : Tendsto u atTop (𝓝 x)) (h_loc_6446 : eval x (rank_condition_polynomial_1 T) ≠ 0)
    {σ : ℕ → Matrix (Fin g) (Fin g) ℂ} (hσ : ∀ n, Siegel_1 (σ n))
    (h_cont_80 : ∀ n, period_matrix_bound_2 c (σ n)) {μ : ℕ → ℂ}
    (hu : ∀ n c', u n c' = μ n * ((ζ c')⁻¹ * theta_value_at_level M (σ n) (π c'))) :
    ∃ σ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 σ' ∧ ∃ μ' : ℂ,
      ∀ c', x c' = μ' * ((ζ c')⁻¹ * theta_value_at_level M σ' (π c')) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u h_loc_24253)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
  have h_le_952 : ∀ n c', ‖u n c'‖ ≤ B := fun n c' => (norm_le_pi_norm (u n) c').trans (hB _ ⟨n, rfl⟩)
  have hnorm : ∀ n c', ‖u n c'‖ = ‖μ n‖ * ‖theta_value_at_level M (σ n) (π c')‖ := fun n c' => by
    rw [hu, norm_mul, norm_mul, norm_inv, hζ, inv_one, one_mul]
  have hμ : ∀ n, ‖μ n‖ ≤ B / δ := fun n => by
    obtain ⟨c1, hc1⟩ := (noe_100 _ (hσ n) (h_cont_80 n)).1
    rw [le_div_iff₀ hδ]
    calc ‖μ n‖ * δ ≤ ‖μ n‖ * ‖theta_value_at_level M (σ n) c1‖ :=
          mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)
      _ = ‖u n (π.symm c1)‖ := by rw [hnorm, π.apply_symm_apply]
      _ ≤ B := h_le_952 _ _
  have h_loc_15538 : ∀ n, ‖eval (u n) (rank_condition_polynomial_1 T)‖ =
      ‖μ n‖ ^ T.card * ‖eval (period_coordinate_value M (σ n)) (rank_condition_polynomial_1 (T.map π.toEmbedding))‖ :=
    fun n => by
      simp only [rank_condition_polynomial_1, map_prod, eval_X, norm_prod, Finset.prod_map, hnorm,
        Finset.prod_mul_distrib, Finset.prod_const]
      rfl
  set η := ‖eval x (rank_condition_polynomial_1 T)‖ / 2 with h_arg_14563
  have hη : 0 < η := half_pos (norm_pos_iff.mpr h_loc_6446)
  have exi_115 : ∀ᶠ n in atTop, η < ‖eval (u n) (rank_condition_polynomial_1 T)‖ := by
    have h : Tendsto (fun n => ‖eval (u n) (rank_condition_polynomial_1 T)‖) atTop
        (𝓝 ‖eval x (rank_condition_polynomial_1 T)‖) :=
      (((MvPolynomial.continuous_eval _).tendsto x).comp h_loc_24253).norm
    exact h.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr h_loc_6446)))
  set K := (B / δ) ^ T.card * C with h_loc_10744
  set R := K / (η * δ) with h_loc_18331
  have trace_bound_of_entry_bounds : ∀ n, η < ‖eval (u n) (rank_condition_polynomial_1 T)‖ → ∑ i, (σ n i i).im ≤ R := fun n hn => by
    set t := ∑ i, (σ n i i).im
    have h1 := (noe_100 _ (hσ n) (h_cont_80 n)).2.2 _ h_loc_16457
    have hC : 0 ≤ C :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp ((norm_nonneg _).trans h1)
    have h2 : η < K * Real.exp (-(δ * t)) := calc
      η < ‖eval (u n) (rank_condition_polynomial_1 T)‖ := hn
      _ = ‖μ n‖ ^ T.card * ‖eval (period_coordinate_value M (σ n)) (rank_condition_polynomial_1 (T.map π.toEmbedding))‖ :=
        h_loc_15538 n
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * t))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ n) _) h1 (norm_nonneg _)
          (by positivity)
      _ = K * Real.exp (-(δ * t)) := by rw [h_loc_10744, mul_assoc]
    have h3 : η * Real.exp (δ * t) < K := by
      have h := mul_lt_mul_of_pos_right h2 (Real.exp_pos (δ * t))
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
    have h4 : η * (δ * t + 1) ≤ η * Real.exp (δ * t) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hη.le
    rw [h_loc_18331, le_div_iff₀ (mul_pos hη hδ)]
    nlinarith
  set r := 1 / 2 + R / c with h_arg_5195
  have h_loc_576 : ∀ n, ∑ i, (σ n i i).im ≤ R → ∀ i j, ‖σ n i j‖ ≤ r := fun n ht i j => by
    have hii : (σ n i i).im ≤ R :=
      (Finset.single_le_sum (f := fun k => (σ n k k).im)
        (fun k _ => hc.le.trans ((h_cont_80 n).1 k)) (Finset.mem_univ i)).trans ht
    have has_fderiv_at_im_of_has_deriv_at : |(σ n i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact ((h_cont_80 n).2.1 i j).trans ((min_le_left _ _).trans hii)
    calc ‖σ n i j‖ ≤ |(σ n i j).re| + |(σ n i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ r := add_le_add ((h_cont_80 n).2.2.2 i j) has_fderiv_at_im_of_has_deriv_at
  let w : ℕ → ℂ × (Fin g → Fin g → ℂ) := fun n => (μ n, fun i j => σ n i j)
  let S : Set (ℂ × (Fin g → Fin g → ℂ)) := Metric.closedBall (0 : ℂ) (B / δ) ×ˢ
    Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Metric.closedBall (0 : ℂ) r
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have h_exists_106 : ∃ᶠ n in atTop, w n ∈ S := (exi_115.mono fun n hn =>
    ⟨mem_closedBall_zero_iff.mpr (hμ n), fun i _ j _ =>
      mem_closedBall_zero_iff.mpr (h_loc_576 n (trace_bound_of_entry_bounds n hn) i j)⟩).frequently
  obtain ⟨⟨μ', σ'⟩, -, ψ, hψ, hlim⟩ := hS.tendsto_subseq' h_exists_106
  have h_loc_10276 : Tendsto (fun k => μ (ψ k)) atTop (𝓝 μ') := (continuous_fst.tendsto _).comp hlim
  have h_loc_15357 : ∀ i j, Tendsto (fun k => σ (ψ k) i j) atTop (𝓝 (σ' i j)) := fun i j => by
    have hcont : Continuous fun p : ℂ × (Fin g → Fin g → ℂ) => p.2 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    exact (hcont.tendsto _).comp hlim
  have hσ' : Siegel_1 (σ' : Matrix (Fin g) (Fin g) ℂ) :=
    period_matrix_bound_of_tendsto hc (fun k => (hσ (ψ k)).1) (fun k => h_cont_80 (ψ k)) h_loc_15357
  refine ⟨σ', hσ', μ', fun c' => ?_⟩
  have h1 : Tendsto (fun k => u (ψ k) c') atTop (𝓝 (x c')) :=
    ((continuous_apply c').tendsto x).comp (h_loc_24253.comp hψ.tendsto_atTop)
  have h2 : Tendsto (fun k => u (ψ k) c') atTop
      (𝓝 (μ' * ((ζ c')⁻¹ * theta_value_at_level M σ' (π c')))) := by
    simp only [hu]
    exact h_loc_10276.mul (tendsto_const_nhds.mul
      (characteristic_tendsto hsmooth hσ' (fun k => (hσ (ψ k)).1) h_loc_15357 _))
  exact tendsto_nhds_unique h1 h2

public theorem real_polynomial_coordinates_1 : RealPolynomialCoordinates.theta_image_closure_reduction := by
  intro c₀ L hact h_loc_10644 h_loc_5323 hsmooth h_le_3747 g
  obtain ⟨hc, h_arg_9913⟩ := h_loc_10644 g
  have hM₁ := h_le_3747 g _ hc
  beta_reduce
  generalize L g (c₀ g) = M₁ at hM₁ ⊢
  generalize c₀ g = c at hc h_arg_9913 hM₁
  refine ⟨by positivity, fun M hM hdvd x hx ⟨T, hT, h_loc_6446⟩ => ?_⟩
  have hM2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have h_le_434 : M₁ ≤ M := (le_max_left _ _).trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_of_dvd hM hdvd))
  obtain ⟨C, δ, hδ, noe_100⟩ := hM₁ M h_le_434
  obtain ⟨u, hu, h_loc_24253⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ lam homogeneous_pred using hu
  choose γ hγ h_arg_13933 using fun n => h_arg_9913 (τ n) (hτ n)
  choose π ζ hζ h_loc_16457 hspec using fun n => h_loc_5323 g M hM2 (γ n) (hγ n)
  choose s A N hs hA heq using fun n => hspec n (τ n) (hτ n)
  have hθ : ∀ n c', theta_value_at_level M (siegel_transform (γ n) (τ n)) (π n c') =
      s n * ζ n c' * theta_value_at_level M (τ n) c' := fun n c' => by
    simpa [theta_value_at_level] using heq n 0 c'
  have hpos : 0 < 8 * M ^ 2 := by positivity
  let S : Set ℂ := {z | z ^ (8 * M ^ 2) = 1}
  have hS : S.Finite := (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset
    fun z hz =>
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hpos).mpr hz))
  have : Finite S := hS.to_subtype
  obtain ⟨⟨π₀, h_loc_4676⟩, φ, hφ, h_loc_13238⟩ :=
    exists_constant_subsequence fun n => (π n, fun c' => (⟨ζ n c', hζ n c'⟩ : S))
  have h_loc_19671 : ∀ n, π (φ n) = π₀ := fun n => congrArg Prod.fst (h_loc_13238 n)
  have h_loc_8306 : ∀ n c', ζ (φ n) c' = h_loc_4676 c' := fun n c' =>
    congrArg (fun p : (Der_100 g M ≃ Der_100 g M) × (Der_100 g M → S) =>
      (p.2 c' : ℂ)) (h_loc_13238 n)
  have h_loc_21639 : ∀ c', ‖(h_loc_4676 c' : ℂ)‖ = 1 := fun c' => norm_eq_one_of_pow_eq_one (h_loc_4676 c').2 hpos.ne'
  have h_loc_15159 : ∀ c', (h_loc_4676 c' : ℂ) ≠ 0 := fun c' h => by simpa [h] using h_loc_21639 c'
  have key : ∀ n c', u (φ n) c' = lam (φ n) * (s (φ n))⁻¹ *
      ((h_loc_4676 c' : ℂ)⁻¹ * theta_value_at_level M (siegel_transform (γ (φ n)) (τ (φ n))) (π₀ c')) :=
    fun n c' => by
      rw [homogeneous_pred, ← h_loc_19671 n, hθ, h_loc_8306]
      have h1 := hs (φ n)
      have h2 := h_loc_15159 c'
      simp only [Pi.smul_apply, smul_eq_mul, period_coordinate_value]
      field_simp
  have h_loc_16726 : admissible_rank_indices M (T.map π₀.toEmbedding) := by
    simpa only [h_loc_19671 0] using h_loc_16457 (φ 0) T hT
  obtain ⟨σ', hσ', μ', hx'⟩ := phase_twist_bound hc hδ hsmooth noe_100 π₀ h_loc_21639 h_loc_16726
    (h_loc_24253.comp hφ.tendsto_atTop) h_loc_6446 (fun n => (hact g _ (hγ (φ n)) _ (hτ (φ n))).2.1)
    (fun n => h_arg_13933 (φ n)) key
  let G : symplecticGroup (Fin g) ℤ := ⟨γ (φ 0), hγ (φ 0)⟩
  obtain ⟨-, h_loc_20515, hcomp⟩ := hact g (G⁻¹).1 (G⁻¹).2 σ' hσ'
  have bounded_field_representation_one : γ (φ 0) * (G⁻¹).1 = 1 := by
    change ((G * G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1
    rw [mul_inv_cancel]
    rfl
  have hlo_120 : siegel_transform (γ (φ 0)) (siegel_transform (G⁻¹).1 σ') = σ' := by
    rw [← hcomp _ (hγ (φ 0)), bounded_field_representation_one, siegel_transform_one]
  obtain ⟨s'', A'', N'', hs'', -, h_loc_23287⟩ := hspec (φ 0) _ h_loc_20515
  refine ⟨_, h_loc_20515, μ' * s'', funext fun c' => ?_⟩
  have h := h_loc_23287 0 c'
  simp only [mulVec_zero, zero_dotProduct, mul_zero, Complex.exp_zero, mul_one, hlo_120, h_loc_19671,
    h_loc_8306] at h
  rw [hx' c']
  change μ' * ((h_loc_4676 c' : ℂ)⁻¹ * the_102 M σ' 0 (π₀ c')) =
    μ' * s'' * the_102 M (siegel_transform (G⁻¹).1 σ') 0 c'
  rw [h]
  have h2 := h_loc_15159 c'
  field_simp

end w_arith.AbelianHeights_1
