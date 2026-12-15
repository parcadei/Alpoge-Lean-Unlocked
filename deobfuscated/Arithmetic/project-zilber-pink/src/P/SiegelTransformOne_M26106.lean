module
public import P.ThetaFrameLocus_M78757

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

private lemma siegel_transform_one {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegel_transform 1 τ = τ := by
  have h1 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 :=
    Matrix.fromBlocks_one.symm
  rw [siegel_transform, siegel_matrix_transform, period_matrix_action, h1]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  simp [Matrix.map_one]

private lemma exists_inverse_siegel_transform (hA : siegel_transform_action_laws) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    ∃ β ∈ symplecticGroup (Fin g) ℤ, siegel_transform β (siegel_transform γ τ) = τ := by
  let a : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  refine ⟨((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ), (a⁻¹).2, ?_⟩
  have h1 : ((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ) * γ = 1 :=
    congrArg Subtype.val (inv_mul_cancel a)
  rw [← (hA g γ hγ τ hτ).2.2 _ (a⁻¹).2, h1, siegel_transform_one]

private def upper_triangular_entry_2 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangular_indices g) : ℂ :=
  if p.1.1 = p.1.2 then A p.1.1 p.1.2 / 2 else A p.1.1 p.1.2

private lemma sum_upper_triangular_basis_eq {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsSymm) :
    ∑ p : upper_triangular_indices g, upper_triangular_entry_2 A p • upper_triangular_basis_matrix p = A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, upper_triangular_basis_matrix, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [upper_triangular_entry_2, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      simp [hp, this]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [upper_triangular_entry_2]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have h2 : ¬(b = i ∧ a = i) := fun h => hp ⟨h.2, h.1⟩
      simp [hp, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [upper_triangular_entry_2, h.ne, h.ne', hA.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      have h3 : ¬(b = i ∧ a = j) := fun h' => hp ⟨h'.2, h'.1⟩
      simp [this, h3]
    · simp

private lemma upper_triangular_deformation_sub {g : ℕ} {τ A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hA : A.IsSymm) : upper_triangular_deformation τ (upper_triangular_entry_2 (A - τ)) = A := by
  rw [upper_triangular_deformation, sum_upper_triangular_basis_eq (hA.sub hτ), add_sub_cancel]

private lemma analytic_upper_triangular_deformation {g : ℕ} {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hF : ContinuousOn (fun t => F (upper_triangular_deformation τ t)) (Metric.ball 0 ε))
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hu : ∀ n, (u n).IsSymm) (hlim : Tendsto u atTop (𝓝 τ)) :
    Tendsto (fun n => F (u n)) atTop (𝓝 (F τ)) := by
  have hcont : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => upper_triangular_entry_2 (A - τ) := by
    refine continuous_pi fun p => ?_
    unfold upper_triangular_entry_2
    split_ifs
    · exact ((continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)).div_const _
    · exact (continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)
  have h0 : upper_triangular_entry_2 (τ - τ) = 0 := by
    funext p
    simp [upper_triangular_entry_2]
  have ht : Tendsto (fun n => upper_triangular_entry_2 (u n - τ)) atTop (𝓝 0) := by
    rw [← h0]
    exact (hcont.tendsto τ).comp hlim
  have hat := (hF.continuousAt (Metric.ball_mem_nhds 0 hε)).tendsto.comp ht
  have hc0 : upper_triangular_deformation τ 0 = τ := by simp [upper_triangular_deformation]
  simp only [Function.comp_def, upper_triangular_deformation_sub hτ (hu _), hc0] at hat
  exact hat

private lemma norm_period_entry_le {g : ℕ} {c R : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : period_matrix_bound_2 c τ) (hR : ∑ i, (τ i i).im ≤ R)
    (i j : Fin g) : ‖τ i j‖ ≤ 1 / 2 + |R| / c := by
  have hii : (τ i i).im ≤ R := by
    refine le_trans ?_ hR
    exact Finset.single_le_sum (fun k _ => (hc.le.trans (hτ.1 k))) (Finset.mem_univ i)
  have has_fderiv_at_im_of_has_deriv_at : |(τ i j).im| ≤ |R| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans (hii.trans (le_abs_self R))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hτ.2.2.2 i j) has_fderiv_at_im_of_has_deriv_at)

private lemma period_matrix_bound_of_tendsto {g : ℕ} {c : ℝ} (hc : 0 < c)
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hsymm : ∀ n, (u n).IsSymm)
    (h_loc_10644 : ∀ n, period_matrix_bound_2 c (u n)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hlim : Tendsto u atTop (𝓝 τ)) : Siegel_1 τ := by
  have h_loc_576 : ∀ i j, Tendsto (fun n => u n i j) atTop (𝓝 (τ i j)) := fun i j =>
    ((continuous_apply_apply i j).tendsto τ).comp hlim
  have hsym : τ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((h_loc_576 j i).congr fun n => (hsymm n).apply i j) (h_loc_576 i j)
  have hdiag : ∀ i, c ≤ (τ i i).im := fun i =>
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (h_loc_576 i i))
      (Eventually.of_forall fun n => (h_loc_10644 n).1 i)
  have complex_function_pairing : ∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m := by
    intro m
    have hl : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => c * ∑ i, (A i i).im * m i ^ 2 := by
      fun_prop
    have hr : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => m ⬝ᵥ A.map Complex.im *ᵥ m := by
      simp only [dotProduct, mulVec, Matrix.map_apply]
      fun_prop
    exact le_of_tendsto_of_tendsto' ((hl.tendsto τ).comp hlim) ((hr.tendsto τ).comp hlim)
      fun n => (h_loc_10644 n).2.2.1 m
  refine ⟨hsym, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym.apply i j]
  · have hpos : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (by simpa using hi)))⟩
    have h2 : c * ∑ i, x i ^ 2 ≤ ∑ i, (τ i i).im * x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
    have := complex_function_pairing x
    simp only [star_trivial]
    nlinarith [mul_pos hc hpos]

private lemma le_log_ratio_of_exp_decay {ε A δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : ε < A * Real.exp (-(δ * t))) : t ≤ (Real.log A - Real.log ε) / δ := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := Real.exp_pos (-(δ * t))
  have hA : 0 < A := by
    by_contra hA
    have hA' := not_lt.1 hA
    nlinarith
  have exh_100 := Real.log_lt_log hε h
  rw [Real.log_mul hA.ne' parabolic_lie_automorphism_exp_of_nilpotent_ad.ne', Real.log_exp] at exh_100
  rw [le_div_iff₀ hδ]
  linarith

private lemma finite_complex_roots_unity {N : ℕ} (hN : 0 < N) : {z : ℂ | z ^ N = 1}.Finite :=
  (Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
    simpa [Polynomial.mem_nthRoots hN] using hz

private lemma exists_reduced_siegel_transform (hA : siegel_transform_action_laws) (blo_104 : elimination_polynomial_continuity_condition)
    (hθ : polynomial_relation_condition_8) (hW : polynomial_relation_condition_54) {g M : ℕ} (h2 : 2 ∣ M) (hM : 0 < M)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, period_matrix_bound_2 c (siegel_transform γ τ))
    {C δ : ℝ} (hδ : 0 < δ)
    (hCD : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
      (∃ c' : Der_100 g M, δ ≤ ‖theta_value_at_level M τ c'‖) ∧
      (∀ c' : Der_100 g M, ‖theta_value_at_level M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Der_100 g M), admissible_rank_indices M T →
        ‖eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {x : Der_100 g M ⊕ Frame g M → ℂ} (hx : x ∈ closure (theta_frame_locus g M))
    {T : Finset (Der_100 g M)} (hT : admissible_rank_indices M T)
    (hχ : eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) : x ∈ theta_frame_locus g M := by
  classical
  obtain ⟨u, h_mem_1282, h_arg_13008⟩ := mem_closure_iff_seq_limit.1 hx
  choose τ hτ a ha using h_mem_1282
  choose γ hγ h_loc_10644 using fun k => hc (τ k) (hτ k)
  set τ' : ℕ → Matrix (Fin g) (Fin g) ℂ := fun k => siegel_transform (γ k) (τ k)
  have h_loc_772 : ∀ k, Siegel_1 (τ' k) := fun k => (hA g (γ k) (hγ k) (τ k) (hτ k)).2.1
  choose β hβ h_mem_1684 using fun k => exists_inverse_siegel_transform hA (hγ k) (hτ k)
  choose σ ζ hζ h_loc_23734 orbit_height using fun k => blo_104 g M h2 hM (β k) (hβ k)
  choose h h_loc_110 h_le_2661 h_loc_4783 using fun k => orbit_height k (τ' k) (h_loc_772 k)
  have h_loc_10224 : ∀ k c, u k (Sum.inl c) = a k * h k * ζ k c * theta_value_at_level M (τ' k) (σ k c) := by
    intro k c
    have e := h_le_2661 k c
    rw [h_mem_1684 k] at e
    rw [ha k, Sum.elim_inl, e]
    ring
  have h_loc_6676 : ∀ k f, u k (Sum.inr f) = (a k * h k) ^ matrix_size_bound_3 g * (∏ s, ζ k (f s)) *
      derivation_divergence M (τ' k) (fun s => σ k (f s)) := by
    intro k f
    have e := h_loc_4783 k f
    rw [h_mem_1684 k] at e
    rw [ha k, Sum.elim_inr, e, mul_pow]
    ring
  have h_loc_9076 : ∀ k c, ‖ζ k c‖ = 1 := fun k c =>
    norm_eq_one_of_pow_eq_one (hζ k c) (by positivity)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u h_arg_13008)
  have h_le_3745 : ∀ k, ‖u k‖ ≤ B := fun k => hB _ ⟨k, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (h_le_3745 0)
  have hμ : ∀ k, ‖a k * h k‖ ≤ B / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hCD (τ' k) (h_loc_772 k) (h_loc_10644 k)).1
    have h1 : ‖u k (Sum.inl ((σ k).symm c'))‖ ≤ B := (norm_le_pi_norm (u k) _).trans (h_le_3745 k)
    rw [h_loc_10224, Equiv.apply_symm_apply, norm_mul, norm_mul, h_loc_9076, mul_one] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have h_loc_10381 : ∀ (S : Finset (Der_100 g M)) (y : Der_100 g M → ℂ),
      eval y (rank_condition_polynomial_1 S) = ∏ c ∈ S, y c := by
    intro S y
    simp [rank_condition_polynomial_1, map_prod]
  have h_loc_23272 : Tendsto (fun k => ∏ c ∈ T, u k (Sum.inl c)) atTop
      (𝓝 (∏ c ∈ T, x (Sum.inl c))) :=
    tendsto_finsetProd T fun c _ => ((continuous_apply (Sum.inl c)).tendsto x).comp h_arg_13008
  have h_le_4882 : 0 < ‖∏ c ∈ T, x (Sum.inl c)‖ := norm_pos_iff.2 (by simpa [h_loc_10381] using hχ)
  set ε := ‖∏ c ∈ T, x (Sum.inl c)‖ / 2
  have exi_115 : ∀ᶠ k in atTop, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ :=
    ((continuous_norm.tendsto _).comp h_loc_23272).eventually (lt_mem_nhds (half_lt_self h_le_4882))
  set R := (Real.log ((B / δ) ^ T.card * C) - Real.log ε) / δ
  have trace_bound_of_entry_bounds : ∀ k, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ → ∑ i, (τ' k i i).im ≤ R := by
    intro k hk
    apply le_log_ratio_of_exp_decay (half_pos h_le_4882) hδ
    have height_bound_prod : ∏ c ∈ T, u k (Sum.inl c) = (a k * h k) ^ T.card * (∏ c ∈ T, ζ k c) *
        eval (period_coordinate_value M (τ' k)) (rank_condition_polynomial_1 (T.map (σ k).toEmbedding)) := by
      rw [h_loc_10381, Finset.prod_map]
      simp only [h_loc_10224, Finset.prod_mul_distrib, Finset.prod_const, period_coordinate_value,
        Equiv.coe_toEmbedding, mul_pow]
    have hnorm : ‖∏ c ∈ T, ζ k c‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun c _ => h_loc_9076 k c
    have h_mem_1416 := (hCD (τ' k) (h_loc_772 k) (h_loc_10644 k)).2.2 _ (h_loc_23734 k T hT)
    rw [height_bound_prod, norm_mul, norm_mul, hnorm, mul_one, norm_pow] at hk
    calc ε < _ := hk
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ k) _) h_mem_1416 (norm_nonneg _)
          (pow_nonneg (div_nonneg hB0 hδ.le) _)
      _ = _ := by ring
  set N := 8 * M ^ 2
  have hN : 0 < N := by positivity
  have hIfin : ((Set.univ : Set (Der_100 g M ≃ Der_100 g M)) ×ˢ
      Set.pi Set.univ (fun _ : Der_100 g M => {z : ℂ | z ^ N = 1})).Finite :=
    Set.finite_univ.prod (Set.Finite.pi fun _ => finite_complex_roots_unity hN)
  have h_exists_106 : ∃ᶠ k in atTop, ∃ i ∈ (Set.univ : Set (Der_100 g M ≃ Der_100 g M)) ×ˢ
      Set.pi Set.univ (fun _ : Der_100 g M => {z : ℂ | z ^ N = 1}), (σ k, ζ k) = i :=
    Frequently.of_forall fun k =>
      ⟨(σ k, ζ k), ⟨Set.mem_univ _, fun c _ => show ζ k c ^ N = 1 from hζ k c⟩, rfl⟩
  obtain ⟨⟨σ₀, h_loc_4676⟩, -, hi⟩ := hIfin.frequently_exists.1 h_exists_106
  obtain ⟨φ, hφ, h_loc_16527⟩ := extraction_of_frequently_atTop (hi.and_eventually exi_115)
  obtain ⟨P, hP1, hP2⟩ : ∃ P : ℕ → (Fin g → Fin g → ℂ) × ℂ,
      (∀ n i j, (P n).1 i j = τ' (φ n) i j) ∧ ∀ n, (P n).2 = a (φ n) * h (φ n) :=
    ⟨fun n => (fun i j => τ' (φ n) i j, a (φ n) * h (φ n)), fun _ _ _ => rfl, fun _ => rfl⟩
  have hr : 0 ≤ 1 / 2 + |R| / c := by positivity
  have h_loc_5735 : ∀ n, P n ∈ Metric.closedBall 0 (max (1 / 2 + |R| / c) (B / δ)) := by
    intro n
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun i =>
      (pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun j => ?_,
      by rw [hP2]; exact (hμ _).trans (le_max_right _ _)⟩
    rw [hP1]
    exact (norm_period_entry_le hc0 (h_loc_10644 _) (trace_bound_of_entry_bounds _ (h_loc_16527 n).2) i j).trans (le_max_left _ _)
  obtain ⟨⟨h_loc_14616, h_arg_14464⟩, -, φ₂, hφ₂, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall h_loc_5735
  have hψ : StrictMono (φ ∘ φ₂) := hφ.comp hφ₂
  have h_loc_19497 : Tendsto (fun n => τ' (φ (φ₂ n))) atTop (𝓝 (h_loc_14616 : Matrix (Fin g) (Fin g) ℂ)) := by
    have e : Tendsto (fun n => (P (φ₂ n)).1) atTop (𝓝 h_loc_14616) := (continuous_fst.tendsto _).comp hlim
    have h_loc_24996 : (fun n => τ' (φ (φ₂ n))) = fun n => (P (φ₂ n)).1 :=
      funext fun n => funext fun i => funext fun j => (hP1 _ i j).symm
    rw [h_loc_24996]
    exact e
  have h_loc_10276 : Tendsto (fun n => a (φ (φ₂ n)) * h (φ (φ₂ n))) atTop (𝓝 h_arg_14464) := by
    have e : Tendsto (fun n => (P (φ₂ n)).2) atTop (𝓝 h_arg_14464) := (continuous_snd.tendsto _).comp hlim
    exact e.congr fun n => hP2 _
  have h_loc_4830 : Siegel_1 (h_loc_14616 : Matrix (Fin g) (Fin g) ℂ) :=
    period_matrix_bound_of_tendsto hc0 (u := fun n => τ' (φ (φ₂ n))) (fun n => (h_loc_772 _).1)
      (fun n => h_loc_10644 _) h_loc_19497
  obtain ⟨ε₁, hε₁, -, h_cont_15⟩ := hθ g M h_loc_14616 h_loc_4830
  obtain ⟨ε₂, hε₂, -, h_cont_42⟩ := hW g M h_loc_14616 h_loc_4830
  have h_loc_249 : ∀ n, σ (φ (φ₂ n)) = σ₀ := fun n => (Prod.ext_iff.1 (h_loc_16527 (φ₂ n)).1).1
  have h_loc_12105 : ∀ n, ζ (φ (φ₂ n)) = h_loc_4676 := fun n => (Prod.ext_iff.1 (h_loc_16527 (φ₂ n)).1).2
  have h_loc_24453 : Tendsto (fun n => u (φ (φ₂ n))) atTop (𝓝 x) := h_arg_13008.comp hψ.tendsto_atTop
  have h_loc_6906 : ∀ c, x (Sum.inl c) = h_arg_14464 * h_loc_4676 c * theta_value_at_level M h_loc_14616 (σ₀ c) := by
    intro c
    have h1 := ((continuous_apply (Sum.inl c)).tendsto x).comp h_loc_24453
    have h_loc_14414 := analytic_upper_triangular_deformation (F := fun τ => theta_value_at_level M τ (σ₀ c)) h_loc_4830.1 hε₁
      (h_cont_15 (σ₀ c)).continuousOn (fun n => (h_loc_772 _).1) h_loc_19497
    have h2 := (h_loc_10276.mul_const (h_loc_4676 c)).mul h_loc_14414
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, h_loc_10224, h_loc_249, h_loc_12105]
  have hxW : ∀ f, x (Sum.inr f) = h_arg_14464 ^ matrix_size_bound_3 g * (∏ s, h_loc_4676 (f s)) *
      derivation_divergence M h_loc_14616 (fun s => σ₀ (f s)) := by
    intro f
    have h1 := ((continuous_apply (Sum.inr f)).tendsto x).comp h_loc_24453
    have hWl := analytic_upper_triangular_deformation (F := fun τ => derivation_divergence M τ (fun s => σ₀ (f s))) h_loc_4830.1
      hε₂ (h_cont_42 (fun s => σ₀ (f s))).continuousOn (fun n => (h_loc_772 _).1) h_loc_19497
    have h2 := ((h_loc_10276.pow (matrix_size_bound_3 g)).mul_const (∏ s, h_loc_4676 (f s))).mul hWl
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, h_loc_6676, h_loc_249, h_loc_12105]
  obtain ⟨h₀, h_arg_6687, h_arg_4653, h_arg_10883⟩ := orbit_height (φ (φ₂ 0)) h_loc_14616 h_loc_4830
  rw [h_loc_249, h_loc_12105] at h_arg_4653 h_arg_10883
  have hact := hA g (β (φ (φ₂ 0))) (hβ _) h_loc_14616 h_loc_4830
  have hh₀ : h₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h_arg_6687
    exact hact.1.ne_zero h_arg_6687.symm
  refine ⟨siegel_transform (β (φ (φ₂ 0))) h_loc_14616, hact.2.1, h_arg_14464 / h₀, ?_⟩
  funext z
  rcases z with c | f
  · rw [Sum.elim_inl, h_loc_6906 c, h_arg_4653 c]
    field_simp
  · rw [Sum.elim_inr, hxW f, h_arg_10883 f, div_pow]
    field_simp

theorem polynomial_family_condition_43 : polynomial_degree_condition_118 := by
  intro hA hR blo_104 hθ hW hD g
  obtain ⟨c, hc0, hc⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := hD g c hc0
  refine ⟨2 * (M₁ + 1), by omega, fun M hM height_ratio_le x hx ⟨T, hT, hχ⟩ => ?_⟩
  have hle : 2 * (M₁ + 1) ≤ M := Nat.le_of_dvd hM height_ratio_le
  obtain ⟨C, δ, hδ, hCD⟩ := hM₁ M (by omega)
  exact exists_reduced_siegel_transform hA blo_104 hθ hW (dvd_trans ⟨M₁ + 1, rfl⟩ height_ratio_le) hM hc0 hc hδ hCD hx
    hT hχ

end w_arith.AbelianHeights_1
