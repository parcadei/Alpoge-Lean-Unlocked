module
public import P.ThetaPolynomialEval_M11391
public import P.DifferentiableThetaValue_M59562

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

private theorem homogeneous_of_bihomogeneous {g M j l : ℕ}
    {G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (derivation_bidegree g M) (j, l)) : G.IsHomogeneous (j + l) := by
  intro d hd
  have h1 := congrArg (fun p : ℕ × ℕ => p.1 + p.2) (hG hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum] at h1 ⊢
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with c | c <;> simp [derivation_bidegree]

private theorem vars_subset_inl_of_bidegree_zero {g M j : ℕ}
    {G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (derivation_bidegree g M) (j, 0)) :
    (G.vars : Set (Der_100 g M ⊕ Der_100 g M)) ⊆ Set.range Sum.inl := by
  intro v wed_100
  rcases v with c | c
  · exact ⟨c, rfl⟩
  · exfalso
    obtain ⟨d, hd, h_loc_17015⟩ := (mem_vars_iff_mem_support _).mp wed_100
    have h : ∑ i ∈ d.support, (d i • derivation_bidegree g M i).2 = 0 := by
      have h0 := hG (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum] at h0
      rw [← Prod.snd_sum, h0]
    have hle : (d (Sum.inr c) • derivation_bidegree g M (Sum.inr c)).2 ≤
        ∑ i ∈ d.support, (d i • derivation_bidegree g M i).2 :=
      Finset.single_le_sum (f := fun i => (d i • derivation_bidegree g M i).2)
        (fun i _ => Nat.zero_le _) h_loc_17015
    have wed_100 : (d (Sum.inr c) • derivation_bidegree g M (Sum.inr c)).2 = d (Sum.inr c) := by
      simp [derivation_bidegree]
    have hpos := Finsupp.mem_support_iff.mp h_loc_17015
    omega

private def frame_variable_extension (g M : ℕ) :
    MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ →ₐ[ℂ]
      MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ :=
  rename (Sum.elim Sum.inl Sum.inl)

private theorem frame_polynomial_homogeneous_and_eval {g M j : ℕ}
    {G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (derivation_bidegree g M) (j, 0)) :
    (frame_variable_extension g M G).IsWeightedHomogeneous (frame_index_degree g M) j ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
        aeval (theta_parameter_family M τ z) G = aeval (period_frame_coordinates M τ) (frame_variable_extension g M G) := by
  obtain ⟨G', rfl⟩ :=
    exists_rename_eq_of_vars_subset_range G Sum.inl Sum.inl_injective (vars_subset_inl_of_bidegree_zero hG)
  have hG' : G'.IsHomogeneous j := by
    have := homogeneous_of_bihomogeneous hG
    rw [add_zero] at this
    exact (IsHomogeneous.rename_isHomogeneous_iff Sum.inl_injective).mp this
  have twisted_real_part_cosine_bound : frame_variable_extension g M (rename Sum.inl G') = rename Sum.inl G' := by
    simp only [frame_variable_extension, rename_rename, Sum.elim_comp_inl]
  refine ⟨?_, fun τ z => ?_⟩
  · rw [twisted_real_part_cosine_bound]
    intro d hd
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
    have hw := hG' hu
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rw [Finsupp.weight_apply] at hw
    simpa [frame_index_degree] using hw
  · rw [twisted_real_part_cosine_bound, aeval_rename, aeval_rename]
    congr 1

private theorem card_le_one_of_independent_constants {P D : Type*} (F : P → D → ℂ) (s : Finset P)
    (hli : LinearIndependent ℂ (fun G : s => F G.1)) (hF : ∀ G ∈ s, ∀ p p', F G p = F G p') :
    s.card ≤ 1 := by
  classical
  by_cases hD : Nonempty D
  · obtain ⟨p₀⟩ := hD
    let W : Submodule ℂ (D → ℂ) := ℂ ∙ (fun _ => (1 : ℂ))
    have hmem : ∀ G : s, F G.1 ∈ W := fun G => by
      refine Submodule.mem_span_singleton.mpr ⟨F G.1 p₀, ?_⟩
      ext p
      simp [hF G.1 G.2 p₀ p]
    have h_linIndep_29 : LinearIndependent ℂ (fun G : s => (⟨F G.1, hmem G⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hli
    have h1 := h_linIndep_29.fintype_card_le_finrank
    have hW := finrank_span_le_card (R := ℂ) ({fun _ => (1 : ℂ)} : Set (D → ℂ))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at hW
    rw [Fintype.card_coe] at h1
    exact h1.trans hW
  · rcases s.eq_empty_or_nonempty with h | ⟨G, hG⟩
    · simp [h]
    · exact absurd (funext fun p => (hD ⟨p⟩).elim) (hli.ne_zero ⟨G, hG⟩)

private theorem linear_independent_weighted_evaluations {g M j : ℕ} (hj : 1 ≤ j) {local_section_transform_1 : ℝ}
    (hS : ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (frame_index_degree g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} =>
        aeval (period_frame_coordinates M τ.1) G.1) →
      (s.card : ℝ) ≤ local_section_transform_1 * (k : ℝ) ^ (g * (g + 1) / 2))
    (s : Finset (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (derivation_bidegree g M) (j, 0))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} × (Fin g → ℂ) =>
          aeval (theta_parameter_family M p.1.1 p.2) G.1)) :
    (s.card : ℝ) ≤ local_section_transform_1 * (j : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  set v : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ →
      {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} → ℂ :=
    fun H τ => aeval (period_frame_coordinates M τ.1) H with wed_100
  have h_linIndep_78 : LinearIndependent ℂ (fun G : s => v (frame_variable_extension g M G.1)) := by
    apply LinearIndependent.of_comp
      (LinearMap.funLeft ℂ ℂ (Prod.fst : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} ×
        (Fin g → ℂ) → {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ}))
    convert hli using 1
    funext G p
    simp [LinearMap.funLeft_apply, wed_100, (frame_polynomial_homogeneous_and_eval (hs G.1 G.2)).2]
  have hinj : Set.InjOn (frame_variable_extension g M) s := by
    intro G₁ h₁ G₂ h₂ h
    have := h_linIndep_78.injective (a₁ := ⟨G₁, h₁⟩) (a₂ := ⟨G₂, h₂⟩) (by simp [h])
    exact congrArg Subtype.val this
  have h_linIndep_72 : LinearIndependent ℂ (fun H : s.image (frame_variable_extension g M) => v H.1) := by
    have := LinearIndepOn.image_of_comp (s := (s : Set _)) (frame_variable_extension g M) v
      (show LinearIndepOn ℂ (v ∘ frame_variable_extension g M) (s : Set _) from h_linIndep_78)
    rw [← Finset.coe_image] at this
    exact this
  have h := hS j hj (s.image (frame_variable_extension g M)) (by
    intro H hH
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
    exact (frame_polynomial_homogeneous_and_eval (hs G hG)).1) h_linIndep_72
  rwa [Finset.card_image_of_injOn hinj] at h

private theorem continuous_polynomial_specialization {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ)
    (G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    Continuous (theta_polynomial_eval M τ G) := by
  have hp : Continuous fun z => theta_parameter_family M τ z := by
    refine continuous_pi fun v => ?_
    rcases v with c | c
    · exact continuous_const
    · exact (ComplexDifferentialRank.differentiable_theta_value hτ.2 c).continuous
  exact (MvPolynomial.continuous_eval G).comp hp

private theorem specialization_sum_smul {g M l : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ)
    {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (G : ι → MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    derivation_polynomial_values M l τ (∑ i ∈ t, c i • G i) =
      ∑ i ∈ t, c i • derivation_polynomial_values M l τ (G i) := by
  funext a
  have key : ∀ e : (Fin g → ℝ) → ℂ, Continuous e →
      ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          theta_polynomial_eval M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x =
        ∑ i ∈ t, c i * ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          theta_polynomial_eval M τ (G i) (fun k => (M : ℂ) * x k) * e x := by
    intro e he
    have hint : ∀ i, IntegrableOn (fun x : Fin g → ℝ =>
        theta_polynomial_eval M τ (G i) (fun k => (M : ℂ) * x k) * e x)
        (Set.univ.pi fun _ : Fin g => Set.Icc (0 : ℝ) 1) := by
      intro i
      refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc) ?_
      refine Continuous.continuousOn (((continuous_polynomial_specialization hτ (G i)).comp ?_).mul he)
      exact continuous_pi fun k => continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply k))
    have exists_bounded_automorphy_factor_1 : ∀ z, theta_polynomial_eval M τ (∑ i ∈ t, c i • G i) z =
        ∑ i ∈ t, c i * theta_polynomial_eval M τ (G i) z := by
      intro z
      simp [theta_polynomial_eval, map_sum, smul_eq_mul]
    have h_loc_24996 : (fun x : Fin g → ℝ =>
        theta_polynomial_eval M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x) =
        fun x => ∑ i ∈ t, c i * (theta_polynomial_eval M τ (G i) (fun k => (M : ℂ) * x k) * e x) := by
      funext x
      rw [exists_bounded_automorphy_factor_1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [h_loc_24996, integral_finsetSum _ fun i _ => (hint i).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have he : Continuous fun x : Fin g → ℝ => Complex.exp (-(2 * Real.pi * Complex.I) *
      ∑ k, (((a k : ℕ) : ℤ) : ℂ) * x k) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
      fun k _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k))))
  have := key _ he
  simp only [derivation_polynomial_values, fourier_coefficient_at_scale, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact this

private theorem bihomogeneous_evaluation_independence {g M j l : ℕ} (hM : 0 < M) (hl : 1 ≤ l)
    (int_109 : polynomial_measure_condition_5)
    (s : Finset (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (derivation_bidegree g M) (j, l))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} × (Fin g → ℂ) =>
          aeval (theta_parameter_family M p.1.1 p.2) G.1)) :
    LinearIndependent ℂ (fun G : s =>
      fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} =>
        derivation_polynomial_values M l τ.1 G.1) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  apply hli c
  funext p
  obtain ⟨⟨τ, hτ⟩, z⟩ := p
  have hG : (∑ i : s, c i • i.1).IsWeightedHomogeneous (derivation_bidegree g M) (j, l) := by
    rw [← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hs i.1 i.2))
  have h_loc_16179 : derivation_polynomial_values M l τ (∑ i : s, c i • i.1) = 0 := by
    rw [specialization_sum_smul hτ]
    have := congrFun hc ⟨τ, hτ⟩
    simpa [Finset.sum_apply] using this
  have := congrFun (int_109 g M j l _ τ hM hl hG hτ h_loc_16179) z
  simpa [theta_polynomial_eval, map_sum, Finset.sum_apply] using this

theorem continuous_measure_polynomial_estimate : polynomial_measure_condition_27 := by
  intro hS int_109 hC g M
  obtain ⟨local_section_transform_1, h_loc_20812⟩ := hS g M
  obtain ⟨lie_word_bound_condition, hKC⟩ := hC g M
  refine ⟨max 1 (max local_section_transform_1 lie_word_bound_condition), fun j l s hs hli => ?_⟩
  have hbase : (1 : ℝ) ≤ ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) :=
    one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)
  have hconst : s.card ≤ 1 →
      (s.card : ℝ) ≤ max 1 (max local_section_transform_1 lie_word_bound_condition) * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
    intro h
    have h' : (s.card : ℝ) ≤ 1 := by exact_mod_cast h
    have := le_max_left (1 : ℝ) (max local_section_transform_1 lie_word_bound_condition)
    nlinarith
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine hconst (card_le_one_of_independent_constants
      (fun (G : MvPolynomial (Der_100 g 0 ⊕ Der_100 g 0) ℂ)
        (p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} × (Fin g → ℂ)) =>
          aeval (theta_parameter_family 0 p.1.1 p.2) G) s hli fun G _ p p' => ?_)
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have hp : p = p' :=
        Prod.ext (Subtype.ext (Matrix.ext fun i => Fin.elim0 i)) (funext fun i => Fin.elim0 i)
      rw [hp]
    · have exists_ad_nilpotent_eigenvector_of_row_pairings : theta_parameter_family 0 p.1.1 p.2 = theta_parameter_family 0 p'.1.1 p'.2 := by
        funext v
        rcases v with c | c <;> exact (c.1 ⟨0, hg⟩).elim0
      rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine hconst (card_le_one_of_independent_constants
        (fun (G : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
          (p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} × (Fin g → ℂ)) =>
            aeval (theta_parameter_family M p.1.1 p.2) G) s hli fun G hG p p' => ?_)
      have analytic_geometry : G = C (G.coeff 0) := by
        by_cases h0 : G = 0
        · simp [h0]
        · exact totalDegree_eq_zero_iff_eq_C.mp
            ((homogeneous_of_bihomogeneous (hs G hG)).totalDegree h0)
      rw [analytic_geometry]
      simp
    · have h := linear_independent_weighted_evaluations hj (fun k hk => h_loc_20812 k hk) s hs hli
      have hj1 :
          (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
        calc (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
          _ ≤ _ :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left 1 _) (Nat.le_add_right _ _)
      have h_le_639 : (0 : ℝ) ≤ (j : ℝ) ^ (g * (g + 1) / 2) := by positivity
      have hK : local_section_transform_1 ≤ max 1 (max local_section_transform_1 lie_word_bound_condition) := (le_max_left _ _).trans (le_max_right _ _)
      have hK0 : (0 : ℝ) ≤ max 1 (max local_section_transform_1 lie_word_bound_condition) := le_trans zero_le_one (le_max_left _ _)
      calc (s.card : ℝ) ≤ local_section_transform_1 * (j : ℝ) ^ (g * (g + 1) / 2) := h
        _ ≤ max 1 (max local_section_transform_1 lie_word_bound_condition) * (j : ℝ) ^ (g * (g + 1) / 2) :=
            mul_le_mul_of_nonneg_right hK h_le_639
        _ ≤ _ := mul_le_mul_of_nonneg_left hj1 hK0
  · have h := hKC j l hl s hs (bihomogeneous_evaluation_independence hM hl int_109 s hs hli)
    have hK : lie_word_bound_condition ≤ max 1 (max local_section_transform_1 lie_word_bound_condition) := (le_max_right _ _).trans (le_max_right _ _)
    calc (s.card : ℝ) ≤ lie_word_bound_condition * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := h
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by linarith)

end w_arith.AbelianHeights_1
