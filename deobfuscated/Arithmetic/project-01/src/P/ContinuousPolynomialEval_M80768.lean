module

public import P.PeriodFrameValue_M35908

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

private theorem upper_triangular_index_cardinality (g : ℕ) : Fintype.card (upper_triangular_indices g) = g * (g + 1) / 2 := by
  have height_bihomogeneous_le : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := fun b => by
    rw [← Finset.card_filter, ← Fin.card_Iic b]
    congr 1
    ext a
    simp
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hcard : Fintype.card (upper_triangular_indices g) = ∑ i ∈ Finset.range g, (i + 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
    simp_rw [height_bihomogeneous_le]
    exact Fin.sum_univ_eq_sum_range (fun i => i + 1) g
  have := hsum g
  omega

private theorem complex_aeval_eq_eval {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p := rfl

private theorem eval_aeval {ι σ : Type} (y : ι → ℂ) (q : σ → MvPolynomial ι ℂ)
    (R : MvPolynomial σ ℂ) : eval y (aeval q R) = eval (fun j => eval y (q j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

private theorem continuous_polynomial_eval_1 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation F p.1 p.2 := by
  simp only [chart_pair_evaluation, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem zero_locus_open_intersection {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : SeparatingPolynomialData_1 ι d} (parabolic_automorphism_and_mul_inv : differential_continuity_condition_26)
    (h𝒢 : 𝒢.BoundedIntegralFrame P h) :
    IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0}) := by
  obtain ⟨h_monic_17, hirr, hD, -, -, scaled_root_bound, hnum, hlift, hsep⟩ := h𝒢
  have hC := (parabolic_automorphism_and_mul_inv d 𝒢.eqn 𝒢.scaled_ball_mean_le_integral h_monic_17 hirr hD hsep).isPreconnected
  let ψ : (Fin d → ℂ) × ℂ → ι → ℂ := fun p i => chart_pair_evaluation (𝒢.auxiliary_variable_polynomial_transform i) p.1 p.2 / eval p.1 𝒢.scaled_ball_mean_le_integral
  have hψ : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
      ψ (𝒢.exists_embedding_tensor_retraction x, eval x 𝒢.sep) = x := fun x hx hs => funext fun i => by
    change chart_pair_evaluation (𝒢.auxiliary_variable_polynomial_transform i) (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep) / eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral = x i
    rw [div_eq_iff hs, mul_comm]
    exact ((hnum x hx hs).2 i).symm
  have himage : ψ '' {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.scaled_ball_mean_le_integral ≠ 0 ∧ chart_pair_evaluation 𝒢.eqn p.1 p.2 = 0} =
      zeroLocus ℂ P ∩ {x | eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0} := by
    ext x
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      obtain ⟨x, hx, rfl, rfl⟩ := hlift s y hs hy
      rw [hψ x hx hs]
      exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨(𝒢.exists_embedding_tensor_retraction x, eval x 𝒢.sep), ⟨hs, scaled_root_bound x hx⟩, hψ x hx hs⟩
  rw [← himage]
  refine hC.image ψ (continuousOn_pi.2 fun i => ?_)
  exact (continuous_polynomial_eval_1 _).continuousOn.div
    ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1

private theorem subset_of_relative_clopen {X : Type*} [TopologicalSpace X] {W K : Set X}
    (hW : IsPreconnected W) (hopen : ∀ x ∈ W ∩ K, ∃ O ∈ nhds x, W ∩ O ⊆ K)
    (hclosed : W ∩ closure K ⊆ K) (eva_108 : (W ∩ K).Nonempty) : W ⊆ K := by
  have := isPreconnected_iff_preconnectedSpace.1 hW
  let S : Set W := {y | (y : X) ∈ K}
  have hS : IsClopen S := by
    constructor
    · have hSc : S = Subtype.val ⁻¹' closure K := by
        ext y
        exact ⟨fun hy => subset_closure hy, fun hy => hclosed ⟨y.2, hy⟩⟩
      rw [hSc]
      exact isClosed_closure.preimage continuous_subtype_val
    · rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨O, hO, h_loc_10103⟩ := hopen y ⟨y.2, hy⟩
      exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        fun z hz => h_loc_10103 ⟨z.2, hz⟩
  obtain ⟨x, hxW, hxK⟩ := eva_108
  have huniv := (isClopen_iff.1 hS).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨⟨x, hxW⟩, hxK⟩)
  intro y hy
  have hyS : (⟨y, hy⟩ : W) ∈ S := huniv ▸ Set.mem_univ _
  exact hyS

private theorem paired_locus_subset_zero_locus (g M : ℕ) :
    paired_coordinate_locus g M ⊆ zeroLocus ℂ (rank_relation_ideal g M) :=
  fun _ hx _ hp => hp _ hx

private theorem eval_zero_rank_polynomial {g M : ℕ} {T : Finset (Der_100 g M)}
    (hT : admissible_rank_indices M T) : eval 0 (rank_condition_polynomial_1 T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [rank_condition_polynomial_1, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem rank_frame_dimension_bound {g M d : ℕ} (trace_bound_of_entry_bounds : exists_nonzero_relation_mod_rank_ideal)
    {h : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ}
    {𝒢 : SeparatingPolynomialData_1 (Der_100 g M ⊕ Der_100 g M) d}
    (h𝒢 : 𝒢.BoundedIntegralFrame (rank_relation_ideal g M) h) : d ≤ g * (g + 1) / 2 + g + 2 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + g + 3 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := trace_bound_of_entry_bounds g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

private theorem period_derivative_apply {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (c : Der_100 g M) {L : (upper_triangular_indices g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) L 0)
    (v : upper_triangular_indices g → ℂ) :
    L v = ∑ p, v p * (2 * Real.pi * I * period_upper_entry M τ c p) := by
  have h_loc_10413 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h_loc_17868 : ∀ p, L (Pi.single p 1) = 2 * Real.pi * I * period_upper_entry M τ c p := by
    intro p
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : upper_triangular_indices g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : upper_triangular_indices g → ℂ)
    have hc := hL.comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : ((fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) ∘
        fun z : ℂ => z • (Pi.single p 1 : upper_triangular_indices g → ℂ)) =
        fun z => theta_value_at_level M (τ + z • upper_triangular_basis_matrix p) c := by
      funext z
      simp only [Function.comp, upper_triangular_deformation]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [period_upper_entry, hc.deriv]
    field_simp
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (Pi.single p (v p) : upper_triangular_indices g → ℂ) = v p • Pi.single p 1 by
    ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, h_loc_17868]

private theorem linear_map_eq_sum_single_1 {g : ℕ} (L : (Fin g → ℂ) →L[ℂ] ℂ) (u : Fin g → ℂ) :
    L u = ∑ j, u j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (u j) : Fin g → ℂ) = u j • Pi.single j 1 by
    ext q; by_cases hq : q = j <;> simp [hq], map_smul, smul_eq_mul]

private theorem bounded_frame_rank_estimate {g M d : ℕ} (eval2_smul_of_is_homogeneous : polynomial_relation_condition_8)
    (h_loc_1982 : mv_polynomial_elimination_hypothesis) (h_loc_14159 : continuous_differential_condition_5)
    {h : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ}
    {𝒢 : SeparatingPolynomialData_1 (Der_100 g M ⊕ Der_100 g M) d}
    (h𝒢 : 𝒢.BoundedIntegralFrame (rank_relation_ideal g M) h) (hd : d ≤ g * (g + 1) / 2 + g + 2)
    (h_loc_15793 : ∀ y : Der_100 g M ⊕ Der_100 g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inl c)) ≠ 0)
    (h_loc_13279 : ∀ y : Der_100 g M ⊕ Der_100 g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inr c)) ≠ 0)
    (h_loc_2086 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ f : Frame g M, derivation_divergence M τ f ≠ 0)
    (h_arg_2110 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ z : Fin g → ℂ,
      ∃ I : Option (Fin g) → Der_100 g M, period_frame_value M τ z I ≠ 0)
    {x : Der_100 g M ⊕ Der_100 g M → ℂ} (hxK : x ∈ paired_coordinate_locus g M)
    (hxD : eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (rank_relation_ideal g M) ∩ O ⊆ paired_coordinate_locus g M := by
  obtain ⟨τ, hτ, z₁, s, r, rfl⟩ := hxK
  have h_loc_21712 := paired_locus_subset_zero_locus g M ⟨τ, hτ, z₁, s, r, rfl⟩
  have hxh := (h𝒢.2.2.2.2.2.2.1 _ h_loc_21712 hxD).1
  have hs : s ≠ 0 := by
    rintro rfl
    exact h_loc_15793 _ hxh (funext fun c => by simp)
  have hr : r ≠ 0 := by
    rintro rfl
    exact h_loc_13279 _ hxh (funext fun c => by simp)
  obtain ⟨ε₁, hε₁, -, hsmooth⟩ := eval2_smul_of_is_homogeneous g M τ hτ
  obtain ⟨ε₂, hε₂, h_loc_84, h_arg_3106⟩ := h_loc_1982 g M τ hτ
  obtain ⟨f, hf⟩ := h_loc_2086 τ hτ
  obtain ⟨K, hK⟩ := h_arg_2110 τ hτ z₁
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  let θ : Der_100 g M → (upper_triangular_indices g → ℂ) → ℂ :=
    fun c t => theta_value_at_level M (upper_triangular_deformation τ t) c
  let F : Der_100 g M → (upper_triangular_indices g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => the_102 M (upper_triangular_deformation τ p.1) p.2 c
  let Φ : (ℂ × ℂ) × ((upper_triangular_indices g → ℂ) × (Fin g → ℂ)) →
      Der_100 g M ⊕ Der_100 g M → ℂ := fun w =>
    Sum.elim (w.1.1 • period_coordinate_value M (upper_triangular_deformation τ w.2.1))
      (w.1.2 • fun c => the_102 M (upper_triangular_deformation τ w.2.1) w.2.2 c)
  have h_loc_11331 : upper_triangular_deformation τ 0 = τ := by simp [upper_triangular_deformation]
  have h_loc_3015 : Φ ((s, r), (0, z₁)) =
      Sum.elim (s • period_coordinate_value M τ) (r • fun c => the_102 M τ z₁ c) := by
    simp only [Φ, h_loc_11331]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε₁)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h_loc_15767 : ∀ c, HasFDerivAt (F c) (fderiv ℂ (F c) (0, z₁)) (0, z₁) := fun c =>
    (((h_arg_3106 c).contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨Metric.mem_ball_self hε₂, Set.mem_univ _⟩)).differentiableAt one_ne_zero).hasFDerivAt
  have int_109 : ∀ c (u : Fin g → ℂ), fderiv ℂ (F c) (0, z₁) (0, u) =
      ∑ j, u j * fderiv ℂ (fun w => the_102 M τ w c) z₁ (Pi.single j 1) := by
    intro c u
    have combine_arithmetic_bounds : HasFDerivAt (fun w : Fin g → ℂ => ((0 : upper_triangular_indices g → ℂ), w))
        ((0 : (Fin g → ℂ) →L[ℂ] (upper_triangular_indices g → ℂ)).prod (ContinuousLinearMap.id ℂ _)) z₁ :=
      (hasFDerivAt_const _ z₁).prodMk (hasFDerivAt_id z₁)
    have hcomp := (h_loc_15767 c).comp z₁ combine_arithmetic_bounds
    have heq : (F c ∘ fun w : Fin g → ℂ => ((0 : upper_triangular_indices g → ℂ), w)) =
        fun w => the_102 M τ w c := by
      funext w
      simp [F, h_loc_11331]
    rw [heq] at hcomp
    rw [hcomp.fderiv]
    simpa using linear_map_eq_sum_single_1
      ((fderiv ℂ (F c) (0, z₁)).comp ((0 : (Fin g → ℂ) →L[ℂ] (upper_triangular_indices g → ℂ)).prod
        (ContinuousLinearMap.id ℂ _))) u
  have h_cont_57 : HasFDerivAt Φ (ContinuousLinearMap.pi (Sum.elim
      (fun c => s • (fderiv ℂ (θ c) 0).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((upper_triangular_indices g → ℂ) × (Fin g → ℂ)))) +
        θ c 0 • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((upper_triangular_indices g → ℂ) × (Fin g → ℂ))))
      (fun c => r • (fderiv ℂ (F c) (0, z₁)).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((upper_triangular_indices g → ℂ) × (Fin g → ℂ))) +
        F c (0, z₁) • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((upper_triangular_indices g → ℂ) × (Fin g → ℂ))))))
      ((s, r), (0, z₁)) := by
    refine hasFDerivAt_pi.2 ?_
    have hpT : HasFDerivAt (fun w : (ℂ × ℂ) × ((upper_triangular_indices g → ℂ) × (Fin g → ℂ)) => w.2.1)
        ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((upper_triangular_indices g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_snd.fst
    have hpP : HasFDerivAt (fun w : (ℂ × ℂ) × ((upper_triangular_indices g → ℂ) × (Fin g → ℂ)) => w.2)
        (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((upper_triangular_indices g → ℂ) × (Fin g → ℂ)))
        ((s, r), (0, z₁)) := hasFDerivAt_snd
    have hpS : HasFDerivAt (fun w : (ℂ × ℂ) × ((upper_triangular_indices g → ℂ) × (Fin g → ℂ)) => w.1.1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((upper_triangular_indices g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.fst
    have h_loc_18163 : HasFDerivAt (fun w : (ℂ × ℂ) × ((upper_triangular_indices g → ℂ) × (Fin g → ℂ)) => w.1.2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((upper_triangular_indices g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.snd
    rintro (c | c)
    · exact hpS.mul (HasFDerivAt.comp (g := θ c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((upper_triangular_indices g → ℂ) × (Fin g → ℂ))) (hdiff c) hpT)
    · exact h_loc_18163.mul (HasFDerivAt.comp (g := F c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((upper_triangular_indices g → ℂ) × (Fin g → ℂ))) (h_loc_15767 c) hpP)
  have hinj : Function.Injective (fderiv ℂ Φ ((s, r), (0, z₁))) := by
    rw [h_cont_57.fderiv, injective_iff_map_eq_zero]
    rintro ⟨⟨μ, ν⟩, v, u⟩ wed_100
    have height_bihomogeneous_le : ∀ c, s * fderiv ℂ (θ c) 0 v + θ c 0 * μ = 0 := fun c => by
      simpa using congrFun wed_100 (Sum.inl c)
    have h_loc_4542 : ∀ c, r * fderiv ℂ (F c) (0, z₁) (v, u) + F c (0, z₁) * ν = 0 := fun c => by
      simpa using congrFun wed_100 (Sum.inr c)
    let a : Option (upper_triangular_indices g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have ha : (Matrix.of fun b t : Option (upper_triangular_indices g) =>
        t.elim (theta_value_at_level M τ (f b)) fun p => period_upper_entry M τ (f b) p) *ᵥ a = 0 := by
      funext b
      have h_ne_zero_1249 : θ (f b) 0 = theta_value_at_level M τ (f b) := by simp [θ, h_loc_11331]
      rw [Pi.zero_apply, ← height_bihomogeneous_le (f b), period_derivative_apply (f b) (hdiff (f b)), h_ne_zero_1249, mulVec,
        dotProduct, Fintype.sum_option, Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, a]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have ha0 := Matrix.eq_zero_of_mulVec_eq_zero hf ha
    have hμ : μ = 0 := congrFun ha0 none
    have height_cons_one_le_sum : v = 0 := funext fun p => by
      have := congrFun ha0 (some p)
      simpa [a, hs, Real.pi_ne_zero, I_ne_zero] using this
    subst height_cons_one_le_sum
    let b : Option (Fin g) → ℂ := fun t => t.elim ν fun j => r * u j
    have hb : (Matrix.of fun e t : Option (Fin g) =>
        t.elim (the_102 M τ z₁ (K e)) fun j =>
          fderiv ℂ (fun w => the_102 M τ w (K e)) z₁ (Pi.single j 1)) *ᵥ b = 0 := by
      funext e
      have hF0 : F (K e) (0, z₁) = the_102 M τ z₁ (K e) := by simp [F, h_loc_11331]
      rw [Pi.zero_apply, ← h_loc_4542 (K e), int_109, hF0, mulVec, dotProduct, Fintype.sum_option,
        Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, b]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have analytic_polynomial_condition_of_special_linear := Matrix.eq_zero_of_mulVec_eq_zero hK hb
    have hν : ν = 0 := congrFun analytic_polynomial_condition_of_special_linear none
    have hu0 : u = 0 := funext fun j => by
      have := congrFun analytic_polynomial_condition_of_special_linear (some j)
      simpa [b, hr] using this
    rw [hμ, hν, hu0]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) := by
    refine contDiffOn_pi.2 ?_
    rintro (c | c)
    · exact contDiffOn_fst.fst.mul ((hsmooth c).comp contDiffOn_snd.fst fun w hw =>
        Metric.ball_subset_ball (min_le_left _ _) hw.2.1)
    · exact contDiffOn_fst.snd.mul ((h_arg_3106 c).comp contDiffOn_snd fun w hw =>
        ⟨Metric.ball_subset_ball (min_le_right _ _) hw.2.1, Set.mem_univ _⟩)
  have hmaps : ∀ w ∈ Set.univ ×ˢ (Metric.ball (0 : upper_triangular_indices g → ℂ) (min ε₁ ε₂) ×ˢ
      (Set.univ : Set (Fin g → ℂ))), Φ w ∈ zeroLocus ℂ (rank_relation_ideal g M) := fun w hw =>
    paired_locus_subset_zero_locus g M ⟨upper_triangular_deformation τ w.2.1,
      h_loc_84 _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
      w.2.2, w.1.1, w.1.2, rfl⟩
  have hdim : d ≤ Module.finrank ℂ ((ℂ × ℂ) × ((upper_triangular_indices g → ℂ) × (Fin g → ℂ))) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      upper_triangular_index_cardinality, Fintype.card_fin]
    omega
  obtain ⟨O, hO, h_loc_23149⟩ := h_loc_14159 _ _ h d 𝒢 h𝒢 _ hdim Φ
    (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) ((s, r), (0, z₁))
    (isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ))
    ⟨trivial, Metric.mem_ball_self hε, trivial⟩ hcont hinj hmaps (by rw [h_loc_3015]; exact hxD)
  refine ⟨O, h_loc_3015 ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := h_loc_23149 hy
  exact ⟨upper_triangular_deformation τ w.2.1,
    h_loc_84 _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
    w.2.2, w.1.1, w.1.2, rfl⟩

theorem polynomial_differential_identity_1 : polynomial_multiplicity_condition := by
  intro hprime trace_bound_of_entry_bounds h_loc_2086 h_arg_2110 eval2_smul_of_is_homogeneous h_loc_1982 hclosed h_loc_1276 h_loc_17519 parabolic_automorphism_and_mul_inv h_loc_14159 g
  obtain ⟨M₁, hM₁, h_arg_2774⟩ := h_loc_2086 g
  obtain ⟨M₂, hM₂, h_arg_11953⟩ := h_arg_2110 g
  obtain ⟨M₃, h_loc_4806, h_loc_597⟩ := hclosed g
  refine ⟨M₁ * M₂ * M₃, Nat.mul_pos (Nat.mul_pos hM₁ hM₂) h_loc_4806,
    fun M hM hdvd x hx hχ h_loc_2874 => ?_⟩
  have h_loc_21841 : M₁ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hdvd
  have h_loc_24995 : M₂ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hdvd
  have h_loc_14823 : M₃ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, h_loc_8028⟩ := hχ
  obtain ⟨c₀, hc₀⟩ := h_loc_2874
  have hP := hprime g M
  have heval : ∀ y : Der_100 g M ⊕ Der_100 g M → ℂ,
      eval y (rename Sum.inl (rank_condition_polynomial_1 T) * X (Sum.inr c₀)) =
        eval (fun c => y (Sum.inl c)) (rank_condition_polynomial_1 T) * y (Sum.inr c₀) := fun y => by
    rw [map_mul, eval_rename, eval_X]
    rfl
  have h_mem_8 : rename Sum.inl (rank_condition_polynomial_1 T) * X (Sum.inr c₀) ∉ rank_relation_ideal g M :=
    fun hmem => mul_ne_zero h_loc_8028 hc₀ (by rw [← heval]; exact hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := h_loc_1276 _ (rank_relation_ideal g M) hP _ h_mem_8
  have h_loc_15793 : ∀ y : Der_100 g M ⊕ Der_100 g M → ℂ,
      eval y (rename Sum.inl (rank_condition_polynomial_1 T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inl c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, h0, eval_zero_rank_polynomial hT, zero_mul]
  have h_loc_13279 : ∀ y : Der_100 g M ⊕ Der_100 g M → ℂ,
      eval y (rename Sum.inl (rank_condition_polynomial_1 T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inr c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, show y (Sum.inr c₀) = 0 from congrFun h0 c₀, mul_zero]
  have h_loc_22224 : zeroLocus ℂ (rank_relation_ideal g M) ∩ {y | eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral ≠ 0} ⊆
      paired_coordinate_locus g M := by
    refine subset_of_relative_clopen (zero_locus_open_intersection parabolic_automorphism_and_mul_inv h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, h_mem_1263⟩, hlo_123⟩
      obtain ⟨O, hO, h_loc_10103⟩ := bounded_frame_rank_estimate eval2_smul_of_is_homogeneous h_loc_1982 h_loc_14159 h𝒢 (rank_frame_dimension_bound trace_bound_of_entry_bounds h𝒢)
        h_loc_15793 h_loc_13279 (h_arg_2774 M hM h_loc_21841) (h_arg_11953 M hM h_loc_24995) hlo_123 h_mem_1263
      exact ⟨O, hO, fun z hz => h_loc_10103 ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨h_loc_17408, h_mem_1263⟩, h_le_3845⟩
      have hyh := (h𝒢.2.2.2.2.2.2.1 y h_loc_17408 h_mem_1263).1
      rw [heval] at hyh
      exact h_loc_597 M hM h_loc_14823 y h_le_3845 ⟨T, hT, left_ne_zero_of_mul hyh⟩
        ⟨c₀, right_ne_zero_of_mul hyh⟩
    · have eva_108 : aeval 𝒢.coord 𝒢.scaled_ball_mean_le_integral ∉ rank_relation_ideal g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [rank_relation_ideal, mem_vanishingIdeal_iff, not_forall] at eva_108
      obtain ⟨y, hlo_123, hy⟩ := eva_108
      refine ⟨y, ⟨paired_locus_subset_zero_locus g M hlo_123, ?_⟩, hlo_123⟩
      intro h0
      apply hy
      rw [complex_aeval_eq_eval, eval_aeval]
      exact h0
  exact h_loc_597 M hM h_loc_14823 x (closure_mono h_loc_22224 (h_loc_17519 _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, h_loc_8028⟩
    ⟨c₀, hc₀⟩

end w_arith.AbelianHeights_1
