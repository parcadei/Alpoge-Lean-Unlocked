module

public import P.ThetaFrameLocus_M78757

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Topology

variable {g : ℕ}

private theorem upper_triangular_index_cardinality (g : ℕ) : Fintype.card (upper_triangular_indices g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2}),
    Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem deformation_zero (τ : Matrix (Fin g) (Fin g) ℂ) : upper_triangular_deformation τ 0 = τ := by
  simp [upper_triangular_deformation]

private theorem continuous_polynomial_eval_1 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation F p.1 p.2 := by
  simp only [chart_pair_evaluation, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem admissible_indices_nonempty {M : ℕ} {T : Finset (Der_100 g M)}
    (hT : admissible_rank_indices M T) : T.Nonempty := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun _ => by simp)
  exact ⟨c, hc⟩

private theorem matrix_locus_subset_zero_locus (g M : ℕ) :
    theta_frame_locus g M ⊆ zeroLocus ℂ (frame_relation_ideal g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem complex_aeval_eq_eval {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p :=
  rfl

private theorem eval_coordinate_substitution_1 {ι : Type} {d : ℕ} (𝒢 : SeparatingPolynomialData_1 ι d) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval 𝒢.coord R) = eval (𝒢.exists_embedding_tensor_retraction x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]; rfl

private def theta_frame_function (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : ℂ × (upper_triangular_indices g → ℂ)) : Der_100 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => w.1 * theta_value_at_level M (upper_triangular_deformation τ w.2) c)
    (fun f => w.1 ^ matrix_size_bound_3 g * derivation_divergence M (upper_triangular_deformation τ w.2) f)

private theorem period_linear_map_single {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {c : Der_100 g M}
    {L : (upper_triangular_indices g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) L 0) (p : upper_triangular_indices g) :
    L (Pi.single p 1) = 2 * Real.pi * I * period_upper_entry M τ c p := by
  have h_loc_17868 : (fun t : ℂ => theta_value_at_level M (τ + t • upper_triangular_basis_matrix p) c) =
      (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : upper_triangular_indices g → ℂ) := by
    funext t
    simp [upper_triangular_deformation, Pi.single_apply, ite_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : upper_triangular_indices g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : upper_triangular_indices g → ℂ)
  have h2 : HasFDerivAt (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) L
      ((fun t : ℂ => t • (Pi.single p 1 : upper_triangular_indices g → ℂ)) 0) := by
    simpa using hL
  have hd := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [← h_loc_17868] at hd
  have h_loc_10413 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [period_upper_entry, hd.deriv, mul_div_cancel₀ _ h_loc_10413]

private theorem theta_deformation_derivative {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {c : Der_100 g M}
    (hθ : DifferentiableAt ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) 0)
    (v : upper_triangular_indices g → ℂ) :
    fderiv ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * period_upper_entry M τ c p) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← period_linear_map_single hθ.hasFDerivAt p, ← smul_eq_mul, ← map_smul]
  congr 1
  ext q
  by_cases h : q = p
  · subst h; simp
  · simp [h]

private theorem theta_parameter_chain_rule {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {s : ℂ} (hs : s ≠ 0) {f : Frame g M} (hf : derivation_divergence M τ f ≠ 0)
    (hθ : ∀ c, DifferentiableAt ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) 0)
    (hΦ : DifferentiableAt ℂ (theta_frame_function M τ) (s, 0)) :
    Function.Injective (fderiv ℂ (theta_frame_function M τ) (s, 0)) := by
  set L := fderiv ℂ (theta_frame_function M τ) (s, 0)
  have hcomp : ∀ (c : Der_100 g M) (u : ℂ × (upper_triangular_indices g → ℂ)),
      L u (Sum.inl c) = s * ∑ p, u.2 p * (2 * Real.pi * I * period_upper_entry M τ c p) +
        theta_value_at_level M τ c * u.1 := by
    intro c u
    have h1 : HasFDerivAt (fun w : ℂ × (upper_triangular_indices g → ℂ) =>
        w.1 * theta_value_at_level M (upper_triangular_deformation τ w.2) c)
        ((ContinuousLinearMap.proj (Sum.inl c)).comp L) (s, 0) :=
      hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    have hd : HasFDerivAt (fun w : ℂ × (upper_triangular_indices g → ℂ) =>
        theta_value_at_level M (upper_triangular_deformation τ w.2) c)
        ((fderiv ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) 0).comp
          (ContinuousLinearMap.snd ℂ ℂ (upper_triangular_indices g → ℂ))) (s, 0) :=
      by
        have hsnd : HasFDerivAt (Prod.snd : ℂ × (upper_triangular_indices g → ℂ) → upper_triangular_indices g → ℂ)
            (ContinuousLinearMap.snd ℂ ℂ (upper_triangular_indices g → ℂ)) (s, 0) := hasFDerivAt_snd
        have h_loc_10794 : HasFDerivAt (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c)
            (fderiv ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) 0)
            (Prod.snd ((s, 0) : ℂ × (upper_triangular_indices g → ℂ))) := (hθ c).hasFDerivAt
        exact h_loc_10794.comp _ hsnd
    have h2 := (hasFDerivAt_fst (p := ((s, 0) : ℂ × (upper_triangular_indices g → ℂ)))).mul hd
    have h3 := congrArg (fun A => A u) (h1.unique h2)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, deformation_zero] at h3
    rw [h3, theta_deformation_derivative (hθ c)]
  have h_loc_10413 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (upper_triangular_indices g) → ℂ := fun t => t.elim u.1 fun p => s * (2 * Real.pi * I) * u.2 p
  have dif_105 : (Matrix.of fun a t : Option (upper_triangular_indices g) =>
      t.elim (theta_value_at_level M τ (f a)) fun p => period_upper_entry M τ (f a) p).det ≠ 0 := hf
  have h_loc_2200 : (Matrix.of fun a t : Option (upper_triangular_indices g) =>
      t.elim (theta_value_at_level M τ (f a)) fun p => period_upper_entry M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := hcomp (f a) u
    rw [hu] at h
    have hsum : ∑ p, period_upper_entry M τ (f a) p * (s * (2 * Real.pi * I) * u.2 p) =
        s * ∑ p, u.2 p * (2 * Real.pi * I * period_upper_entry M τ (f a) p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h + hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero dif_105 h_loc_2200
  refine Prod.ext (congrFun hw none) (funext fun p => ?_)
  have hp : s * (2 * Real.pi * I) * u.2 p = 0 := congrFun hw (some p)
  exact (mul_eq_zero.1 hp).resolve_left (mul_ne_zero hs h_loc_10413)

private theorem separating_polynomial_rank_bound {M : ℕ}
    (h_loc_18529 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ f : Frame g M, derivation_divergence M τ f ≠ 0)
    (hθ : polynomial_relation_condition_8) (hW : polynomial_relation_condition_54) (h_loc_392 : continuous_differential_condition_5)
    {T : Finset (Der_100 g M)} (hT : admissible_rank_indices M T) {d : ℕ}
    (𝒢 : SeparatingPolynomialData_1 (Der_100 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.BoundedIntegralFrame (frame_relation_ideal g M) (rename Sum.inl (rank_condition_polynomial_1 T)))
    (hd : d ≤ g * (g + 1) / 2 + 1) {y : Der_100 g M ⊕ Frame g M → ℂ}
    (hy : y ∈ theta_frame_locus g M) (hD : eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral ≠ 0) :
    ∃ O ∈ 𝓝 y, zeroLocus ℂ (frame_relation_ideal g M) ∩ O ⊆ theta_frame_locus g M := by
  have hy0 := matrix_locus_subset_zero_locus g M hy
  have hh := (h𝒢.2.2.2.2.2.2.1 y hy0 hD).1
  obtain ⟨τ, hτ, s, rfl⟩ := hy
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := admissible_indices_nonempty hT
    apply hh
    rw [eval_rename, rank_condition_polynomial_1, map_prod]
    exact Finset.prod_eq_zero hc (by simp)
  obtain ⟨ε₁, hε₁, hS₁, hC₁⟩ := hθ g M τ hτ
  obtain ⟨ε₂, hε₂, -, hC₂⟩ := hW g M τ hτ
  obtain ⟨f, hf⟩ := h_loc_18529 τ hτ
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set V : Set (ℂ × (upper_triangular_indices g → ℂ)) := Set.univ ×ˢ Metric.ball 0 ε
  have hV : IsOpen V := isOpen_univ.prod Metric.isOpen_ball
  have hw₀ : ((s, 0) : ℂ × (upper_triangular_indices g → ℂ)) ∈ V := ⟨trivial, Metric.mem_ball_self hε⟩
  have hV₁ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : upper_triangular_indices g → ℂ) ε₁ :=
    fun w hw => Metric.ball_subset_ball (min_le_left _ _) hw.2
  have hV₂ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : upper_triangular_indices g → ℂ) ε₂ :=
    fun w hw => Metric.ball_subset_ball (min_le_right _ _) hw.2
  have hcone : ∀ w ∈ V, theta_frame_function M τ w ∈ theta_frame_locus g M :=
    fun w hw => ⟨_, hS₁ w.2 (mem_ball_zero_iff.1 (hV₁ w hw)), w.1, rfl⟩
  have hsmooth : ContDiffOn ℂ 1 (theta_frame_function M τ) V := by
    refine contDiffOn_pi.2 fun i => ?_
    cases i with
    | inl c =>
      exact contDiffOn_fst.mul ((hC₁ c).comp contDiffOn_snd hV₁)
    | inr f' =>
      exact (contDiffOn_fst.pow _).mul ((hC₂ f').comp contDiffOn_snd hV₂)
  have hball : Metric.ball (0 : upper_triangular_indices g → ℂ) ε₁ ∈ 𝓝 0 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁)
  have hθ₀ : ∀ c, DifferentiableAt ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) 0 :=
    fun c => ((hC₁ c).differentiableOn one_ne_zero 0 (Metric.mem_ball_self hε₁)).differentiableAt
      hball
  have hΦ : DifferentiableAt ℂ (theta_frame_function M τ) (s, 0) :=
    (hsmooth.differentiableOn one_ne_zero _ hw₀).differentiableAt (hV.mem_nhds hw₀)
  have com_102 : theta_frame_function M τ (s, 0) = Sum.elim (fun c => s * theta_value_at_level M τ c)
      (fun f => s ^ matrix_size_bound_3 g * derivation_divergence M τ f) := by
    simp only [theta_frame_function, deformation_zero]
  have hdim : d ≤ Module.finrank ℂ (ℂ × (upper_triangular_indices g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      upper_triangular_index_cardinality]
    omega
  obtain ⟨O, hO, h_loc_23149⟩ := h_loc_392 _ _ _ d 𝒢 h𝒢 (ℂ × (upper_triangular_indices g → ℂ)) hdim
    (theta_frame_function M τ) V (s, 0) hV hw₀ hsmooth
    (theta_parameter_chain_rule hs hf hθ₀ hΦ)
    (fun w hw => matrix_locus_subset_zero_locus g M (hcone w hw)) (by rwa [com_102])
  rw [com_102] at hO
  refine ⟨O, hO, fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := h_loc_23149 hz
  rw [← hwz]
  exact hcone w hw

private theorem frame_dimension_le (h_arg_8683 : uniform_growth_condition_2) {M : ℕ}
    {h : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ} {d : ℕ}
    (𝒢 : SeparatingPolynomialData_1 (Der_100 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.BoundedIntegralFrame (frame_relation_ideal g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hlt
  have hle : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, h_inj_100⟩ := h_arg_8683 g M fun i => 𝒢.coord (Fin.castLE hle i)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) ?_
  · exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact h_inj_100

private theorem exists_admissible_rank_indices {M : ℕ}
    (h_loc_18529 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ f : Frame g M, derivation_divergence M τ f ≠ 0)
    (h_arg_8683 : uniform_growth_condition_2) (hθ : polynomial_relation_condition_8) (hW : polynomial_relation_condition_54)
    (h_le_1259 : ∀ x ∈ closure (theta_frame_locus g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
        eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) → x ∈ theta_frame_locus g M)
    (h_loc_12739 : differential_continuity_condition_26) (h_loc_392 : continuous_differential_condition_5)
    {T : Finset (Der_100 g M)} (hT : admissible_rank_indices M T) {d : ℕ}
    (𝒢 : SeparatingPolynomialData_1 (Der_100 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.BoundedIntegralFrame (frame_relation_ideal g M) (rename Sum.inl (rank_condition_polynomial_1 T))) :
    zeroLocus ℂ (frame_relation_ideal g M) ∩ {y | eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral ≠ 0} ⊆
      theta_frame_locus g M := by
  have hd := frame_dimension_le h_arg_8683 𝒢 h𝒢
  obtain ⟨h_monic_17, hirr, hD0, hind, -, h_lt_1145, hnum, hsurj, hsep⟩ := id h𝒢
  set AuxiliaryPolynomialBounds := {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.scaled_ball_mean_le_integral ≠ 0 ∧ chart_pair_evaluation 𝒢.eqn p.1 p.2 = 0}
  have hconn : IsConnected AuxiliaryPolynomialBounds := h_loc_12739 d 𝒢.eqn 𝒢.scaled_ball_mean_le_integral h_monic_17 hirr hD0 hsep
  have : ConnectedSpace AuxiliaryPolynomialBounds := isConnected_iff_connectedSpace.1 hconn
  let inv : (Fin d → ℂ) × ℂ → Der_100 g M ⊕ Frame g M → ℂ :=
    fun p i => chart_pair_evaluation (𝒢.auxiliary_variable_polynomial_transform i) p.1 p.2 / eval p.1 𝒢.scaled_ball_mean_le_integral
  have hinv : ∀ y ∈ zeroLocus ℂ (frame_relation_ideal g M), eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
      inv (𝒢.exists_embedding_tensor_retraction y, eval y 𝒢.sep) = y := by
    intro y hy hD
    funext i
    change chart_pair_evaluation (𝒢.auxiliary_variable_polynomial_transform i) (𝒢.exists_embedding_tensor_retraction y) (eval y 𝒢.sep) / eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral = y i
    rw [← (hnum y hy hD).2 i, mul_div_cancel_left₀ _ hD]
  have hcov : ∀ p ∈ AuxiliaryPolynomialBounds, inv p ∈ zeroLocus ℂ (frame_relation_ideal g M) ∧
      𝒢.exists_embedding_tensor_retraction (inv p) = p.1 := by
    rintro ⟨t, u⟩ ⟨hD, hF⟩
    obtain ⟨y, hy, hc, hs⟩ := hsurj t u hD hF
    subst hc hs
    rw [hinv y hy hD]
    exact ⟨hy, rfl⟩
  have hcont : Continuous fun p : AuxiliaryPolynomialBounds => inv p.1 :=
    continuous_pi fun i => ((continuous_polynomial_eval_1 _).comp continuous_subtype_val).div
      ((MvPolynomial.continuous_eval _).comp (continuous_fst.comp continuous_subtype_val))
      fun p => p.2.1
  let S : Set AuxiliaryPolynomialBounds := {p | inv p.1 ∈ theta_frame_locus g M}
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have h1 : inv p.1 ∈ closure (theta_frame_locus g M) := hcont.closure_preimage_subset _ hp
    obtain ⟨hz, hc⟩ := hcov p.1 p.2
    have hh := (hnum _ hz (by rw [hc]; exact p.2.1)).1
    rw [eval_rename] at hh
    exact h_le_1259 _ h1 ⟨T, hT, hh⟩
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨-, hc⟩ := hcov p.1 p.2
    obtain ⟨O, hO, h_loc_23149⟩ := separating_polynomial_rank_bound h_loc_18529 hθ hW h_loc_392 hT 𝒢 h𝒢 hd hp
      (by rw [hc]; exact p.2.1)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hO] with q hq
    exact h_loc_23149 ⟨(hcov q.1 q.2).1, hq⟩
  have eva_108 : S.Nonempty := by
    have hnot := hind 𝒢.scaled_ball_mean_le_integral hD0
    simp only [frame_relation_ideal, mem_vanishingIdeal_iff, not_forall] at hnot
    obtain ⟨z, hz, h_loc_5154⟩ := hnot
    rw [complex_aeval_eq_eval, eval_coordinate_substitution_1] at h_loc_5154
    have h_loc_8439 := matrix_locus_subset_zero_locus g M hz
    refine ⟨⟨(𝒢.exists_embedding_tensor_retraction z, eval z 𝒢.sep), h_loc_5154, h_lt_1145 z h_loc_8439⟩, ?_⟩
    change inv (𝒢.exists_embedding_tensor_retraction z, eval z 𝒢.sep) ∈ theta_frame_locus g M
    rw [hinv z h_loc_8439 h_loc_5154]
    exact hz
  have hS : S = Set.univ := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left eva_108.ne_empty
  rintro y ⟨hy, h_mem_1263⟩
  have hmem : (⟨(𝒢.exists_embedding_tensor_retraction y, eval y 𝒢.sep), h_mem_1263, h_lt_1145 y hy⟩ : AuxiliaryPolynomialBounds) ∈ S := hS ▸ Set.mem_univ _
  change inv (𝒢.exists_embedding_tensor_retraction y, eval y 𝒢.sep) ∈ theta_frame_locus g M at hmem
  rwa [hinv y hy h_mem_1263] at hmem

theorem polynomial_differential_condition_9 : polynomial_family_condition_4 := by
  intro h_loc_9444 h_arg_8683 h_arg_13492 hθ hW h_arg_4890 h_loc_3149 h_loc_14094 h_loc_12739 h_loc_392 g
  obtain ⟨M₁, hM₁, h_loc_18529⟩ := h_arg_13492 g
  obtain ⟨M₂, hM₂, h_le_1259⟩ := h_arg_4890 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM height_ratio_le x hx ⟨T, hT, hχ⟩ => ?_⟩
  have h_loc_20244 := h_le_1259 M hM (dvd_trans (dvd_mul_left _ _) height_ratio_le)
  refine h_loc_20244 x ?_ ⟨T, hT, hχ⟩
  have hh : rename Sum.inl (rank_condition_polynomial_1 T) ∉ frame_relation_ideal g M := by
    intro hmem
    have h0 := hx _ hmem
    rw [complex_aeval_eq_eval, eval_rename] at h0
    exact hχ h0
  obtain ⟨d, 𝒢, h𝒢⟩ := h_loc_3149 _ _ (h_loc_9444 g M) _ hh
  exact closure_mono (exists_admissible_rank_indices
    (h_loc_18529 M hM (dvd_trans (dvd_mul_right _ _) height_ratio_le)) h_arg_8683 hθ hW h_loc_20244 h_loc_12739 h_loc_392 hT 𝒢 h𝒢)
    (h_loc_14094 _ _ _ d 𝒢 (h_loc_9444 g M) h𝒢 hx)

end w_arith.AbelianHeights_1
