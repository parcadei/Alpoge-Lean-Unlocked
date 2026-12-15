module

public import P.PairedCoordinateMap_M60257

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem deformation_zero (τ : Matrix (Fin g) (Fin g) ℂ) : upper_triangular_deformation τ 0 = τ := by
  simp [upper_triangular_deformation]

private theorem apply_eq_sum_single_1 {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : (ι → ℂ) →L[ℂ] ℂ) (v : ι → ℂ) : D v = ∑ j, v j * D (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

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

private theorem paired_coordinate_inl (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M) :
    (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => paired_coordinate_map M τ w (Sum.inl c)) =
      fun w => w.2.2.1 * theta_value_at_level M (upper_triangular_deformation τ w.1) c := by
  funext w
  simp only [paired_coordinate_map, paired_theta_evaluation, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, period_coordinate_value]

private theorem paired_coordinate_inr (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M) :
    (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => paired_coordinate_map M τ w (Sum.inr c)) =
      fun w => w.2.2.2 * the_102 M (upper_triangular_deformation τ w.1) w.2.1 c := by
  funext w
  simp only [paired_coordinate_map, paired_theta_evaluation, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]

private theorem cont_diff_on_paired_coordinate {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ}
    (hC : ∀ c : Der_100 g M, ContDiffOn ℂ 1
      (fun p : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) => the_102 M (upper_triangular_deformation τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ)) :
    ContDiffOn ℂ 1 (paired_coordinate_map M τ) (Metric.ball 0 ε ×ˢ Set.univ) := by
  refine contDiffOn_pi.2 fun i => ?_
  have hs : ContDiffOn ℂ 1 (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  have hr : ContDiffOn ℂ 1 (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  cases i with
  | inl c =>
    rw [paired_coordinate_inl]
    have hmaps : Set.MapsTo
        (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        theta_value_at_level M (upper_triangular_deformation τ w.1) c)
        (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def, theta_value_at_level] using (hC c).comp hp hmaps
    exact hs.mul hθ
  | inr c =>
    rw [paired_coordinate_inr]
    have hmaps : Set.MapsTo
        (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        the_102 M (upper_triangular_deformation τ w.1) w.2.1 c)
        (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def] using (hC c).comp hp hmaps
    exact hr.mul hθ

private theorem theta_deformation_regular {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {z₀ : Fin g → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hC : ∀ c : Der_100 g M, ContDiffOn ℂ 1
      (fun p : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) => the_102 M (upper_triangular_deformation τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ))
    {f : Frame g M} (hf : derivation_divergence M τ f ≠ 0)
    {J : Option (Fin g) → Der_100 g M} (blo_104 : period_frame_value M τ z₀ J ≠ 0) :
    Function.Injective (fderiv ℂ (paired_coordinate_map M τ) (0, z₀, 1, 1)) := by
  set w₀ : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (0, z₀, 1, 1)
  have hopen : IsOpen (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ
      (Set.univ : Set (Fin g → ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hφ : ∀ (c : Der_100 g M) (z : Fin g → ℂ), DifferentiableAt ℂ
      (fun p : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) => the_102 M (upper_triangular_deformation τ p.1) p.2 c)
      (0, z) := fun c z =>
    ((hC c).differentiableOn one_ne_zero _ ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (hopen.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have h_loc_7629 : IsOpen (Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hΦ : DifferentiableAt ℂ (paired_coordinate_map M τ) w₀ :=
    ((cont_diff_on_paired_coordinate hC).differentiableOn one_ne_zero _
      ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (h_loc_7629.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have hψ : ∀ c : Der_100 g M,
      DifferentiableAt ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) 0 := fun c => by
    have h_loc_7251 : DifferentiableAt ℂ (fun t : upper_triangular_indices g → ℂ => (t, (0 : Fin g → ℂ))) 0 := by
      fun_prop
    have h := (hφ c 0).comp (0 : upper_triangular_indices g → ℂ) h_loc_7251
    simpa only [Function.comp_def, id_eq, theta_value_at_level] using h
  set L := fderiv ℂ (paired_coordinate_map M τ) w₀
  have hs : HasFDerivAt (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have hr : HasFDerivAt (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have h_loc_7232 : HasFDerivAt (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
      ((ContinuousLinearMap.fst ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ :=
    ((ContinuousLinearMap.fst ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))).hasFDerivAt
  have coefficient_norm_4 : ∀ (u : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : Der_100 g M),
      L u (Sum.inl c) = fderiv ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) 0 u.1 +
        theta_value_at_level M τ c * u.2.2.1 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    rw [paired_coordinate_inl] at h1
    have h_ne_zero_999 : HasFDerivAt (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c)
        (fderiv ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) 0) w₀.1 := (hψ c).hasFDerivAt
    have hfst : HasFDerivAt (Prod.fst : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ → _)
        (ContinuousLinearMap.fst ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ := hasFDerivAt_fst
    have has_matrix_derivative_at_ratio := h_ne_zero_999.comp w₀ hfst
    have hd : HasFDerivAt (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        theta_value_at_level M (upper_triangular_deformation τ w.1) c)
        ((fderiv ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) 0).comp
          (ContinuousLinearMap.fst ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ := by
      simpa only [Function.comp_def] using has_matrix_derivative_at_ratio
    have h3 := congrArg (fun A => A u) (h1.unique (hs.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, w₀, deformation_zero, one_mul] at h3
    rw [h3]
  have hL2 : ∀ (u : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : Der_100 g M),
      L u (Sum.inr c) = fderiv ℂ (fun p : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) =>
        the_102 M (upper_triangular_deformation τ p.1) p.2 c) (0, z₀) (u.1, u.2.1) +
        the_102 M τ z₀ c * u.2.2.2 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inr c)
    rw [paired_coordinate_inr] at h1
    have has_matrix_derivative_at_ratio := (hφ c z₀).hasFDerivAt.comp w₀ h_loc_7232
    have hd : HasFDerivAt (fun w : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        the_102 M (upper_triangular_deformation τ w.1) w.2.1 c)
        ((fderiv ℂ (fun p : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) =>
          the_102 M (upper_triangular_deformation τ p.1) p.2 c) (0, z₀)).comp
          ((ContinuousLinearMap.fst ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
            (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
              ContinuousLinearMap.snd ℂ (upper_triangular_indices g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)))) w₀ := by
      simpa only [Function.comp_def] using has_matrix_derivative_at_ratio
    have h3 := congrArg (fun A => A u) (h1.unique (hr.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply, smul_eq_mul, w₀,
      deformation_zero, one_mul] at h3
    rw [h3]
  have hz : ∀ c : Der_100 g M, fderiv ℂ (fun z => the_102 M τ z c) z₀ =
      (fderiv ℂ (fun p : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) =>
        the_102 M (upper_triangular_deformation τ p.1) p.2 c) (0, z₀)).comp
        (ContinuousLinearMap.inr ℂ (upper_triangular_indices g → ℂ) (Fin g → ℂ)) := by
    intro c
    have h := (hφ c z₀).hasFDerivAt.comp z₀
      (ContinuousLinearMap.inr ℂ (upper_triangular_indices g → ℂ) (Fin g → ℂ)).hasFDerivAt
    have he : (fun z => the_102 M τ z c) =
        (fun p : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) =>
          the_102 M (upper_triangular_deformation τ p.1) p.2 c) ∘ Prod.mk (0 : upper_triangular_indices g → ℂ) := by
      funext z
      simp [deformation_zero]
    rw [he]
    exact h.fderiv
  have h_loc_10413 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (upper_triangular_indices g) → ℂ := fun t => t.elim u.2.2.1 fun p => 2 * Real.pi * I * u.1 p
  have h_loc_2200 : (Matrix.of fun a t : Option (upper_triangular_indices g) =>
      t.elim (theta_value_at_level M τ (f a)) fun p => period_upper_entry M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := coefficient_norm_4 u (f a)
    rw [hu, apply_eq_sum_single_1] at h
    have hsum : ∑ p, u.1 p * fderiv ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) (f a)) 0
        (Pi.single p 1) = ∑ p, period_upper_entry M τ (f a) p * (2 * Real.pi * I * u.1 p) :=
      Finset.sum_congr rfl fun p _ => by rw [period_linear_map_single (hψ (f a)).hasFDerivAt p]; ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h - hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hf h_loc_2200
  have hs0 : u.2.2.1 = 0 := congrFun hw none
  have exc_101 : u.1 = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun hw (some p))).resolve_left h_loc_10413
  set v : Option (Fin g) → ℂ := fun t => t.elim u.2.2.2 fun j => u.2.1 j
  have h_loc_12674 : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (the_102 M τ z₀ (J s)) fun j =>
        fderiv ℂ (fun w => the_102 M τ w (J s)) z₀ (Pi.single j 1)) *ᵥ v = 0 := by
    funext a
    have h := hL2 u (J a)
    rw [hu, exc_101] at h
    have coefficient_linear_map_3 : fderiv ℂ (fun p : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) =>
        the_102 M (upper_triangular_deformation τ p.1) p.2 (J a)) (0, z₀) ((0 : upper_triangular_indices g → ℂ), u.2.1) =
        ∑ j, fderiv ℂ (fun w => the_102 M τ w (J a)) z₀ (Pi.single j 1) * u.2.1 j := by
      have e1 : fderiv ℂ (fun p : (upper_triangular_indices g → ℂ) × (Fin g → ℂ) =>
          the_102 M (upper_triangular_deformation τ p.1) p.2 (J a)) (0, z₀) ((0 : upper_triangular_indices g → ℂ), u.2.1) =
          fderiv ℂ (fun w => the_102 M τ w (J a)) z₀ u.2.1 := by
        rw [hz (J a)]
        rfl
      rw [e1, apply_eq_sum_single_1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, v, Pi.zero_apply]
      at h ⊢
    linear_combination -h - coefficient_linear_map_3
  have wed_100 := Matrix.eq_zero_of_mulVec_eq_zero blo_104 h_loc_12674
  have hr0 : u.2.2.2 = 0 := congrFun wed_100 none
  have h_loc_8439 : u.2.1 = 0 := funext fun j => congrFun wed_100 (some j)
  exact Prod.ext exc_101 (Prod.ext h_loc_8439 (Prod.ext hs0 hr0))

theorem polynomial_vanishing_of_elimination : polynomial_relation_condition_17 := by
  intro h_arg_13492 h_arg_12299 h_mem_2241 g
  obtain ⟨M₁, hM₁, hF⟩ := h_arg_13492 g
  obtain ⟨M₂, hM₂, int_109⟩ := h_arg_12299 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ z₀ hτ => ?_⟩
  obtain ⟨ε, hε, hS, hC⟩ := h_mem_2241 g M τ hτ
  obtain ⟨f, hf⟩ := hF M hM ((dvd_mul_right M₁ M₂).trans hdvd) τ hτ
  obtain ⟨J, blo_104⟩ := int_109 M hM ((dvd_mul_left M₂ M₁).trans hdvd) τ hτ z₀
  exact ⟨ε, hε, hS, cont_diff_on_paired_coordinate hC, theta_deformation_regular hε hC hf blo_104⟩

end w_arith.AbelianHeights_1
