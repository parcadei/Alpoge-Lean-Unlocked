module
public import P.EliminationOfContinuousPolynomials_M21670

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

private def analytic_radius_condition (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (frame_index_degree g M) k →
    (∀ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      period_growth_condition_2 g L (ρ * k) (fun τ => aeval (twisted_period_family σ ζ τ) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → aeval (period_frame_coordinates M τ) G = 0

private abbrev polynomial_index_13 (g M : ℕ) : Type :=
  {p : (Der_100 g M ≃ Der_100 g M) × (Der_100 g M → ℂ) //
    ∀ c, p.2 c ^ (8 * M ^ 2) = 1}

private theorem period_coordinates_refl {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    twisted_period_family (Equiv.refl (Der_100 g M)) (fun _ => 1) τ = period_frame_coordinates M τ := by
  funext x
  cases x <;> simp [twisted_period_family, period_frame_coordinates]

private theorem matrix_condition_antitone {g L : ℕ} {t t' : ℝ}
    {F : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : t' ≤ t) (hF : period_growth_condition_2 g L t F) :
    period_growth_condition_2 g L t' F := by
  obtain ⟨a, ha, hs⟩ := hF
  exact ⟨a, fun T hT => ⟨(ha T hT).1, h.trans (ha T hT).2⟩, hs⟩

private theorem weighted_homogeneous_rename_inl {g M k : ℕ}
    {G : MvPolynomial (Der_100 g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : Der_100 g M → Der_100 g M ⊕ Frame g M) G).IsWeightedHomogeneous
      (frame_index_degree g M) k := by
  rw [← G.support_sum_monomial_coeff, map_sum]
  simp_rw [rename_monomial]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
  simp [frame_index_degree]

private theorem frame_bound_of_weighted_bound {g M L : ℕ} {ρ : ℝ} (h : analytic_radius_condition g M L ρ) :
    polynomial_radius_condition g M L ρ := by
  intro k G hk hG parabolic_lie_automorphism_exp_of_nilpotent_ad τ hτ
  have e : ∀ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
      (fun τ => aeval (twisted_period_family σ ζ τ)
        (rename (Sum.inl : Der_100 g M → Der_100 g M ⊕ Frame g M) G)) =
        fun τ => eval (fun c => ζ c * theta_value_at_level M τ (σ c)) G := by
    intro σ ζ
    funext τ
    rw [aeval_rename]
    rfl
  have wed_100 := h k _ hk (weighted_homogeneous_rename_inl hG)
    (fun σ ζ hζ => by rw [e σ ζ]; exact parabolic_lie_automorphism_exp_of_nilpotent_ad σ ζ hζ) τ hτ
  rw [aeval_rename] at wed_100
  exact wed_100

private theorem weighted_bound_genus_zero {M L : ℕ} : analytic_radius_condition 0 M L 1 := by
  intro k G hk _ parabolic_lie_automorphism_exp_of_nilpotent_ad τ hτ
  obtain ⟨a, ha, hsum⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad (Equiv.refl _) (fun _ => 1) (fun _ => one_pow _)
  have hz : ∀ T, a T = 0 := by
    intro T
    by_contra hT
    have ht := (ha T hT).2
    simp only [triangular_index_weight, Finset.univ_eq_empty, Finset.sum_empty, Int.cast_zero,
      one_mul] at ht
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h0 : HasSum (fun T : upper_triangular_indices 0 → ℤ => a T *
      exp (2 * Real.pi * I * (∑ p : upper_triangular_indices 0, (T p : ℂ) * τ p.1.1 p.1.2) / L)) 0 := by
    simp [hz]
  have wed_100 : aeval (twisted_period_family (Equiv.refl _) (fun _ => 1) τ) G = 0 := (hsum τ hτ).unique h0
  rwa [period_coordinates_refl] at wed_100

private theorem finite_frame_index {g M : ℕ} (hM : 0 < M) : Finite (polynomial_index_13 g M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  let e : polynomial_index_13 g M → (Der_100 g M ≃ Der_100 g M) ×
      (Der_100 g M → (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset) :=
    fun p => (p.1.1, fun c => ⟨p.1.2 c, by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]; exact p.2 c⟩)
  refine Finite.of_injective e ?_
  rintro ⟨⟨σ, ζ⟩, hζ⟩ ⟨⟨σ', ζ'⟩, hζ'⟩ h_loc_5482
  simp only [e, Prod.mk.injEq] at h_loc_5482
  obtain ⟨h1, h2⟩ := h_loc_5482
  subst h1
  have : ζ = ζ' := funext fun c => congrArg Subtype.val (congrFun h2 c)
  subst this
  rfl

private theorem siegel_transformation_formula (h_arg_4449 : siegel_transform_action_laws) (hI : det_im_siegel_transform) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {h : ℂ}
    (hh : h ^ 2 = (period_matrix_action γ τ).det) {k : ℕ} {x y : ℂ} (hxy : x = h ^ k * y) :
    ‖x‖ * ((siegel_transform γ τ).map Complex.im).det ^ ((k : ℝ) / 4) =
      ‖y‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4) := by
  have hd : (period_matrix_action γ τ).det ≠ 0 :=
    (h_arg_4449 g γ hγ τ hτ).1.ne_zero
  have log_height_linear_family : h ≠ 0 := by
    rintro rfl
    exact hd (by rw [← hh]; ring)
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr log_height_linear_family
  have hnd : ‖(period_matrix_action γ τ).det‖ = ‖h‖ ^ 2 := by rw [← hh, norm_pow]
  have hY : 0 ≤ (τ.map Complex.im).det := hτ.2.det_pos.le
  have ten_101 : ((‖h‖ ^ 2) ^ 2) ^ ((k : ℝ) / 4) = ‖h‖ ^ k := by
    rw [← pow_mul, ← Real.rpow_natCast (‖h‖) (2 * 2), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (‖h‖) k]
    congr 1
    push_cast
    ring
  rw [hI g γ hγ τ hτ, hnd, hxy, norm_mul, norm_pow, Real.div_rpow hY (by positivity), ten_101]
  field_simp

private theorem even_level_frame_bound (h_le_1485 : weighted_theta_eval_transformation) (h_lt_1099 : continuous_evaluation_property_1)
    (h_arg_4449 : siegel_transform_action_laws) (hI : det_im_siegel_transform) (hR : multivariate_polynomial_condition_70)
    (hMax : exists_weighted_siegel_norm_maximum)
    (h_loc_22129 : vanishing_at_weighted_period_norm_maximum) (h_arg_8988 : theta_decay_of_large_imaginary_trace) {g M L : ℕ} (hM2 : 2 ∣ M)
    (first_period_eq : 0 < M) (h_lt_325 : 0 < L) {ρ' : ℝ} (h_loc_13536 : polynomial_radius_condition g M L ρ') :
    ∃ ρ, analytic_radius_condition (g + 1) M L ρ := by
  obtain ⟨coordinate_polynomials_1, hs⟩ := h_arg_8988 g M L hM2 first_period_eq h_lt_325 ρ' h_loc_13536
  obtain ⟨c, hc, h_loc_10644⟩ := hR (g + 1)
  obtain ⟨ρ₀, h₀⟩ := h_loc_22129 (g + 1) L c h_lt_325 hc
  refine ⟨max coordinate_polynomials_1 ρ₀, fun k G hk hG parabolic_lie_automorphism_exp_of_nilpotent_ad τ hτ => ?_⟩
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_loc_15492 : ∀ (σ : Der_100 (g + 1) M ≃ Der_100 (g + 1) M)
      (ζ : Der_100 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      period_growth_condition_2 (g + 1) L (coordinate_polynomials_1 * k) (fun τ => aeval (twisted_period_family σ ζ τ) G) :=
    fun σ ζ hζ => matrix_condition_antitone
      (mul_le_mul_of_nonneg_right (le_max_left _ _) matrix_comparison_of_local_data) (parabolic_lie_automorphism_exp_of_nilpotent_ad σ ζ hζ)
  have := finite_frame_index (g := g + 1) first_period_eq
  let j₀ : polynomial_index_13 (g + 1) M := ⟨(Equiv.refl _, fun _ => 1), fun _ => one_pow _⟩
  have : Nonempty (polynomial_index_13 (g + 1) M) := ⟨j₀⟩
  let F : polynomial_index_13 (g + 1) M → Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ :=
    fun i τ => aeval (twisted_period_family i.1.1 i.1.2 τ) G
  obtain ⟨i, τ₀, h_loc_6163, h_arg_4373, hmax⟩ := hMax (g + 1) c ((k : ℝ) / 4) (polynomial_index_13 (g + 1) M) F hc
    (by positivity) h_loc_10644 (fun i => h_lt_1099 _ _ _ _ _)
    (fun γ hγ i => by
      obtain ⟨σ', ζ', hζ', hT⟩ := h_le_1485 (g + 1) M hM2 first_period_eq γ hγ i.1.1 i.1.2 i.2
      refine ⟨⟨(σ', ζ'), hζ'⟩, fun τ hτ => ?_⟩
      obtain ⟨h, hh, hG'⟩ := hT τ hτ
      exact siegel_transformation_formula h_arg_4449 hI hγ hτ hh (hG' k G hG))
    (fun ε hε => by
      obtain ⟨R, hR'⟩ := hs c hc k G hk hG h_loc_15492 ε hε
      exact ⟨R, fun i τ hτ h_arg_13481 h_arg_7993 => hR' i.1.1 i.1.2 i.2 τ hτ h_arg_13481 h_arg_7993⟩)
  have house_zero_2 : F i τ₀ = 0 :=
    h₀ k (F i) τ₀ hk (matrix_condition_antitone
      (mul_le_mul_of_nonneg_right (le_max_right _ _) matrix_comparison_of_local_data) (parabolic_lie_automorphism_exp_of_nilpotent_ad i.1.1 i.1.2 i.2)) h_loc_6163 h_arg_4373
      (fun τ hτ => hmax i τ hτ)
  have hle := hmax j₀ τ hτ
  rw [house_zero_2, norm_zero, zero_mul] at hle
  have hpos : 0 < (τ.map Complex.im).det ^ ((k : ℝ) / 4) :=
    Real.rpow_pos_of_pos hτ.2.det_pos _
  have hn : ‖F j₀ τ‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (F j₀ τ)]) (norm_nonneg _)
  have wed_100 := norm_eq_zero.mp hn
  simpa [F, j₀, period_coordinates_refl] using wed_100

theorem polynomial_continuity_condition_3 : continuous_polynomial_selection := by
  intro h_le_1485 h_lt_1099 h_arg_4449 hI hR hMax h_loc_22129 h_arg_8988 g M hM2 first_period_eq L h_lt_325
  have key : ∀ g : ℕ, ∃ ρ, analytic_radius_condition g M L ρ := by
    intro g
    induction g with
    | zero => exact ⟨1, weighted_bound_genus_zero⟩
    | succ g ih =>
      obtain ⟨ρ', h'⟩ := ih
      exact even_level_frame_bound h_le_1485 h_lt_1099 h_arg_4449 hI hR hMax h_loc_22129 h_arg_8988 hM2 first_period_eq h_lt_325
        (frame_bound_of_weighted_bound h')
  obtain ⟨ρ, hρ⟩ := key g
  exact ⟨ρ, fun k G hk hG parabolic_lie_automorphism_exp_of_nilpotent_ad => hρ k G hk hG parabolic_lie_automorphism_exp_of_nilpotent_ad⟩

end w_arith.AbelianHeights_1
