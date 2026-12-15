module
public import P.ThetaMultiplierSqMulDetEqOne_M46673
public import P.RealMatrixCondition_M11308
public import P.DifferentiableThetaValue_M59562

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g M : ℕ}

private def theta_derivation_matrix (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → Der_100 g M) : Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t =>
    t.elim (the_102 M τ z (I s)) fun j =>
      fderiv ℂ (fun w => the_102 M τ w (I s)) z (Pi.single j 1)

private def bordered_minor (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => s.elim (t.elim a v) fun i => t.elim 0 (A i)

private lemma complementary_minor_matrix_identity (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (bordered_minor a v A).det = A.det * a := by
  let e : Option (Fin g) ≃ Fin g ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit (Fin g)
  have h : bordered_minor a v A =
      (fromBlocks A 0 (Matrix.of fun (_ : PUnit.{1}) j => v j)
        (Matrix.of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => a)).submatrix e e := by
    ext s t
    cases s <;> cases t <;> simp [bordered_minor, e]
  rw [h, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]
  simp [Matrix.det_unique]

private lemma has_fderiv_at_affine_matrix (A : Matrix (Fin g) (Fin g) ℂ) (b z : Fin g → ℂ) :
    HasFDerivAt (fun w => A *ᵥ w + b) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) z :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).hasFDerivAt.add_const b

private lemma theta_affine_derivative_relation {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (hτ' : Siegel_1 τ') (A : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) (u : (Fin g → ℂ) → ℂ)
    (z₀ : Fin g → ℂ) (hu : DifferentiableAt ℂ u z₀)
    (hrel : ∀ z c, the_102 M τ' (A *ᵥ z + b) c = u z * the_102 M τ z c)
    (I : Option (Fin g) → Der_100 g M) :
    period_frame_value M τ' (A *ᵥ z₀ + b) I * A.det = u z₀ ^ (g + 1) * period_frame_value M τ z₀ I := by
  have hd : ∀ {σ : Matrix (Fin g) (Fin g) ℂ}, Siegel_1 σ → ∀ c : Der_100 g M,
      Differentiable ℂ fun w => the_102 M σ w c :=
    fun hσ c => ComplexDifferentialRank.differentiable_theta_value hσ.2 c
  have hL : ∀ (c : Der_100 g M) (j : Fin g),
      fderiv ℂ (fun z => the_102 M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        ∑ i, fderiv ℂ (fun w => the_102 M τ' w c) (A *ᵥ z₀ + b) (Pi.single i 1) * A i j := by
    intro c j
    have h0 := ((hd hτ' c) (A *ᵥ z₀ + b)).hasFDerivAt.comp z₀ (has_fderiv_at_affine_matrix A b z₀)
    have h1 : HasFDerivAt (fun z => the_102 M τ' (A *ᵥ z + b) c) _ z₀ := h0
    rw [h1.fderiv, ContinuousLinearMap.comp_apply]
    have wed_100 : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) (Pi.single j 1) =
        ∑ i, A i j • (Pi.single i (1 : ℂ) : Fin g → ℂ) := by
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [wed_100, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hR : ∀ (c : Der_100 g M) (j : Fin g),
      fderiv ℂ (fun z => the_102 M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        u z₀ * fderiv ℂ (fun w => the_102 M τ w c) z₀ (Pi.single j 1) +
          the_102 M τ z₀ c * fderiv ℂ u z₀ (Pi.single j 1) := by
    intro c j
    rw [show (fun z => the_102 M τ' (A *ᵥ z + b) c) =
        fun z => u z * the_102 M τ z c from funext fun z => hrel z c,
      fderiv_fun_mul hu ((hd hτ c) z₀)]
    simp
  have h_loc_21243 : theta_derivation_matrix M τ' (A *ᵥ z₀ + b) I * bordered_minor 1 0 A =
      theta_derivation_matrix M τ z₀ I *
        bordered_minor (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1) := by
    ext s t
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, bordered_minor, theta_derivation_matrix, hrel]
      ring
    | some j =>
      have e1 : (theta_derivation_matrix M τ' (A *ᵥ z₀ + b) I * bordered_minor 1 0 A) s (some j) =
          fderiv ℂ (fun z => the_102 M τ' (A *ᵥ z + b) (I s)) z₀ (Pi.single j 1) := by
        rw [hL]
        simp [Matrix.mul_apply, Fintype.sum_option, bordered_minor, theta_derivation_matrix]
      have e2 : (theta_derivation_matrix M τ z₀ I *
          bordered_minor (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1)) s (some j) =
          u z₀ * fderiv ℂ (fun w => the_102 M τ w (I s)) z₀ (Pi.single j 1) +
            the_102 M τ z₀ (I s) * fderiv ℂ u z₀ (Pi.single j 1) := by
        simp [Matrix.mul_apply, Fintype.sum_option, bordered_minor, theta_derivation_matrix,
          Matrix.one_apply]
        ring
      rw [e1, e2, hR]
  have := congrArg Matrix.det h_loc_21243
  rw [det_mul, det_mul, complementary_minor_matrix_identity, complementary_minor_matrix_identity, det_smul, det_one] at this
  simp only [Fintype.card_fin, mul_one] at this
  change (theta_derivation_matrix M τ' (A *ᵥ z₀ + b) I).det * A.det =
    u z₀ ^ (g + 1) * (theta_derivation_matrix M τ z₀ I).det
  rw [this]
  ring

private def scaled_lattice_theta_summand (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z))

private lemma differentiable_matrix_term (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (p : Fin g → ℤ) : Differentiable ℂ (scaled_lattice_theta_summand M τ p) := by
  unfold scaled_lattice_theta_summand
  simp only [dotProduct]
  fun_prop

private lemma theta_value_add_smul_uniformization_point {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) (c : Der_100 g M) :
    the_102 M τ (z + (M : ℂ) • weierstrass_uniformization_point τ p q) c =
      scaled_lattice_theta_summand M τ p z * the_102 M τ z c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_loc_3002 : (M : ℂ) • weierstrass_uniformization_point τ p q =
      weierstrass_uniformization_point τ (fun j => (M : ℤ) * p j) (fun j => (M : ℤ) * q j) := by
    ext k
    simp only [weierstrass_uniformization_point, Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      smul_eq_mul]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h_loc_3002, real_matrix_condition_1 g M τ z _ _ c hτ]
  have h1 : ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M) =
      ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have key : ∀ (a X : ℂ) (n₁ n₂ : ℤ), exp (a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂) =
      exp (a - 2 * Real.pi * I * X) := by
    intro a X n₁ n₂
    rw [show a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂ =
        (a - 2 * Real.pi * I * X) + ((n₂ - n₁ : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2, key]
  rfl

private lemma matrix_congruence_of_double {ι : Type} [DecidableEq ι] {γ : Matrix ι ι ℤ}
    (h : matrix_congruence_condition_2 (M * 2) γ) : matrix_congruence_condition_2 M γ :=
  fun i j => dvd_trans (by push_cast; exact Dvd.intro 2 rfl) (h i j)

theorem matrix_group_of_stability (hB : differential_continuity_condition_8)
    (hE : differential_continuity_condition_23) (h_le_8207 : exists_differentiable_theta_data_lift) (h_loc_3734 : theta_lift_period_increment_constant)
    (h_loc_19655 : affine_of_constant_period_increments) (hInj : theta_equiv_implies_scaled_period_shift) (blo_104 : differential_approximation)
    (hT : matrix_group_generation_condition) (hC : exists_compatible_nonzero_theta_value)
    (hV : theta_coordinates_ne_zero) (hS : theta_multiplier_sq_mul_det_eq_one) :
    scaled_frame_eq_of_paired_theta_eval_eq := by
  intro g
  obtain ⟨K₁, hK₁, hN⟩ := exists_common_matrix_level hB hE h_le_8207 h_loc_3734 h_loc_19655 hInj blo_104 g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  obtain ⟨K₃, hK₃, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂ * K₃, by positivity,
    fun M hM height_ratio_le I τ₁ τ₂ z₁ z₂ s₁ t₁ s₂ t₂ h₁ h₂ heq => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K₁ * K₂ * K₃, by ring⟩ height_ratio_le
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hs : ∀ c, s₁ * theta_value_at_level M τ₁ c = s₂ * theta_value_at_level M τ₂ c := fun c => by
    simpa [paired_theta_evaluation, period_coordinate_value] using congrFun heq (Sum.inl c)
  have ht : ∀ c, t₁ * the_102 M τ₁ z₁ c = t₂ * the_102 M τ₂ z₂ c := fun c => by
    simpa [paired_theta_evaluation] using congrFun heq (Sum.inr c)
  let c₀ : Der_100 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  have h_loc_13536 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ c, theta_value_at_level M τ c ≠ 0 :=
    fun τ hτ =>
    (hC g 2 M τ c₀ le_rfl hM h2 hτ).imp fun _ h => h.2
  have h_loc_24996 : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel_1 τ →
      ∃ c, the_102 M τ z c ≠ 0 := by
    intro τ z hτ
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    exact hV g M τ z hM2 hτ (funext fun c => by simpa [theta_coordinates] using hcon c)
  by_cases hs₁ : s₁ = 0
  · have hs₂ : s₂ = 0 := by
      obtain ⟨c, hc⟩ := h_loc_13536 τ₂ h₂
      have := hs c
      rw [hs₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [hs₁, hs₂]
  by_cases hs₂ : s₂ = 0
  · obtain ⟨c, hc⟩ := h_loc_13536 τ₁ h₁
    have := hs c
    rw [hs₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) hs₁
  by_cases ht₁ : t₁ = 0
  · have ht₂ : t₂ = 0 := by
      obtain ⟨c, hc⟩ := h_loc_24996 τ₂ z₂ h₂
      have := ht c
      rw [ht₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [ht₁, ht₂]
  by_cases ht₂ : t₂ = 0
  · obtain ⟨c, hc⟩ := h_loc_24996 τ₁ z₁ h₁
    have := ht c
    rw [ht₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) ht₁
  have h_loc_8836 : theta_value_at_level M τ₂ = (s₁ / s₂) • theta_value_at_level M τ₁ := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hs₂]
    linear_combination (-1 : ℂ) * hs c
  have h_loc_758 : period_matrix_relation_2 M τ₁ τ₂ := ⟨s₁ / s₂, div_ne_zero hs₁ hs₂, h_loc_8836⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ :=
    hN M hM (dvd_trans ⟨K₂ * K₃, by ring⟩ height_ratio_le) τ₁ τ₂ h₁ h₂ h_loc_758
  obtain ⟨ε, h_loc_4254, h_arg_5293⟩ := hT' M hM (dvd_trans ⟨2 * K₁ * K₃, by ring⟩ height_ratio_le) h2 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := h_arg_5293 τ₁ h₁
  subst hτ
  have key : ∀ c, h 0 * ε c = s₁ / s₂ := by
    intro c
    obtain ⟨c', h_loc_19963, eva_108⟩ := hC g 2 M τ₁ c le_rfl hM h2 h₁
    have e₁ := congrFun h_loc_8836 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [theta_value_at_level, Pi.smul_apply, smul_eq_mul] at e₁ eva_108
    rw [h_loc_4254 c c' h_loc_19963]
    apply mul_right_cancel₀ eva_108
    rw [← e₁, e₂]
  obtain ⟨u, h_arg_6372⟩ : ∃ u : (Fin g → ℂ) → ℂ, u = fun z => h z * (s₁ / s₂ / h 0) := ⟨_, rfl⟩
  have hu : ∀ z c, the_102 M (siegel_action γ τ₁) (A *ᵥ z) c =
      u z * the_102 M τ₁ z c := by
    intro z c
    rw [hθ z c, h_arg_6372]
    simp only
    rw [← key c]
    field_simp [hh 0]
  have hu0 : u 0 = s₁ / s₂ := by
    rw [h_arg_6372]
    simp only
    field_simp [hh 0]
  have dif_105 : (s₁ / s₂) ^ 2 * A.det = 1 := by
    have := hS' M hM (dvd_trans ⟨2 * K₁ * K₂, by ring⟩ height_ratio_le) γ hγ
      (matrix_congruence_of_double hcong) τ₁ h₁ A u hu
    rwa [hu0] at this
  have hdet' : s₁ ^ 2 * A.det = s₂ ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero 2 hs₂)] at dif_105
    exact dif_105
  have hA : A.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at dif_105
    exact zero_ne_one dif_105
  have h_loc_19454 : ∀ z, u z ≠ 0 := fun z => h_arg_6372 ▸
    mul_ne_zero (hh z) (div_ne_zero (div_ne_zero hs₁ hs₂) (hh 0))
  set w := A⁻¹ *ᵥ z₂ with h_arg_482
  have hw : A *ᵥ w = z₂ := by
    rw [h_arg_482, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  have hlo_166 : ∀ c, the_102 M τ₁ w c = (t₁ / (t₂ * u w)) * the_102 M τ₁ z₁ c := by
    intro c
    have e := ht c
    rw [← hw, hu] at e
    field_simp [ht₂, h_loc_19454 w]
    linear_combination (-1 : ℂ) * e
  obtain ⟨p, q, hpq⟩ := hInj g M τ₁ z₁ w hM2 h₁
    ⟨t₁ / (t₂ * u w), div_ne_zero ht₁ (mul_ne_zero ht₂ (h_loc_19454 w)),
      funext fun c => by simpa [theta_coordinates] using hlo_166 c⟩
  have h_loc_3002 : ∀ z c, the_102 M τ₁ (1 *ᵥ z + (M : ℂ) • weierstrass_uniformization_point τ₁ p q) c =
      scaled_lattice_theta_summand M τ₁ p z * the_102 M τ₁ z c := by
    intro z c
    rw [one_mulVec]
    exact theta_value_add_smul_uniformization_point h₁.1 hM p q z c
  have hud : DifferentiableAt ℂ u w := by
    obtain ⟨c, hc⟩ := h_loc_24996 τ₁ w h₁
    have h_loc_20070 := ComplexDifferentialRank.differentiable_theta_value h₁.2 c
    have h_loc_17784 := ComplexDifferentialRank.differentiable_theta_value h₂.2 c
    have exi_115 : ∀ᶠ z in nhds w, the_102 M τ₁ z c ≠ 0 :=
      (h_loc_20070 w).continuousAt.eventually_ne hc
    have hq : DifferentiableAt ℂ (fun z => the_102 M (siegel_action γ τ₁) (A *ᵥ z) c *
        (the_102 M τ₁ z c)⁻¹) w := by
      have ha : DifferentiableAt ℂ
          (fun z => the_102 M (siegel_action γ τ₁) (A *ᵥ z + 0) c) w :=
        (h_loc_17784 _).comp w (has_fderiv_at_affine_matrix A 0 w).differentiableAt
      simp only [add_zero] at ha
      exact ha.mul ((h_loc_20070 w).inv hc)
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [exi_115] with z hz
    rw [hu z c, mul_inv_cancel_right₀ hz]
  have complex_sequence_estimate := theta_affine_derivative_relation h₁ h₂ A 0 u w hud (fun z c => by rw [add_zero]; exact hu z c) I
  have mutual_dependence_and_separation_1 := theta_affine_derivative_relation h₁ h₁ 1 ((M : ℂ) • weierstrass_uniformization_point τ₁ p q) _ z₁
    ((differentiable_matrix_term M τ₁ p) z₁) h_loc_3002 I
  rw [add_zero, hw] at complex_sequence_estimate
  rw [one_mulVec, ← hpq, det_one, mul_one] at mutual_dependence_and_separation_1
  have ht' : t₁ = t₂ * u w * scaled_lattice_theta_summand M τ₁ p z₁ := by
    obtain ⟨c, hc⟩ := h_loc_24996 τ₁ z₁ h₁
    have e := ht c
    have e2 : the_102 M τ₁ w c = scaled_lattice_theta_summand M τ₁ p z₁ * the_102 M τ₁ z₁ c := by
      rw [hpq]
      exact theta_value_add_smul_uniformization_point h₁.1 hM p q z₁ c
    rw [← hw, hu, e2] at e
    apply mul_right_cancel₀ hc
    linear_combination e
  rw [ht']
  linear_combination (t₂ ^ (g + 1) * period_frame_value M (siegel_action γ τ₁) z₂ I) * hdet' -
    (t₂ ^ (g + 1) * s₁ ^ 2) * complex_sequence_estimate - (t₂ ^ (g + 1) * s₁ ^ 2 * u w ^ (g + 1)) * mutual_dependence_and_separation_1

end w_arith.AbelianHeights_1
