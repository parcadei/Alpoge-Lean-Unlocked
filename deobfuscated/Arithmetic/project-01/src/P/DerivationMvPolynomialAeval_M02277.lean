import P.EvalEqNestedEval_M41531

noncomputable section

open MvPolynomial

namespace w_arith.Hyperbolic_1

namespace PolynomialCoordinates_6

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def coordinate_polynomial_transform_2 (j : Fin n) (S : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial (MvPolynomial (Fin n) k) :=
  S.sum fun m a => Polynomial.monomial m (pderiv j a)

theorem coeff_pderiv_add_1 (j : Fin n) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    coordinate_polynomial_transform_2 j (S + T) = coordinate_polynomial_transform_2 j S + coordinate_polynomial_transform_2 j T :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => by simp

theorem coeff_pderiv_monomial_1 (j : Fin n) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    coordinate_polynomial_transform_2 j (Polynomial.monomial m a) = Polynomial.monomial m (pderiv j a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

theorem eval_section_add (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    eval_section_at_point ξ t (S + T) = eval_section_at_point ξ t S + eval_section_at_point ξ t T := by
  simp [← polynomial_eval_eq_metric_eval]

theorem eval_section_monomial (ξ : Fin n → K) (t : K) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    eval_section_at_point ξ t (Polynomial.monomial m a) = aeval ξ a * t ^ m := by
  simp [eval_section_at_point]

theorem derivation_mv_polynomial_aeval {ξ : Fin n → K} (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (a : MvPolynomial (Fin n) k) :
    D (aeval ξ a) = aeval ξ (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, hD, pderiv_X, map_add]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

theorem derivation_eval_section {ξ : Fin n → K} (t : K) (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (eval_section_at_point ξ t S) =
      eval_section_at_point ξ t (coordinate_polynomial_transform_2 j S) + eval_section_at_point ξ t (Polynomial.derivative S) * D t := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    simp only [eval_section_add, map_add, coeff_pderiv_add_1, hS, hT]
    ring
  | monomial m a =>
    simp only [eval_section_monomial, coeff_pderiv_monomial_1, Polynomial.derivative_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, derivation_mv_polynomial_aeval D hD, smul_eq_mul, nsmul_eq_mul,
      map_mul, map_natCast]
    ring

variable [Algebra k ℂ]

theorem eval_at_generic_point_monomial (p : Space_1 n × ℂ) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    eval_at_generic_point p (Polynomial.monomial m a) = aeval p.1 a * p.2 ^ m := by
  simp [eval_at_generic_point]

theorem eval_generic_point_constant (p : Space_1 n × ℂ) (a : MvPolynomial (Fin n) k) :
    eval_at_generic_point p (Polynomial.C a) = aeval p.1 a := by
  simp [eval_at_generic_point]

theorem exists_fderiv_apply_eq_pderiv (j : Fin n) (a : MvPolynomial (Fin n) k) (y : Space_1 n) :
    ∃ L : Space_1 n →L[ℂ] ℂ, HasFDerivAt (fun z : Space_1 n => aeval z a) L y ∧
      L (drop_nonpos_of_zero_direction j) = aeval y (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simpa using hasFDerivAt_const (algebraMap k ℂ c) y, by simp⟩
  | add p q hp hq =>
    obtain ⟨L₁, h₁, e₁⟩ := hp
    obtain ⟨L₂, h₂, e₂⟩ := hq
    refine ⟨L₁ + L₂, ?_, by simp [e₁, e₂]⟩
    simp only [map_add]
    exact h₁.add h₂
  | mul_X p i hp =>
    obtain ⟨L, h, e⟩ := hp
    have hX : HasFDerivAt (fun z : Space_1 n => z i)
        (ContinuousLinearMap.proj i : Space_1 n →L[ℂ] ℂ) y :=
      hasFDerivAt_apply i y
    refine ⟨aeval y p • ContinuousLinearMap.proj i + y i • L, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact h.mul hX
    · simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, e,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X]
      by_cases hij : i = j
      · subst hij
        simp [drop_nonpos_of_zero_direction]
      · simp [drop_nonpos_of_zero_direction, hij]

theorem has_fderiv_at_polynomial_graph (j : Fin n) {g : Space_1 n → ℂ} {g' : Space_1 n →L[ℂ] ℂ} {y : Space_1 n}
    (hg : HasFDerivAt g g' y) (S : Polynomial (MvPolynomial (Fin n) k)) :
    ∃ L : Space_1 n →L[ℂ] ℂ, HasFDerivAt (fun z : Space_1 n => eval_at_generic_point (z, g z) S) L y ∧
      L (drop_nonpos_of_zero_direction j) = eval_at_generic_point (y, g y) (coordinate_polynomial_transform_2 j S) +
        eval_at_generic_point (y, g y) (Polynomial.derivative S) * g' (drop_nonpos_of_zero_direction j) := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    obtain ⟨L₁, h₁, e₁⟩ := hS
    obtain ⟨L₂, h₂, e₂⟩ := hT
    refine ⟨L₁ + L₂, ?_, ?_⟩
    · simp only [map_add]
      exact h₁.add h₂
    · simp only [add_apply, e₁, e₂, coeff_pderiv_add_1, map_add]
      ring
  | monomial m a =>
    obtain ⟨L, h, e⟩ := exists_fderiv_apply_eq_pderiv j a y
    refine ⟨aeval y a • ((m • g y ^ (m - 1)) • g') + g y ^ m • L, ?_, ?_⟩
    · simp only [eval_at_generic_point_monomial]
      exact h.mul (hg.pow m)
    · simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, e, coeff_pderiv_monomial_1,
        Polynomial.derivative_monomial, eval_at_generic_point_monomial, map_mul, map_natCast]
      ring

end PolynomialCoordinates_6

open PolynomialCoordinates_6 in
theorem polynomial_degree_property_2 : bombieri_lang_condition_6 := by
  intro k K _ _ _ _ n ξ t Δ Z D j s S S' int_109 hD hS hS' U τ hU y hy
  obtain ⟨hdisc, ⟨P, hP, ⟨a, b, hab⟩, hdvd⟩, -⟩ := id int_109
  have hp : (y, τ y) ∈ Z.homogeneous_system_of_integral_extension := hU.2.2 y hy
  have hτ : HasFDerivAt τ (fderiv ℂ τ y) y :=
    (hU.2.1.differentiableAt (hU.1.mem_nhds hy)).hasFDerivAt
  have h_loc_183 : ∀ z : Space_1 n, eval z Z.scaled_ball_mean_le_integral = aeval z Δ := fun z => by
    rw [hdisc, eval_map, aeval_def]
  have house_zero_2 : ∀ z ∈ U, eval_at_generic_point (z, τ z) P = 0 := fun z hz => by
    rw [eval_eq_nested_eval_1, ← hP]
    exact (hU.2.2 z hz).1
  have hPK : eval_section_at_point ξ t P = 0 := (hdvd P).2 dvd_rfl
  have h_loc_19178 := derivation_eval_section t D hD P
  rw [hPK, map_zero] at h_loc_19178
  have e₁ : D (aeval ξ Δ * s) = D (eval_section_at_point ξ t S) := by rw [hS]
  rw [Derivation.leibniz, derivation_eval_section t D hD S, derivation_mv_polynomial_aeval D hD, smul_eq_mul,
    smul_eq_mul] at e₁
  have key : point_value_alg_hom ξ t (Polynomial.C Δ * Polynomial.derivative P * S') =
      point_value_alg_hom ξ t (Polynomial.C Δ * Polynomial.derivative P * coordinate_polynomial_transform_2 j S -
        Polynomial.C Δ * Polynomial.derivative S * coordinate_polynomial_transform_2 j P -
        S * Polynomial.derivative P * Polynomial.C (pderiv j Δ)) := by
    simp only [map_mul, map_sub, polynomial_eval_eq_metric_eval, eval_const_1, hS', hS]
    linear_combination (aeval ξ Δ * eval_section_at_point ξ t (Polynomial.derivative P)) * e₁ -
      (aeval ξ Δ * eval_section_at_point ξ t (Polynomial.derivative S)) * h_loc_19178
  have exists_ad_nilpotent_eigenvector_of_row_pairings := int_109.generic_eval_eq_of_specialization key hp
  simp only [map_mul, map_sub, eval_generic_point_constant] at exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_ne_zero_850 : aeval y Δ ≠ 0 := by
    rw [← h_loc_183]
    exact hp.2
  have h_ne_zero_824 : eval_at_generic_point (y, τ y) (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have := congrArg (eval_at_generic_point (k := k) (y, τ y)) hab
    simp only [map_add, map_mul, eval_generic_point_constant, house_zero_2 y hy, h0, mul_zero, add_zero] at this
    exact h_ne_zero_850 this.symm
  obtain ⟨analytic_polynomial_condition_17, hLP, h_arg_5635⟩ := has_fderiv_at_polynomial_graph j hτ P
  have h_loc_334 : analytic_polynomial_condition_17 = 0 := by
    have exi_115 : (fun z : Space_1 n => eval_at_generic_point (z, τ z) P) =ᶠ[nhds y] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hU.1.mem_nhds hy) house_zero_2
    exact (hLP.congr_of_eventuallyEq exi_115.symm).unique (hasFDerivAt_const 0 y)
  rw [h_loc_334, zero_apply] at h_arg_5635
  obtain ⟨coordinate_sublattice_1, h_loc_3728, h_arg_14009⟩ := has_fderiv_at_polynomial_graph j hτ S
  obtain ⟨h_arg_14117, h_loc_3432, h_arg_11632⟩ := exists_fderiv_apply_eq_pderiv j Δ y
  have h_loc_24996 : (fun z => eval_nested_mv_polynomial (complexify_polynomial S) (z, τ z) / eval z Z.scaled_ball_mean_le_integral) =
      fun z => eval_at_generic_point (z, τ z) S * (aeval z Δ)⁻¹ := by
    funext z
    rw [← eval_eq_nested_eval_1, h_loc_183, div_eq_mul_inv]
  have hinv := (hasFDerivAt_inv h_ne_zero_850).comp y h_loc_3432
  have hq : HasFDerivAt (fun z => eval_at_generic_point (z, τ z) S * (aeval z Δ)⁻¹) _ y := h_loc_3728.mul hinv
  rw [h_loc_24996, hq.fderiv, ← eval_eq_nested_eval_1, h_loc_183]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, h_arg_14009, h_arg_11632]
  have h₂ : eval_at_generic_point (y, τ y) S' * aeval y Δ = (eval_at_generic_point (y, τ y) (coordinate_polynomial_transform_2 j S) +
      eval_at_generic_point (y, τ y) (Polynomial.derivative S) * fderiv ℂ τ y (drop_nonpos_of_zero_direction j)) * aeval y Δ -
      eval_at_generic_point (y, τ y) S * aeval y (pderiv j Δ) := by
    apply mul_right_cancel₀ h_ne_zero_824
    linear_combination exists_ad_nilpotent_eigenvector_of_row_pairings + aeval y Δ * eval_at_generic_point (y, τ y) (Polynomial.derivative S) * h_arg_5635
  field_simp
  linear_combination -h₂

end w_arith.Hyperbolic_1
