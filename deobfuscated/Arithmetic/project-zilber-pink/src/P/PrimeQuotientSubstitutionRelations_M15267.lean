import P.AuxiliaryPolynomialBounds_M62117
import P.DefinableCoordinateBounds_M14176
import P.PolynomialExpressionBoundMapOfMonomial_M36673
import P.ExistsRightInverseMinorBound_M53158

set_option autoImplicit false
namespace PolynomialMethods.AdjointGeneratingTriple.ArithmeticCoordinates_1
open finite_scale_index MvPolynomial
open polynomial_differentiation_condition_1 (FilteredRationalSection Sig_100)
open polynomial_differentiation_condition_1.J (filtered_section_one_iff)
variable {D : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {k : ℕ} {a b : complex_coordinate_condition D.n ℝ → κ → ℂ}

theorem prime_quotient_substitution_relations {r w : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (W : RationalBoxApproximation.DifferentialHeightData D 3 θ w) (d : auxiliary_matrix_minor D k b) :
    ∃ C : ℝ, ∀ y ∈ D.X, ∀ i, ‖θ y i‖ ^ k ≤ C * ‖b y‖ ^ w := by
  choose C hC using fun i => d.2 w (fun y => θ y i ^ k) (mul_comm w k ▸ (W.2 k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  obtain ⟨C', h⟩ := Finite.exists_le C
  exact ⟨C', fun y m i => (norm_pow _ _).ge.trans ((hC i y m).trans (mul_le_mul_of_nonneg_right (h i) (by positivity)))⟩
theorem auxiliary_matrix_minor.eval_ne_zero_iff_eventually (bounded_aeval_int : absolute_value_hypothesis) (d : auxiliary_matrix_minor D k b) {y} (m : y ∈ D.X) : b y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, B⟩ := bounded_aeval_int D 3 (by decide) dvd_rfl
  obtain ⟨w, W⟩ := B.full
  obtain ⟨C, h⟩ := prime_quotient_substitution_relations W d
  refine B.model.ne y m (funext fun i => norm_eq_zero.1 (pow_eq_zero_iff d.1.ne' |>.1 (le_antisymm ?_ (by positivity))))
  simpa [z, W.1.ne'] using h y m i
theorem auxiliary_minor_relation (lv : F.CanonicalHeights_1) (bounded_aeval_int : absolute_value_hypothesis) (it : RationalBoxApproximation.intermediate_field_valuation_bound_6) (ho : RationalBoxApproximation.analytic_differential_condition_7) {Γ Y} (L : Sig_100 D Γ Y)
    (h : ∀ i, FilteredRationalSection D Γ 1 k (a · i) ∧ FilteredRationalSection D Γ 1 k (b · i)) (d : auxiliary_matrix_minor D k b) (e : ∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) :
    ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y := by
  simp only [filtered_section_one_iff] at h
  obtain ⟨r, θ, 𝒯, B⟩ := bounded_aeval_int D 3 (by decide) dvd_rfl
  obtain ⟨w, W⟩ := B.full
  have I := fun j u m => it D 3 _ θ 𝒯 (by decide) dvd_rfl B w j Γ u m W ⟨L.1, ⟨L.2.1.ne'⟩⟩
  have n := fun y => auxiliary_matrix_minor.eval_ne_zero_iff_eventually bounded_aeval_int d (y := y)
  obtain ⟨C, hC⟩ := prime_quotient_substitution_relations W d
  have norm_sq_mul_pow_le_sum_of_squares : ∀ i, ∃ c : ℝ, ∀ y ∈ D.X, ‖a y i‖ ≤ max 1 c * ‖b y‖ := fun i => by
    obtain ⟨P, m, p⟩ := I k (fun y => a y i ^ w) ((RationalBoxApproximation.dyadic_quadratic_valuation_bound D).pow_mem (h i).1.1 w) fun γ g y u =>
      (congrArg (· ^ w) ((h i).1.2 γ g y u)).trans (by ring)
    refine (norm_leading_coeff_mul_le m (max 1 C)).imp fun c hc y u => ?_
    have ρ := norm_pos_iff.2 (n y u)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((‖b y‖ : ℂ) ^ w)⁻¹ d.1
    have q : ‖s‖ ^ k = (‖b y‖ ^ w)⁻¹ := by rw [← norm_pow, hs, norm_inv, norm_pow, Complex.norm_real, norm_norm]
    have := hc _ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => definable_coordinate_bounds d.1 (by
      rw [Pi.smul_apply, norm_smul, mul_pow, q, inv_mul_le_iff₀' (by positivity)]; exact hC y u j)) _ (p s y u)
    rw [norm_mul, norm_pow, norm_pow, q, ← div_eq_inv_mul, ← div_pow] at this
    exact (div_le_iff₀ ρ).1 (definable_coordinate_bounds W.1 this)
  choose c hc using norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨c', l⟩ := Finite.exists_le c
  choose α dα eα using fun i => (h i).1.1.1
  choose β h_loc_12375 eβ using fun i => (h i).2.1.1
  obtain ⟨φ, h_diff_13, h_loc_15386⟩ := valuation_eval_degree_bound dα h_loc_12375 (Set.forall_mem_image.2 fun y u => (Function.ne_iff.1 (n y u)).imp fun i v => (eβ i y u).symm.trans_ne v)
    (Set.forall_mem_image.2 fun y u i j => by rw [← eα i y u, ← eα j y u, ← eβ i y u, ← eβ j y u]; exact e y u i j)
  have f : ∀ y ∈ D.X, a y = φ (D.co D.y₀ y) • b y := fun y u => funext fun i =>
    (eα i y u).trans ((h_loc_15386 _ ⟨y, u, rfl⟩ i).trans (congrArg _ (eβ i y u).symm))
  have H : D.DifferentiablePointGerm fun y => φ (D.co D.y₀ y) := ⟨φ, h_diff_13, fun _ _ => rfl⟩
  obtain ⟨P, m, p⟩ := I 0 _ ⟨H, max 1 c', 0, fun y u => by
      rw [pow_zero, mul_one, ← mul_le_mul_iff_left₀ (norm_pos_iff.2 (n y u)), ← norm_smul, ← f y u]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hc i y u).trans (by gcongr; exact l i)⟩ fun γ g y u => by
    have v := RationalBoxApproximation.matrix_action_mem_of_maps_le lv (L.1 g) u
    obtain ⟨i, z⟩ := Function.ne_iff.1 (n _ v)
    refine mul_right_cancel₀ z ((congrFun (f _ v) i).symm.trans (((h i).1.2 γ g y u).trans ?_))
    show _ * a y i = _
    rw [show b (arithmeticAction_1 γ y) i = _ * b y i from (h i).2.2 γ g y u, show a y i = _ * b y i from congrFun (f y u) i]
    ring
  refine ⟨φ (D.co D.y₀ D.y₀), fun y u => (f y u).trans (congrArg (· • _) (isPreconnected_connectedComponentIn.constant_of_mapsTo
    (Polynomial.finite_setOfPred_isRoot (m.map (eval 0)).ne_zero).isDiscrete ((ho D).2.1 _ H).1 (fun x v => ?_) u
      (mem_connectedComponentIn D.mem)))⟩
  simpa using p 0 x v
theorem scalar_of_preserves_annihilator (lv : F.CanonicalHeights_1) (bounded_aeval_int : absolute_value_hypothesis) (it : RationalBoxApproximation.intermediate_field_valuation_bound_6) (ho : RationalBoxApproximation.analytic_differential_condition_7) : valuation_field_condition_29 := fun _ _ _ _ _ _ _ => auxiliary_minor_relation lv bounded_aeval_int it ho

end PolynomialMethods.AdjointGeneratingTriple.ArithmeticCoordinates_1
