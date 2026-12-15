import P.IntegralFieldRealization_M64320
import P.LocalCongruenceOfIntertwining_M77392
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.EventuallyAndOfFieldExtensions_M32523

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.PolynomialSpan_4.IntegralPolynomial_2
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial K
open analytic_on_complex_ball.P (valuation_subring_coordinate_criterion matrix_action_mem_of_maps_le matrix_mul_action_eq_comp_apply local_parameter_mul exists_bounded_polynomial_coefficients)
variable {κ μ ι : Type} {N k j e b : ℕ}

theorem weighted_sum_on_count_fibre {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, is_admissible_matrix.homogeneous_ideal_vanishes_smul (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]
theorem mixed_monomial_coordinate_smul (𝒯 : Finset (Finset κ)) (s : ℂ) (x : κ → ℂ) (v : μ → ℂ) : mixed_monomial_coordinate 𝒯 j (s • x) (s ^ j • v) = s ^ (j + 1) • mixed_monomial_coordinate 𝒯 j x v := by
  ext ⟨p, i | a⟩ <;> simp only [mixed_monomial_coordinate, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
theorem eval_aeval_sum_option (Ψ : MvPolynomial (κ ⊕ Option μ) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : μ → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp
section
variable {D : IsHypersurfacePresentation} {u : complex_coordinate_condition D.n ℝ → Fin N → μ → ℂ} {α β : matrix_transformation_group D.n} {p q r : Fin N} (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (a : real_matrix_condition D.L D.y₀ β)
include cn a
theorem paired_matrix_action_mul (h : orbit_approximation D k u α p q) (h' : orbit_approximation D k u β q r) : orbit_approximation D k u (α * β) p r := fun y m => by
  rw [matrix_mul_action_eq_comp_apply, h _ (matrix_action_mem_of_maps_le a m), h' y m, local_parameter_mul, (valuation_subring_coordinate_criterion cn a m).2.1, smul_smul, mul_pow]
theorem orbit_approximation_unique (i : Function.Injective (u D.y₀)) (h : orbit_approximation D k u β p q) (h' : orbit_approximation D k u β p r) : q = r :=
  i (smul_right_injective _ (pow_ne_zero k (valuation_subring_coordinate_criterion cn a exists_bounded_polynomial_coefficients).1) ((h _ exists_bounded_polynomial_coefficients).symm.trans (h' _ exists_bounded_polynomial_coefficients)))
theorem exists_monomial_phase_transform (h : orbit_approximation D k u β⁻¹ p q) : orbit_approximation D k u β q p := fun y m => by
  have e := h _ (matrix_action_mem_of_maps_le a m)
  rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel, analytic_on_complex_ball.P.one_matrix_action] at e
  rw [e, smul_smul, ← mul_pow, mul_comm, ← (valuation_subring_coordinate_criterion cn a m).2.1, ← local_parameter_mul, inv_mul_cancel, show analytic_on_complex_ball.local_parameter D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    analytic_on_complex_ball.P.automorphy_factor_one cn m, one_pow, one_smul]
omit a in
theorem one_action_eq : orbit_approximation D k u 1 p p := fun y m => by
  rw [analytic_on_complex_ball.P.one_matrix_action, show analytic_on_complex_ball.local_parameter D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, analytic_on_complex_ball.P.automorphy_factor_one cn m, one_pow, one_smul]
end
variable {r m : ℕ} (B : ContainsSpecialLinear_1 b) (l : r + j + N + m ≤ b) {Y : Set (Fin r → ℂ)} (d : bounded_automorphy_condition b (· ∈ Y))
include B l d
theorem exists_scaled_coordinates (𝒯 : Finset (Finset (Fin r))) {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (h : ZeroFreePolydisc b Φ) :
    bounded_automorphy_condition (A 1 b) fun z : {p // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ => ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧
      (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * v a → eval w Φ = 0) ∧
      ∀ p : {p // {p} ∈ 𝒯}, (∀ i, z (p, .inl i) = c * (x p ^ j * x i)) ∧ ∀ a, z (p, .inr a) = c * (x p * v a) := by
  have : ScaleDominates (det_102 B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : ScaleDominates (det_102 B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : ScaleDominates (det_102 B) j 0 := ⟨by change _ ≤ b; omega⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) d).comp
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 B) h
  exact bounded_relation_estimate B
theorem exists_injective_coordinate_map : bounded_automorphy_condition (A 1 b) fun c : MonomialPhaseOperator (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ => ∀ x : Fin r → ℂ, x ∈ Y → ∃ u : Fin N → Fin m → ℂ,
    (∀ p q, u p = u q → p = q) ∧ ∀ (s : ℂ) (w : Fin r ⊕ Option (Fin m) → ℂ), s ≠ 0 → (∀ i, w (.inl i) = s * x i) →
      eval w (valuation_bound_polynomial_eval c) = ∏ q, (w (.inr none) - ∑ a, w (.inr (some a)) * (s ^ j * u q a)) := by
  have : ScaleDominates (det_102 B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : ScaleDominates (det_102 B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : ScaleDominates (det_102 B) j 0 := ⟨by change _ ≤ b; omega⟩
  have : ScaleDominates (det_102 B) N 0 := ⟨by change _ ≤ b; omega⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) d).comp
  exact bounded_relation_estimate B
end PolynomialMethods.PolynomialSpan_4.IntegralPolynomial_2
