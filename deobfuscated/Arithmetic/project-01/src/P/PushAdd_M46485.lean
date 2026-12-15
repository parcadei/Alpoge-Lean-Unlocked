import Mathlib
import P.NumberFieldCoordinateConditions_M83901
import P.DifferentiableOnMvpolynomialEval_M28778
import P.EqZeroOfPderivClosed_M52091
import P.FirstThirdBasisProduct_M53682
import P.BetaMemCompatiblePoints_M51130

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I

open scoped MatrixGroups

namespace MatrixAction_1

theorem push_add (g : SL(2, ℤ)) (p q : Fin 3 → ℚ) : push g (p + q) = push g p + push g q := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem push_smul (g : SL(2, ℤ)) (t : ℚ) (p : Fin 3 → ℚ) : push g (t • p) = t • push g p := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem commutator_push (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) : exists_integral_commutator_expansion (push g p) (push g r) = push g (exists_integral_commutator_expansion p r) := by
  rw [commutator_push_eq_det_smul, sl_det_rat_eq_one, one_smul]

theorem lie_equivalence_preserves_push (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (h_loc_19016 : ∀ p r, θ (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (θ p) (θ r)) (g h : SL(2, ℤ))
    (e : ℚ) (he : e ≠ 0) (h0 : θ (push g ![e, 0, 0]) = push h (θ ![e, 0, 0]))
    (e' : ℚ) (lie_bracket_eq_zero_of_ne : e' ≠ 0) (h2 : θ (push g ![0, 0, e']) = push h (θ ![0, 0, e'])) :
    ∀ p, θ (push g p) = push h (θ p) := by
  have log_height_add_le_of_finrank_le : ∀ p q, θ (push g p) = push h (θ p) → θ (push g q) = push h (θ q) →
      θ (push g (p + q)) = push h (θ (p + q)) := by
    intro p q hp hq
    rw [push_add, map_add, map_add, push_add, hp, hq]
  have aeval_smul_of_homogeneous_2 : ∀ (t : ℚ) p, θ (push g p) = push h (θ p) →
      θ (push g (t • p)) = push h (θ (t • p)) := by
    intro t p hp
    rw [push_smul, map_smul, map_smul, push_smul, hp]
  have h_loc_21641 : ∀ p r, θ (push g p) = push h (θ p) → θ (push g r) = push h (θ r) →
      θ (push g (exists_integral_commutator_expansion p r)) = push h (θ (exists_integral_commutator_expansion p r)) := by
    intro p r hp hr
    rw [← commutator_push, h_loc_19016, hp, hr, h_loc_19016, commutator_push]
  have inverse_matrix_relations : θ (push g ![1, 0, 0]) = push h (θ ![1, 0, 0]) := by
    have := aeval_smul_of_homogeneous_2 e⁻¹ _ h0
    have eval_product_coeff_relation : e⁻¹ • (![e, 0, 0] : Fin 3 → ℚ) = ![1, 0, 0] := by
      ext j; fin_cases j <;> simp [he]
    rwa [eval_product_coeff_relation] at this
  have E2 : θ (push g ![0, 0, 1]) = push h (θ ![0, 0, 1]) := by
    have := aeval_smul_of_homogeneous_2 e'⁻¹ _ h2
    have eval_product_coeff_relation : e'⁻¹ • (![0, 0, e'] : Fin 3 → ℚ) = ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [lie_bracket_eq_zero_of_ne]
    rwa [eval_product_coeff_relation] at this
  have decode_assignment : θ (push g ![0, 1, 0]) = push h (θ ![0, 1, 0]) := by
    have := aeval_smul_of_homogeneous_2 (1 / 2) _ (h_loc_21641 _ _ inverse_matrix_relations E2)
    rwa [half_commutator_basis_eq_middle] at this
  exact rational_triple_induction (fun q => θ (push g q) = push h (θ q)) log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2 inverse_matrix_relations decode_assignment E2

theorem lie_word_functional_congr {n : ℕ} (α0 : FinitePadicDifferentialData n) {α α' : ℂ → Fin n → ℂ} (h : Num_100 α0 α)
    (he : ∀ u ∈ matrix_point_compatibility, α u = α' u) : Num_100 α0 α' := by
  intro F hF
  rw [← h F hF]
  constructor
  · intro H u hu
    rw [he u hu]
    exact H u hu
  · intro H u hu
    rw [← he u hu]
    exact H u hu

theorem mobius_transform_mul (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ matrix_point_compatibility) : exists_polynomial_mobius_transform (g * h) z = exists_polynomial_mobius_transform g (exists_polynomial_mobius_transform h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  rw [← hτ, EllipticFunctionArithmetic.I.mobius_transform_eq_smul, EllipticFunctionArithmetic.I.mobius_transform_eq_smul, EllipticFunctionArithmetic.I.mobius_transform_eq_smul, mul_smul]

theorem modular_coordinate_action_mul {n : ℕ} (γ h_mem_1711 : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n) {u : ℂ} (hu : u ∈ matrix_point_compatibility) :
    arithmeticAction_1 γ (modular_coordinate_family h_mem_1711 P u) = modular_coordinate_family (γ * h_mem_1711) P u := by
  funext k
  simp only [arithmeticAction_1, modular_coordinate_family, Pi.mul_apply]
  rw [mobius_transform_mul _ _ (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu k)]

theorem matrix_group_action_criterion (h_loc_16653 : derivative_condition) : intertwines_modular_push := by
  intro n X i hi k hk _ θ h_loc_19016 hθ γ hγ
  have h_loc_6715 : ∀ (h_mem_1711 : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n), Over P X.C →
      Num_100 X.α0 (modular_coordinate_family h_mem_1711 P) →
      θ (push (γ i) (rational_differential_coordinates h_mem_1711 P X.S0 ⟨i, hi⟩)) = push (γ k) (θ (rational_differential_coordinates h_mem_1711 P X.S0 ⟨i, hi⟩)) := by
    intro h_mem_1711 P hP hg
    have hξ := elliptic_differential_criterion n X h_mem_1711 P hP hg
    have hg' : Num_100 X.α0 (modular_coordinate_family (γ * h_mem_1711) P) :=
      lie_word_functional_congr _ (hγ _ hg) (fun u hu => modular_coordinate_action_mul γ h_mem_1711 P hu)
    have h_loc_11991 := elliptic_differential_criterion n X (γ * h_mem_1711) P hP hg'
    have e1 := hθ _ hξ
    have e2 := hθ _ h_loc_11991
    rw [← push_action_mul γ h_mem_1711 P X.S0 ⟨k, hk⟩, ← push_action_mul γ h_mem_1711 P X.S0 ⟨i, hi⟩, e1] at e2
    exact e2.symm
  obtain ⟨⟨h_mem_1711, scaled_corrections_mem_valuation_subring, hP1, hg1, e, he, hx1⟩, ⟨h_loc_19751, BinaryPolynomial_1, hP2, hg2, e', lie_bracket_eq_zero_of_ne, hx2⟩⟩ := h_loc_16653 n X i hi
  have h0 := h_loc_6715 h_mem_1711 scaled_corrections_mem_valuation_subring hP1 hg1
  have h2 := h_loc_6715 h_loc_19751 BinaryPolynomial_1 hP2 hg2
  rw [hx1] at h0
  rw [hx2] at h2
  exact lie_equivalence_preserves_push θ h_loc_19016 (γ i) (γ k) e he.ne' h0 e' lie_bracket_eq_zero_of_ne.ne' h2

end MatrixAction_1

theorem matrix_group_reduction (h : derivative_condition) : intertwines_modular_push := MatrixAction_1.matrix_group_action_criterion h

end EllipticFunctionArithmetic.I
