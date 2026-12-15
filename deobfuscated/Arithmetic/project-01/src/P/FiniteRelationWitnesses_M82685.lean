import P.DetEqVandermondeSum_M56622

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.T
open AlgebraicCoordinates_1.K
open E291425 (base_field)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finite_coordinate_space K N)}

theorem exists_common_scalar_of_cross_products {σ : K →+* base_field} (C : HomogeneousEliminationData σ m) {G : Fin 3 → EmbeddingParameters base_field 1} (h : ∀ i, (G i).IsHomogeneous m)
    (c : ∀ i j, map σ (C.ι i) * G j = map σ (C.ι j) * G i) : ∃ t : base_field, ∀ i, G i = MvPolynomial.C t * map σ (C.ι i) := by
  obtain ⟨n, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := E291425.exists_homogeneous_power_certificate _ m (fun i => (C.hom.1 i).map σ) fun y a => C.eq_zero_of_residue_pairings y fun i =>
    (eval_map _ _ _).symm.trans (a i)
  have a : ∀ i j, MvPolynomial.X i ^ (n + m) * G j = (∑ l, q i l * G l) * map σ (C.ι j) := fun i j => by
    rw [← definable_formula_exists_arrays, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := not_mem_range_of_order_neg C 0 0
  obtain ⟨t, ht⟩ := (DifferentialLieComparison.exists_uniform_valuation_bound_of_is_algebraic base_field 1 (n + m)).proportional_of_torsion (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (bracket_quadratic_form_le i l).mul (h l)) fun i l => mul_right_cancel₀
      (show map σ (C.ι j) ≠ 0 by simpa using hj) (by rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (n + m) (X_ne_zero 0)) (by
    rw [a, ht, ← mul_assoc, mul_comm _ (MvPolynomial.C t)]; rfl)⟩
theorem map_balancing_automorphism (s : K →+* L) (μ) : map s (exi_136 K N m μ) = exi_136 L N m μ := by unfold exi_136; split_ifs <;> simp
abbrev FiniteRelationWitnesses (m : ℕ) : Type := Fin 3 × (Fin 2 → Fin (m + 1))
def has_deriv_at_analytic_curve (c : FiniteRelationWitnesses m → L) (i : Fin 3) : EmbeddingParameters L 1 := ∑ μ, c (i, μ) • exi_136 L 1 m μ
theorem is_homogeneous_curve_polynomial (c : FiniteRelationWitnesses m → L) (i) : (has_deriv_at_analytic_curve c i).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun μ _ => (homogeneousSubmodule _ L m).smul_mem _ (homogeneous_of_evaluation_scheme μ)
theorem map_curve_derivative (s : K →+* L) (c : FiniteRelationWitnesses m → K) (i) : map s (has_deriv_at_analytic_curve c i) = has_deriv_at_analytic_curve (s ∘ c) i := by
  simp [has_deriv_at_analytic_curve, smul_eq_C_mul, map_balancing_automorphism]

end AlgebraicCoordinates_1.T
