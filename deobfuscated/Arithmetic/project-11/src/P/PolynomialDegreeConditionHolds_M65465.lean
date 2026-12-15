import P.Core_M46214
import P.WeightSingle_M81211

noncomputable section
namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1 (map_val_1 eval_universal_eq_rename map_rename_universal_witt rename_mem_weight_filtration)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

omit [Fact p.Prime] in
private theorem interpolation_rename_monomial :
    exponent_substitution p K r m = rename (map_val_1 (Sum.inl : Fin 2 → bid_100 r)
      (h_loc_2562 := exponent_vector 2 (m + 1)) (dep := fun _ : bid_100 r => m + 1) fun _ => rfl) :=
  eval_universal_eq_rename (p := p) _

private theorem witt_variable_rename_inl (i : Fin 2) :
    WittVector.map (exponent_substitution p K r m).toRingHom (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K i) =
      exists_universal_support_polynomial p (fun _ : bid_100 r => m + 1) K (.inl i) := by
  rw [interpolation_rename_monomial]
  exact map_rename_universal_witt _ i

private theorem witt_lift_rename_inl_1 (f : MvPolynomial (Fin 2) K) :
    exponent_substitution p K r m (disjoint_average_norm_dist_bounds p _ K f) = disjoint_average_norm_dist_bounds p _ K (rename Sum.inl f) := by
  have key : (exponent_substitution p K r m).comp (disjoint_average_norm_dist_bounds p (exponent_vector 2 (m + 1)) K) =
      (disjoint_average_norm_dist_bounds p (fun _ : bid_100 r => m + 1) K).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow,
      ← witt_variable_rename_inl p K r m i, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
private theorem exponent_substitution_mem_filtration (τ : bid_100 r → ℝ) (γ : ℝ) (P : Pol_101 K (exponent_vector 2 (m + 1)))
    (hP : P ∈ weight_filtration_1 p _ K (fun i => τ (.inl i)) γ) : exponent_substitution p K r m P ∈ weight_filtration_1 p _ K τ γ := by
  rw [interpolation_rename_monomial]
  exact rename_mem_weight_filtration (ω := τ) _ hP

end

theorem polynomial_degree_condition_holds_8 : exponent_substitution_filtration_and_rename := fun p _ K _ r m =>
  ⟨exponent_substitution_mem_filtration p K r m, witt_lift_rename_inl_1 p K r m⟩

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
