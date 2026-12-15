import P.InseparableResidueComparison_M45289

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E
open MvPolynomial SmoothHypersurfaces_1.EffectiveForm_1
open Filter hiding map

theorem EffectiveFiberHypotheses.map_coefficients_of_algebra_compatibility (combine_algebra_blocks : adjoint_quadratic_local_valuation_hypothesis) {s N : ℕ} {F : matrix_coordinate_polynomial s N ℂ} (g : GL (Fin N) ℂ) (t : ∀ Y, transform_matrix_polynomial Y F = 0 → Y = 0) (D : Derivation ℚ ℂ ℂ)
    (a1 : ∀ α, D (F.coeff α) = 0) (a2 : ∀ α, D ((matrix_action_on_polynomial g.val F).coeff α) = 0) : g.val.map D = 0 := by
  have derivation_eq_on_transcendence_basis : ∀ {F : matrix_coordinate_polynomial s N ℂ}, (∀ α, D (F.coeff α) = 0) → derive_matrix_polynomial D F = 0 := fun {F} a =>
    MvPolynomial.ext _ _ fun α => (((combine_algebra_blocks s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).1 α).trans (a α)
  have h2 := derivation_eq_on_transcendence_basis a2
  have z : ∀ w : Matrix (Fin N) (Fin N) ℂ, matrix_action_on_polynomial w (0 : matrix_coordinate_polynomial s N ℂ) = 0 := fun w => map_zero _
  rw [((combine_algebra_blocks s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).2.2.2 g, derivation_eq_on_transcendence_basis a1, z, zero_add, (combine_algebra_blocks s N ℂ F).2.2.2.2.2.2.2.1, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul] at h2
  have h3 := congrArg (matrix_action_on_polynomial (g⁻¹).val) h2
  rw [(combine_algebra_blocks s N ℂ _).2.1, Units.mul_inv, (combine_algebra_blocks s N ℂ _).1, z] at h3
  rw [← Matrix.mul_one (g.val.map D), ← g.inv_mul, ← Matrix.mul_assoc, t _ h3, Matrix.zero_mul]

theorem dedekind_chain_completeness : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → MonotoneChainCompleteness modular_divisibility_condition_1 := fun o e D => by
  suffices h : ∀ᶠ k in atTop, modular_divisibility_condition_1 D k 0 from h.exists.imp fun _ a _ => a
  simp only [modular_divisibility_condition_1, eventually_imp_distrib_left, eventually_all]
  refine fun d t a b i j => ((e.sized _ ℂ D.y _).2 (((o.smooth_hypersurface_condition_1 ℚ ℂ).1 _ _).2 fun δ z => ?_)).1
  have w : ∀ x ∈ exists_uniform_residue_bound D.y, δ x = 0 := fun x m => m.elim (fun q => q ▸ map_zero δ) (z x)
  exact congrFun (congrFun (EffectiveFiberHypotheses.map_coefficients_of_algebra_compatibility o.matrix_action_on_polynomial (Matrix.GeneralLinearGroup.mkOfDetNeZero D.g d) t δ (fun α => w _ (a α)) fun α => w _ (b α)) i) j
end ProjectiveVarieties_1.E
