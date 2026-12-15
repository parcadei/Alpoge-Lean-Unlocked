import P.EquivariantRadialContraction_M02876
import P.ContDiffAtSmulFderivApply_M22449
import P.PolynomialExpressionBoundMapOfMonomial_M28761
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties_1.W
open MvPolynomial SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E Set

theorem ideal_linear_independence_of_arithmetic : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → homogeneous_linear_nonvanishing_condition → valued_extension_bound := by
  intro _ _ padic_value_prime_zpow N n k _ _ I w cont_diff_at_smul_fderiv_apply hI li
  obtain ⟨P, pr, hP, l1⟩ := cont_diff_at_smul_fderiv_apply.integral k (RingHom.id k)
  rw [show (map (RingHom.id k) : is_polynomial_map N k →+* is_polynomial_map N k) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at hP
  have le : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
  obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := is_adjoint_weight_basis.homogeneous_ideal_linear_specialization I w hI fun P h f z m =>
    (exists_symplectic_action_with_shift.comp h one_pos m f).symm.trans (by rw [z, map_zero])
  obtain ⟨l, hl, nz⟩ := padic_value_prime_zpow N (n + 1) k J deriv_eq_sub_base_value fun l hl => coordinate_ratio_bound l (is_adjoint_weight_basis.con_100 (P := P) (o := ⟨0, n.succ_pos.trans_le le⟩)
    (fun f m => (hP f).2 fun _ => ⟨0, I.mul_mem_left _ m⟩) (fun f m => (hP f).1 m)
    (fun m => X_ne_zero _ (l1 _ m (isHomogeneous_X _ _)))
    (fun L _ φ x a b => (cont_diff_at_smul_fderiv_apply.smooth L φ x a b).imp fun _ h _ q => h.2.ge q) l (hl 0))
  obtain ⟨g, κ, inj, H⟩ := is_adjoint_weight_basis.valuation_comparison_of_linear_forms li l hl fun x m z => nz k (RingHom.id k) x ⟨z, tensor_valuation_bound x m⟩
  refine ⟨g, κ, inj, fun K _ φ x q => ?_, fun v m z => by_contra fun v0 => ?_⟩
  · by_contra! z
    obtain ⟨i, hi⟩ := nz K φ _ ⟨mt (H K φ x).1 q.1, fun f m => by
      refine Eq.trans ?_ (q.2 _ (Ideal.subset_span ⟨f, derivation_coordinate_eq_sum m, rfl⟩))
      refine Eq.trans ?_ (eval₂Hom_bind₁ φ x _ f).symm
      exact congrArg (eval₂ φ · f) (funext fun i => by simp [Matrix.mulVec, dotProduct])⟩
    exact hi ((H K φ x).2 z i)
  · obtain ⟨i, hi⟩ := nz k (RingHom.id k) _ ⟨mt (H k (RingHom.id k) v).1 v0, tensor_valuation_bound _ m⟩
    exact hi ((H k _ v).2 z i)

end ProjectiveVarieties_1.W
