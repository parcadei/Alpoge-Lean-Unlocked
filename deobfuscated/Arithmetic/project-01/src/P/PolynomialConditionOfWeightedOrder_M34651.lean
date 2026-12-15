import P.GaloisEquivariantPlaneData_M89221
import P.CoordinatePowMemOfHomogeneousSystem_M55724
set_option autoImplicit false

namespace SmoothHypersurfaces_1
open MvPolynomial
theorem polynomial_condition_of_weighted_order : substitution_and_coefficient_derivation_laws → weighted_order_bound → intermediate_valuation_hypothesis := fun exists_subst_hom_preserving_constant sh n d L _ F d3 ho cont_diff_at_smul_fderiv_apply => ValuationGerms.fin fun Γ i j h inj => by
  obtain ⟨Ω, _, π, O, c, o⟩ := ValuationGerms.coordinate_pow_mem_of_homogeneous_system inj
  have a : subst Γ.val (map (Pi.constRingHom ℕ L) F) = map (Pi.constRingHom ℕ L) F := MvPolynomial.ext _ _ fun α => funext fun m => by
    obtain ⟨g, q, e⟩ := h m
    have u : map (Pi.evalRingHom (fun _ => L) m) (map (Pi.constRingHom ℕ L) F) = F := (map_map _ _ F).trans (map_id F)
    have v := ((exists_subst_hom_preserving_constant n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 L (Pi.evalRingHom (fun _ => L) m)).1 Γ.val
    rw [e, u, show subst g.val F = F from q] at v
    exact (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α).symm.trans ((congrArg (·.coeff α) (v.trans u.symm)).trans (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α))
  have b := ((exists_subst_hom_preserving_constant n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 Ω π).1 Γ.val
  rw [a, map_map] at b
  have g : iterated_derivative_bound O (map (π.comp (Pi.constRingHom ℕ L)) F) :=
    ⟨map ((π.comp (Pi.constRingHom ℕ L)).codRestrict O c) F, map_map _ _ F, ((exists_subst_hom_preserving_constant n L F).2.2.2.2.2.1 O _).2.2.2.2 cont_diff_at_smul_fderiv_apply⟩
  exact o (sh n d Ω O _ (Matrix.GeneralLinearGroup.map π Γ) d3 (ho.map _) g ((congrArg (iterated_derivative_bound O) b).mp g) i j).1
end SmoothHypersurfaces_1
