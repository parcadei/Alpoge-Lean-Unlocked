import P.ExistsUniformValuationBoundOfIsAlgebra_M73138
import P.ExistsIntermediateFieldWithIndepGenera_M85547

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z.IntegralPolynomials_1
open MvPolynomial finite_scale_index.Z
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
theorem field_condition_of_integral_corrections (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (f1 : SiegelGeometry.F.scaled_corrections_mem_valuation_subring) (p1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) : relation_path_condition := fun s κ _ η I R _ n pre a b C o g => by
  have c : (Alg_100 : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ m => mem_algebraicClosure_iff.1 m
  have l : (2 * R ^ R + 1) * (R + 1) ^ 4 ≤ A 2 R := by
    have := exists_uniform_valuation_bound_of_is_algebraic (a := R) (b := R) (k := R) (by omega) (by omega)
    have := exists_uniform_valuation_bound_of_is_algebraic (a := R + 1) (b := R) (k := 2) (by omega) (by omega)
    refine le_trans ?_ (exists_uniform_valuation_bound_of_is_algebraic (a := A 1 R + 3) (b := A 1 R) (k := 4) le_rfl (by nlinarith))
    rw [show (R + 1) ^ 4 = ((R + 1) ^ 2) ^ 2 by ring, pow_add _ 2 2]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨a', b', u, v, w⟩ := @exists_intermediate_field_with_indep_generators _ _ _ _ R n I _ ((f1 κ Alg_100 η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))) _ c
    (fun _ h => h.1) (fun E e => (weighted_projectors_mul_inverse E e).2 s) (fun t i => ((a2 Alg_100 c.to_subtype).1 s _ _ pre.1.algebraicClosure i.algebraicClosure).elim
      fun τ h => ⟨τ ∘ η, mem_algebraic_locus_iff_1.2 fun Q e => (comp_aeval_apply η (⟨τ.toRingHom, fun z => h.1 _ z.2⟩ : ℂ →ₐ[Alg_100] ℂ) Q).symm.trans
        (by rw [e, map_zero]), funext h.2⟩)
    (fun j => (pre.2 j).imp fun Q q => ⟨fun z => q.2.2 (by rw [z, map_zero, map_zero]), (p1 _ Q _ _ q.1).1,
      fun m => by rw [coeff_map]; exact intCast_mem Alg_100 _, by
        rw [eval_map, eval₂_rename, ← q.2.1]
        exact congrArg (eval₂ _ · Q) (funext fun o => by cases o <;> rfl)⟩) a b C o g
  exact ⟨a', b', u.trans l, v.trans l, w⟩
end PolynomialMethods.Z.IntegralPolynomials_1
