module
public import P.SmallPolynomialMatrixLift_M96245

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open MvPolynomial

private theorem aeval_sum_alg_equiv_2 (c : Type) {ι B : Type} [CommRing B] (w : ι → B) :
    specialise_1 c w =
      ((mapAlgHom (aeval w)).comp (sumAlgEquiv ℤ c ι).toAlgHom : _ →ₐ[ℤ] MvPolynomial c B) := by
  refine MvPolynomial.ringHom_ext (fun n => by simp) ?_
  rintro (i | i) <;> simp [specialise_1]

theorem polynomial_substitution_identity_2 : ker_specialise_eq_map_ker_aeval := by
  intro c ι B _ w
  rw [aeval_sum_alg_equiv_2]
  change RingHom.ker ((mapAlgHom (aeval w)).comp (sumAlgEquiv ℤ c ι).toAlgHom) = _
  rw [← AlgHom.comap_ker, MvPolynomial.ker_mapAlgHom]
  change Ideal.comap _ (Ideal.map (IsScalarTower.toAlgHom ℤ (MvPolynomial ι ℤ) _) _) = _
  rw [← sumAlgEquiv_comp_rename_inr, ← Ideal.map_mapₐ, Ideal.comap_map_of_bijective]
  simpa using AlgEquiv.bijective (sumAlgEquiv ℤ c ι)

end w_arith.AbelianHeights_1.ExplicitInequalities_1
