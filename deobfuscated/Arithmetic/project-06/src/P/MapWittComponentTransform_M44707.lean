import P.FieldValuedPointCoordinateCondition_M08415

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
  Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents MvPolynomial

namespace polynomial_nonvanishing_condition

theorem map_witt_frobenius {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')
    (ξ : WittVector p S) : WittVector.map g (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map g ξ) := by
  ext n
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius, MvPolynomial.aeval_eq_eval₂Hom]
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, RingHom.ext_int (g.comp (algebraMap ℤ S)) (algebraMap ℤ S')]
  rfl

theorem map_witt_component_transform {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (i : ℕ)
    (ξ : WittVector p S) : WittVector.map g (witt_component_transform p i ξ) = witt_component_transform p i (WittVector.map g ξ) := by
  induction i generalizing ξ with
  | zero => rfl
  | succ i ih =>
    simp only [witt_component_transform, Function.iterate_succ_apply] at ih ⊢
    rw [ih, map_witt_frobenius]

end polynomial_nonvanishing_condition

theorem nonvanishing_of_prime_fintype (h : polynomial_atlas_condition_14) : polynomial_nonvanishing_condition := by
  intro p _ ι _ _ dep c K _ _ _ A E _ _ _ _ D t ht f T hc h_loc_11894 hf hT hcoeff com_102
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : RelationTerm dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.exists_witt_coefficients_of_support_bound hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, h_loc_11894 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun x => ?_⟩
  · refine (Submodule.span_le.2 ?_ : weighted_polynomial_span p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (cutoff_preimage_membership ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : local_sq_error_cutoff_estimate p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact h_loc_11894 I β hI
    rw [map_zero]
    exact hb ((cutoff_preimage_membership ht).1 hx)
  · rw [← com_102 x, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p (relation_term_degree dep) c A (char_cast_eq_zero K) (WittCoordinateLift.map (algebraMap K A) x) β i (n β i), polynomial_nonvanishing_condition.map_witt_component_transform]
    rfl

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
