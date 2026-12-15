module
public import P.IntermediateFieldHypothesis_M26425

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

private lemma cubic_is_homogeneous :
    rational_integral_polynomial.IsHomogeneous 3 :=
  ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2))).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)))

private lemma germ_mem_maximal_ideal_of_mem_ideal {X : Scheme} (D : X.IdealSheafData) {x : X}
    (hxD : x ∈ D.support) {U : X.affineOpens} (hxU : x ∈ U.1) {f : Γ(X, U.1)}
    (hf : f ∈ D.ideal U) :
    X.presheaf.germ U.1 x hxU f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen X f x hxU]
  exact (Scheme.mem_zeroLocus_iff X _ x).1 ((D.mem_support_iff_of_mem hxU).1 hxD) f hf

theorem geometric_number_field_extension : tower_intermediate_field_degree_condition := by
  intro h_loc_5482
  refine ⟨⟨3, cubic_is_homogeneous⟩, ?_⟩
  intro x hx b hb
  obtain ⟨h, hlo_136, com_102⟩ := h_loc_5482 b
  have hmem : h ∈ arithmetic_ideal_sheaf.ideal (affine_chart b) :=
    hlo_136 ▸ Ideal.subset_span rfl
  exact ⟨_, germ_mem_maximal_ideal_of_mem_ideal arithmetic_ideal_sheaf hx hb hmem, com_102 x hb⟩

end w_arith.V.SchemeSetting_1
