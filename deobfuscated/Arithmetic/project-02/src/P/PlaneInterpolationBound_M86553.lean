import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace exists_place_above

open Polynomial IsLocalRing

variable {O F : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F]

lemma minimal_relation_of_independent_eval {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O))) : Irreducible h :=
  hm.irreducible_of_irreducible_map (residue O) h hr

lemma degree_ne_zero_of_irreducible_reduction {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O))) :
    h.degree ≠ 0 := by
  have := Polynomial.degree_pos_of_irreducible hr
  rw [hm.degree_map] at this
  exact this.ne'

omit [IsDomain O] [IsDiscreteValuationRing O] in
lemma finite_monomial_family_bound {h : O[X]} (hm : h.Monic) : Algebra.IsIntegral O (AdjoinRoot h) := by
  have := (AdjoinRoot.powerBasis' hm).finite
  infer_instance

def exists_factor_cyclic_quotient (h : O[X]) :
    AdjoinRoot h ⧸ (maximalIdeal O).map (AdjoinRoot.of h) ≃+* AdjoinRoot (h.map (residue O)) :=
  AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot (maximalIdeal O) h

lemma is_maximal_map_of_irreducible_reduction {h : O[X]} (hr : Irreducible (h.map (residue O))) :
    ((maximalIdeal O).map (AdjoinRoot.of h)).IsMaximal := by
  have : Fact (Irreducible (h.map (residue O))) := ⟨hr⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField (Field.toIsField _) (exists_factor_cyclic_quotient h).toMulEquiv

lemma plane_interpolation_bound {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O)))
    (M : Ideal (AdjoinRoot h)) (hM : M.IsMaximal) :
    M = (maximalIdeal O).map (AdjoinRoot.of h) := by
  have := finite_monomial_family_bound hm
  have hc : (M.comap (algebraMap O (AdjoinRoot h))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (Algebra.IsIntegral.isIntegral) M
  have he := IsLocalRing.eq_maximalIdeal hc
  have hle : (maximalIdeal O).map (AdjoinRoot.of h) ≤ M := by
    rw [Ideal.map_le_iff_le_comap, ← AdjoinRoot.algebraMap_eq, he]
  exact ((is_maximal_map_of_irreducible_reduction hr).eq_of_le hM.ne_top hle).symm

end exists_place_above

theorem exists_place_above : torus_place_compatibility := by
  intro O F _ _ _ _ _ _ h hm hr
  have hI := exists_place_above.minimal_relation_of_independent_eval hm hr
  refine ⟨(hm.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hI, ?_⟩
  have hdom : IsDomain (AdjoinRoot h) := AdjoinRoot.isDomain_of_prime hI.prime
  set J := (IsLocalRing.maximalIdeal O).map (AdjoinRoot.of h) with blo_104
  have h_mem_2078 : J.IsMaximal := exists_place_above.is_maximal_map_of_irreducible_reduction hr
  have hloc : IsLocalRing (AdjoinRoot h) :=
    IsLocalRing.of_unique_max_ideal ⟨J, h_mem_2078, fun M hM => exists_place_above.plane_interpolation_bound hm hr M hM⟩
  have h_loc_15262 : J = IsLocalRing.maximalIdeal (AdjoinRoot h) := IsLocalRing.eq_maximalIdeal h_mem_2078
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (exists_place_above.degree_ne_zero_of_irreducible_reduction hm hr)
  have hmem : AdjoinRoot.of h ϖ ∈ J := Ideal.mem_map_of_mem _ hϖ.not_isUnit
  have exists_bounded_lattice_generators_1 : ¬IsField (AdjoinRoot h) := by
    intro hf
    have eva_108 : AdjoinRoot.of h ϖ ≠ 0 := by
      rw [← map_zero (AdjoinRoot.of h)]
      exact hinj.ne hϖ.ne_zero
    obtain ⟨y, hy⟩ := hf.mul_inv_cancel eva_108
    exact h_mem_2078.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (IsUnit.of_mul_eq_one _ hy))
  have h_loc_7585 : (IsLocalRing.maximalIdeal (AdjoinRoot h)).IsPrincipal := by
    rw [← h_loc_15262, blo_104, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
      Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have h_loc_6526 : IsDiscreteValuationRing (AdjoinRoot h) :=
    ((IsDiscreteValuationRing.TFAE (AdjoinRoot h) exists_bounded_lattice_generators_1).out 5 1).1 h_loc_7585
  refine ⟨hdom, h_loc_6526, h_loc_15262, fun hp => ?_⟩
  have : Fact (Irreducible (h.map (IsLocalRing.residue O))) := ⟨hr⟩
  have := (AdjoinRoot.powerBasis hr.ne_zero).finite
  have : PerfectField (AdjoinRoot (h.map (IsLocalRing.residue O))) :=
    Algebra.IsAlgebraic.perfectField (IsLocalRing.ResidueField O)
  exact PerfectField.of_ringEquiv
    ((exists_place_above.exists_factor_cyclic_quotient h).symm.trans (Ideal.quotEquivOfEq h_loc_15262))

end w_arith.SmoothCurve_1
