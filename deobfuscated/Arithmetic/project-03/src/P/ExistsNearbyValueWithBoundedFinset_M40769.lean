import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_property_of_dedekind

theorem ring (hP : valuation_subring_mem_iff_finite_place_le_one) (F : Type) [Field F] [NumberField F]
    (w : NumberField.FinitePlace F) (O : ValuationSubring F) (hO : ∀ a, a ∈ O ↔ w a ≤ 1) :
    IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) := by
  have e : O = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F w.maximalIdeal := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    ext a
    rw [hO, hP F w.maximalIdeal a, NumberField.FinitePlace.mk_apply,
      NumberField.FinitePlace.norm_embedding_eq]
  subst e
  generalize w.maximalIdeal = l
  have eva_108 := l.ne_bot
  have hd := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ eva_108
    (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F l)
  refine ⟨hd, ?_⟩
  have : Finite (NumberField.RingOfIntegers F ⧸ l.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient eva_108
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal l.asIdeal _).toEquiv

theorem exists_nearby_value_with_bounded_finset (h_loc_6384 : ideal_norm_condition_7) (h_loc_8050 : DifferentialCoordinateSystem) (h_arg_4297 : weighted_witt_matrix_condition) (M : ProjectiveImageCriterion) (g : ℕ)
    (w : AbsoluteValue M.F ℝ) (hw : ∀ a, a ∈ (algebraMap M.O M.F).range ↔ w a ≤ 1)
    (hg : rational_bivariate_degree_condition M.F M.K g) : residue_specialization_preserving_finrank M.K g w := by
  obtain ⟨Γ⟩ := h_loc_6384 M
  obtain ⟨-, -, -, hconst, -⟩ := h_loc_8050 M Γ
  obtain ⟨hgen, φ, hφ, exists_weighted_homogeneous_monic_relation⟩ := h_arg_4297 M Γ g hg
  refine ⟨Γ.V, M.extended_coordinate_values, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, φ,
    fun a => (hconst a).trans (hw a), Γ.exists_theta_mem_mul_with_smul_identity, ?_, hgen, ?_, exists_weighted_homogeneous_monic_relation⟩
  · ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hm : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨b, rfl⟩ := (hconst a).1 hm
      have hf : f = ⟨_, Γ.base b⟩ := Subtype.ext (ha.symm.trans
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm)
      exact ⟨IsLocalRing.residue M.O b, by rw [hf, Γ.const b]⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
      exact ⟨⟨_, Γ.base b⟩, ⟨algebraMap M.O M.F b,
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm⟩, Γ.const b⟩
  · rintro ⟨c, hc⟩
    exact hφ (hc ▸ isAlgebraic_algebraMap c)

end field_property_of_dedekind

theorem field_property_of_dedekind : field_structure_condition_2 := by
  intro formHeight_1 h_loc_6384 h_loc_8050 h_arg_4297 h_arg_12601 F K _ _ _ _ w O 𝒜 g hO
  obtain ⟨h_loc_6526, hfin⟩ := field_property_of_dedekind.ring h_arg_12601 F w O hO
  refine ⟨⟨h_loc_6526, hfin⟩, fun hA hg => ?_⟩
  have h_loc_24996 : IsFunctionField_1 F K := (((formHeight_1 F K).1 g).1 hg).1
  have := Fintype.ofFinite (IsLocalRing.ResidueField O)
  have hw : ∀ a, a ∈ (algebraMap O F).range ↔ w.1 a ≤ 1 := fun a =>
    (⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩ : a ∈ (algebraMap O F).range ↔ a ∈ O).trans
      (hO a)
  exact field_property_of_dedekind.exists_nearby_value_with_bounded_finset h_loc_6384 h_loc_8050 h_arg_4297
    { O := O, F := F, K := K, function := h_loc_24996, exists_curve_derivation_bound := 𝒜, atlas := hA } g w.1 hw hg

end w_arith.SmoothCurve_1
