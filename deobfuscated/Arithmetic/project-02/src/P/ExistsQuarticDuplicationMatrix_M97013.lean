import P.ExistsCountableCompatibleExtension_M88830
noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1.integer_integral_estimate
open KaehlerDifferential SmoothCurve_1

lemma finite_type_of_presentation (R B : Type) [CommRing R] [CommRing B] [Algebra R B] {n : ℕ}
    (P : Algebra.Presentation R B (Fin (n + 1)) (Fin n)) : Algebra.FiniteType R B :=
  Algebra.FiniteType.of_surjective (MvPolynomial.aeval P.val)
    (fun x => ⟨P.σ x, P.aeval_val_σ x⟩)

variable (A R LieRepresentationData B S K E : Type) [CommRing A] [IsDomain A] [CommRing R] [CommRing LieRepresentationData] [CommRing B] [CommRing S]
  [IsLocalRing S] [IsDomain S] [Field K] [Field E]
  [Algebra A E] [Algebra E K] [Algebra A K] [IsScalarTower A E K] [IsFractionRing A E]
  [Algebra A LieRepresentationData] [Algebra LieRepresentationData K] [IsScalarTower A LieRepresentationData K] [Algebra.FormallyUnramified A LieRepresentationData]
  [Algebra R LieRepresentationData] [Algebra R B] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
  [Algebra LieRepresentationData S] [IsScalarTower R LieRepresentationData S] [Algebra S K] [IsScalarTower LieRepresentationData S K] [IsFractionRing S K]

include A E in
theorem exists_quartic_duplication_matrix (M : Submonoid R) [IsLocalization M LieRepresentationData] (q : Ideal B) [q.IsPrime] [IsLocalization.AtPrime S q]
    (hE : Module.finrank K Ω[K⁄E] = 1) (rank : witt_homogeneous_certificate.polynomial_map_family_condition) (sub : witt_homogeneous_certificate.number_field_height_condition)
    (d : Derivation R B B) (hd : relative_derivation_condition_1 d) :
    Algebra.FormallySmooth LieRepresentationData S ↔ ∃ b, d b ∉ q := by
  have : Algebra.FormallyEtale R LieRepresentationData := Algebra.FormallyEtale.of_isLocalization M
  have : Algebra.FormallyEtale B S := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  obtain ⟨n, P, hP⟩ := hd
  have : Algebra.FiniteType R B := finite_type_of_presentation R B P
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S q.primeCompl
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.comp R B S
  constructor
  · intro hs
    by_contra hno
    push Not at hno
    let projection_relations_vanish := LinearEquiv.ofBijective _ (kaehler_map_bijective_of_unramified R LieRepresentationData S)
    have : Module.Finite S Ω[S⁄LieRepresentationData] := Module.Finite.equiv projection_relations_vanish
    have hK : Module.finrank K Ω[K⁄LieRepresentationData] = 1 := by
      rw [← (LinearEquiv.ofBijective _ (kaehler_map_bijective_of_unramified A LieRepresentationData K)).finrank_eq]
      exact differentials_finrank_one_of_tower A E K hE
    obtain ⟨ω, hω⟩ := smooth_local_differentials_fraction_field LieRepresentationData S K hK
    obtain ⟨ω', h_loc_10146⟩ := projection_relations_vanish.surjective ω
    have hcyc : ∀ x : Ω[S⁄R], ∃ c : S, x = c • ω' := by
      intro x
      obtain ⟨c, hc⟩ := hω (projection_relations_vanish x)
      exact ⟨c, projection_relations_vanish.injective (by rw [map_smul, h_loc_10146, hc])⟩
    let _ : Algebra B (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap B S)).toAlgebra
    let _ : Algebra R (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower B S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R B (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun x => by
      change (algebraMap S _) (algebraMap R S x) = (algebraMap S _) (algebraMap B S (algebraMap R B x))
      rw [IsScalarTower.algebraMap_apply R B S x])
    obtain ⟨d₁, d₂, u, f, eva_108⟩ := rank R B d ⟨n, P, hP⟩ (IsLocalRing.ResidueField S) (fun b => by
      change IsLocalRing.residue S (algebraMap B S (d b)) = 0
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff S q]
      exact hno b)
    obtain ⟨D₁, h_le_6526⟩ := exists_countable_compatible_extension R B S _ d₁
    obtain ⟨D₂, h_loc_679⟩ := exists_countable_compatible_extension R B S _ d₂
    apply eva_108
    have := derivation_cross_mul_of_cyclic R S _ ω' hcyc D₁ D₂ (algebraMap B S u) (algebraMap B S f)
    rwa [h_le_6526, h_le_6526, h_loc_679, h_loc_679] at this
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr, eval2_smul_of_is_homogeneous⟩ := sub R B d ⟨n, P, hP⟩ q inferInstance ⟨b, hb⟩
    have := eval2_smul_of_is_homogeneous.isStandardSmooth
    have hu : IsUnit (algebraMap B S r) := IsLocalization.map_units S (⟨r, hr⟩ : q.primeCompl)
    let _ : Algebra (Localization.Away r) S := (IsLocalization.Away.lift r hu).toAlgebra
    have : IsScalarTower B (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      change algebraMap B S x = IsLocalization.lift _ (algebraMap B _ x)
      rw [IsLocalization.lift_eq])
    have : IsScalarTower R (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply R B (Localization.Away r) x,
        ← IsScalarTower.algebraMap_apply B (Localization.Away r) S, ← IsScalarTower.algebraMap_apply R B S])
    have : Algebra.FormallyEtale B (Localization.Away r) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
    have : Algebra.FormallyEtale (Localization.Away r) S := Algebra.FormallyEtale.of_restrictScalars (R := B)
    have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R (Localization.Away r) S
    exact Algebra.FormallySmooth.localization_base M

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1.integer_integral_estimate
