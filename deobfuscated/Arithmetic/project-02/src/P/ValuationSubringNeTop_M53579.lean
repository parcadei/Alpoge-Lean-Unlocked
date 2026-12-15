import P.ExistsValuationAdaptedCoordinates_M30914
import P.LocalizationRelationOfWeightedSumEqZer_M14405
import P.PrimeSpecializationOfUniformizer_M39803

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurve_1 TopologicalSpace
open scoped TensorProduct

namespace integer_integrality_condition_1
open IsLocalRing

theorem valuation_subring_ne_top {F : Type} [Field F] [NumberField F] (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (l.valuation F).valuationSubring ≠ ⊤ := by
  intro h
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.ne_bot
  have h1 : l.valuation F (algebraMap (𝓞 F) F a) < 1 := (l.valuation_lt_one_iff_mem (K := F) a).mpr ha
  have h0 : algebraMap (𝓞 F) F a ≠ 0 := fun h => ha0 (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
  have h2 : (algebraMap (𝓞 F) F a)⁻¹ ∈ (l.valuation F).valuationSubring := h ▸ trivial
  rw [Valuation.mem_valuationSubring_iff, map_inv₀,
    inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h0))] at h2
  exact h1.not_ge h2

theorem flat {A : Type} [CommRing A] [IsDedekindDomain A] {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of A))
    (hf : Function.Injective (constants_1 f)) : Flat f := by
  have H : ∀ y : 𝒳, ∃ U : 𝒳.affineOpens, y ∈ U.1 := fun y => by
    have : y ∈ (⊤ : 𝒳.Opens) := trivial
    rw [← iSup_affineOpens_eq_top] at this
    exact Opens.mem_iSup.mp this
  choose U hU using H
  have : IsZariskiLocalAtSource @Flat.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat.{0}) (fun y => (U y).1)
    (top_le_iff.mp fun y _ => Opens.mem_iSup.mpr ⟨y, hU y⟩) fun y => ?_
  have g : genericPoint 𝒳 ∈ (U y).1 :=
    ((genericPoint_spec 𝒳).mem_open_set_iff (U y).1.isOpen).mpr ⟨y, trivial, hU y⟩
  have : Nonempty (U y).1 := ⟨⟨y, hU y⟩⟩
  have : IsDomain Γ(𝒳, (U y).1) := IsIntegral.component_integral _
  let := (polynomial_property_of_valuation.exists_scaled_comparison_maps f (U y).1).toAlgebra
  have : IsTorsionFree A Γ(𝒳, (U y).1) := isTorsionFree_iff_algebraMap_injective.mpr fun a b hab => hf (by
    rw [← polynomial_property_of_valuation.germ_scaled_map_eq_constant f _ g, ← polynomial_property_of_valuation.germ_scaled_map_eq_constant f _ g]
    exact congrArg _ hab)
  have hA : IsAffineOpen (U y).1 := (U y).2
  have h1 : Flat (hA.fromSpec ≫ f) := by
    rw [← polynomial_property_of_valuation.spec_map_comparison_eq, HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (inferInstance : Module.Flat A Γ(𝒳, (U y).1))
  rw [← hA.isoSpec_hom_fromSpec, Category.assoc]
  infer_instance

theorem marked_fiber_closed_point {A : Type} [CommRing A] {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)} {P : Ideal A} [P.IsPrime]
    (q : marked_geometric_fiber f P) : (f (q.1.1 (closedPoint _))).asIdeal = P := by
  change ((q.1.1 ≫ f) (closedPoint _)).asIdeal = P
  rw [q.2.1]
  change Ideal.comap (algebraMap A (AlgebraicClosure P.ResidueField)) (maximalIdeal _) = P
  ext a
  rw [Ideal.mem_comap, maximalIdeal_eq_bot, Ideal.mem_bot,
    IsScalarTower.algebraMap_apply A P.ResidueField (AlgebraicClosure P.ResidueField),
    map_eq_zero_iff _ (RingHom.injective _), ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]

end integer_integrality_condition_1

open integer_integrality_condition_1 IsLocalRing in
theorem integer_integrality_condition_1 : valuation_comparison_condition_16 := by
  intro exists_map_of_projective_relations hI _ hN hP F _ _ C l 𝒳 f i ν
  have : IsDiscreteValuationRing (Local_1 l) := (Scheme.abs_100 F _ (valuation_subring_ne_top l)).1
  constructor
  · rintro ⟨_, h1, h2, h3, h4, h5⟩
    obtain ⟨e, he, -⟩ := Scheme.valuation_restricts_to_subfield F C _ 𝒳 f i h3
    have hM : IntegralProjectiveFamily C f i := by
      refine ⟨h3, h1, flat f fun a b hab => ?_, h2, fun y => ?_⟩
      · exact Subtype.ext ((algebraMap F C.field).injective (by rw [← he, ← he, hab]))
      · obtain ⟨U, θ, hy, V, h, g, hU, hV, δ, hD, hn, -⟩ := h4 y
        exact ⟨U, δ, hy, V, h, hU, hV, δ, fun _ => rfl, hD, hn⟩
    refine ⟨hM, le_trans ?_ (h5 (AlgebraicClosure (maximalIdeal (Local_1 l)).ResidueField)
      (Spec.map (CommRingCat.ofHom (algebraMap _ _))))⟩
    have hn := (hN F (Local_1 l) C 𝒳 f i hM).1
    have ht : ∀ q : marked_geometric_fiber f (maximalIdeal (Local_1 l)),
        point_multiplicity_condition f (f (q.1.1 (closedPoint _))).asIdeal (q.1.1 (closedPoint _)) q.1.2 := fun q => by
      rw [marked_fiber_closed_point q]
      exact q.2.2
    refine ENat.card_le_card_of_injective (f := fun q => ⟨q.1.1, q.2.1, (hn _).1.mpr ⟨_, ht q⟩⟩) ?_
    intro q q' h
    have h' : q.1.1 = q'.1.1 := congrArg Subtype.val h
    refine Subtype.ext (Prod.ext h' (((hn _).2 _ (ht q')).2.1 _ ?_))
    rw [← h']
    exact ht q
  · rintro ⟨hM, hν⟩
    obtain ⟨_, -⟩ := hI F (Local_1 l) C 𝒳 f i hM
    refine ⟨‹_›, hM.proper, hM.reduced, hM.fibre, fun y => ?_, fun k _ s => ?_⟩
    · obtain ⟨U, δ, hy, hU⟩ := hM.nodes y
      obtain ⟨θ, hθ, -⟩ := polynomial_property_of_valuation.exists_local_differential_representative U exists_map_of_projective_relations.cramer f
        (((genericPoint_spec 𝒳).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩) hU
      exact ⟨U, θ, hy, hθ⟩
    · by_cases h0 : (witt_homogeneous_certificate.combine_projector_height_bounds s).asIdeal = ⊥
      · obtain ⟨e, -⟩ := hP F (Local_1 l) C 𝒳 f i hM k s _ rfl
        refine le_trans (le_of_eq (Set.encard_eq_zero.mpr ?_)) zero_le
        refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
        obtain ⟨π, h1, h2, -⟩ := (e ⟨p, hp⟩).2.2
        rw [h0, Ideal.mem_bot] at h1
        exact h2 (h1 ▸ Ideal.zero_mem _)
      · have h1 : witt_homogeneous_certificate.combine_projector_height_bounds s = (⟨maximalIdeal (Local_1 l), inferInstance⟩ : PrimeSpectrum (Local_1 l)) :=
          PrimeSpectrum.ext (eq_maximalIdeal (Ideal.IsPrime.isMaximal (witt_homogeneous_certificate.combine_projector_height_bounds s).isPrime h0))
        obtain ⟨e, -⟩ := hP F (Local_1 l) C 𝒳 f i hM k s _ h1
        exact le_trans (ENat.card_le_card_of_injective e.injective) hν

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
