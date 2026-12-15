module
public import P.SchemeExtensionConditionHolds_M70173
public import P.SchemeModelCondition_M40792
public import P.FieldRingExtension_M11776
public import P.FieldRingDescent_M23571

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1

namespace dedekind_ideal_condition_2

open CategoryTheory AlgebraicGeometry Limits NumberField

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety_1 L} (𝒩 : SmoothSeparatedModel A R)

theorem generic_image_specializes [IsDomain R] (h_loc_8440 : Function.Injective (algebraMap R L)) (z : 𝒩.left) :
    left_component 𝒩 ⤳ z := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  have hbot : (⊥ : PrimeSpectrum R) ⤳ 𝒩.hom z := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨z', h_loc_18458, hz'⟩ := Flat.generalizingMap 𝒩.hom hbot
  let η : Spec (.of L) := (⊥ : PrimeSpectrum L)
  have hη : Spec.map (CommRingCat.ofHom (algebraMap R L)) η = 𝒩.hom z' := by
    rw [hz']
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ h_loc_8440
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback z' η hη.symm
  let e := 𝒩.isPullback.isoPullback
  have hy : 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top (e.inv w) = z' := by
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hw]
  rw [← hy] at h_loc_18458
  exact ((genericPoint_specializes (e.inv w)).map 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.continuous).trans h_loc_18458

theorem local_ring_eq_range {z : 𝒩.left} (h : left_component 𝒩 ⤳ z) :
    𝒩.localRing_1 z = Set.range (stalk_to_function_field 𝒩 h).hom := by
  ext x
  constructor
  · rintro ⟨U, hz, eva_108, s, rfl⟩
    exact ⟨_, generic_germ_map 𝒩 h U hz s⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
    exact ⟨U, hz, ⟨⟨genericPoint _, h.mem_open U.isOpen hz⟩⟩, s, generic_germ_map 𝒩 h U hz s⟩

theorem directional_valuation_bound_of_top (hI : scheme_chart_condition) (hF : function_field_fraction_of_stalk) (hS : scheme_realization_condition) (hC : scheme_extension_condition) :
    dedekind_ideal_condition_2 := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 z
  have : Nontrivial R := (algebraMap R L).domain_nontrivial
  have h0 : (0 : 𝓞 L) ∉ S := fun h =>
    not_isUnit_zero (M₀ := R) (by simpa using IsLocalization.map_units R (⟨0, h⟩ : S))
  have hS0 : S ≤ nonZeroDivisors (𝓞 L) := le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hS0
  have : IsFractionRing R L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S R L
  have h := generic_image_specializes 𝒩 (IsFractionRing.injective R L) z
  let φ := (stalk_to_function_field 𝒩 h).hom
  have hc (r : R) : φ ((base_to_stalk_1 𝒩 z).hom r) = algebraMap L A.coordinate_field_of_two_families (algebraMap R L r) :=
    hC L R A 𝒩 z h r
  have h_mem_1318 (c : 𝓞 L) :
      φ ((base_to_stalk_1 𝒩 z).hom (algebraMap (𝓞 L) R c)) = algebraMap (𝓞 L) A.coordinate_field_of_two_families c := by
    rw [hc, ← IsScalarTower.algebraMap_apply (𝓞 L) R L, ← IsScalarTower.algebraMap_apply (𝓞 L) L]
  let O : Subalgebra (𝓞 L) A.coordinate_field_of_two_families :=
    { φ.range with algebraMap_mem' := fun c => ⟨_, h_mem_1318 c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hI L R A 𝒩 z h (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  letI := stalk_algebra_of_spec_map 𝒩 z
  letI : Algebra (𝓞 L) (𝒩.left.presheaf.stalk z) :=
    ((algebraMap R (𝒩.left.presheaf.stalk z)).comp (algebraMap (𝓞 L) R)).toAlgebra
  haveI : IsScalarTower (𝓞 L) R (𝒩.left.presheaf.stalk z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hE, h_mem_2241⟩ := hS L R A 𝒩 z
  haveI : Algebra.EssFiniteType (𝓞 L) R := .of_isLocalization R S
  haveI : Algebra.FormallySmooth (𝓞 L) R := .of_isLocalization S
  haveI := Algebra.EssFiniteType.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  haveI := Algebra.FormallySmooth.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  let e : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 L] O :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective g hg) fun c => Subtype.ext (h_mem_1318 c)
  refine ⟨O, ⟨IsLocalRing.of_surjective' g hg.2, ?_, .of_surjective e.toAlgHom e.surjective, .of_equiv e⟩,
    ?_, fun r => ⟨_, hc r⟩⟩
  · refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := hF L R A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  · rw [local_ring_eq_range 𝒩 h]
    rfl

end dedekind_ideal_condition_2

public theorem dedekind_ideal_condition_holds_1 : dedekind_ideal_condition_2 :=
  dedekind_ideal_condition_2.directional_valuation_bound_of_top dedekind_ideal_condition_2.field_ring_extension dedekind_ideal_condition_2.scheme_model_condition
    dedekind_ideal_condition_2.field_ring_descent dedekind_ideal_condition_2.scheme_extension_condition_holds

end w_arith.AbelianHeights_1.Neron_1
