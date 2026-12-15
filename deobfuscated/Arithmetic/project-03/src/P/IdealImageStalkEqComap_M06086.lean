module
public import P.WittCoordinateRelations_M53833
public import P.DirectionalValuationBoundOfTop_M69471
public import P.FormallySmoothQuotientMap_M84462
public import P.HeightOneNormBound_M99019
public import P.PolynomialIdealCriterion_M15725

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39

namespace valuation_ring_realization

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing Neron_1 Neron_1.dedekind_ideal_condition_2

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety_1 L} (𝒩 : SmoothSeparatedModel A R)

theorem coordinate_point_comp_structure_map (z : 𝒩.left) :
    𝒩.left.fromSpecStalk z ≫ 𝒩.hom = Spec.map (base_to_stalk_1 𝒩 z) := by
  rw [← cancel_mono (Spec (.of R)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  simp [base_to_stalk_1]

theorem ideal_image_stalk_eq_comap (z : 𝒩.left) (p : PrimeSpectrum (𝒩.left.presheaf.stalk z)) :
    (𝒩.hom (𝒩.left.fromSpecStalk z p)).asIdeal = p.asIdeal.comap (base_to_stalk_1 𝒩 z).hom := by
  show ((𝒩.left.fromSpecStalk z ≫ 𝒩.hom) p).asIdeal = _
  rw [coordinate_point_comp_structure_map]
  rfl

end valuation_ring_realization

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing Neron_1 Neron_1.dedekind_ideal_condition_2
  valuation_ring_realization

public theorem ring_condition_4 : ring_hypothesis := by
  intro _ K _ _ A 𝒩 w z hz hgen
  have h := generic_image_specializes 𝒩 (IsFractionRing.injective (𝓞 K) K) z
  let φ := (stalk_to_function_field 𝒩 h).hom
  have hinj : Function.Injective φ := field_ring_extension K (𝓞 K) A 𝒩 z h
  have hc (r : 𝓞 K) : φ ((base_to_stalk_1 𝒩 z).hom r) = algebraMap (𝓞 K) A.coordinate_field_of_two_families r := by
    rw [scheme_extension_condition_holds K (𝓞 K) A 𝒩 z h r, ← IsScalarTower.algebraMap_apply]
  let O : Subalgebra (𝓞 K) A.coordinate_field_of_two_families := { φ.range with algebraMap_mem' := fun c => ⟨_, hc c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  let e : 𝒩.left.presheaf.stalk z ≃+* O := RingEquiv.ofBijective g hg
  have mem_bot_of_is_algebraic (r : 𝓞 K) : e ((base_to_stalk_1 𝒩 z).hom r) = algebraMap (𝓞 K) O r := Subtype.ext (hc r)
  haveI : IsLocalRing O := .of_surjective' g hg.2
  letI := stalk_algebra_of_spec_map 𝒩 z
  obtain ⟨hE, h_mem_2241⟩ := field_ring_descent K (𝓞 K) A 𝒩 z
  let eA : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 K] O := AlgEquiv.ofRingEquiv (f := e) mem_bot_of_is_algebraic
  haveI h_loc_10963 : Algebra.EssFiniteType (𝓞 K) O := .of_surjective eA.toAlgHom eA.surjective
  haveI h_loc_13705 : Algebra.FormallySmooth (𝓞 K) O := .of_equiv eA
  have hmax : (maximalIdeal (𝒩.left.presheaf.stalk z)).comap (base_to_stalk_1 𝒩 z).hom = w.asIdeal := by
    have := ideal_image_stalk_eq_comap 𝒩 z (closedPoint _)
    rw [Scheme.fromSpecStalk_closedPoint, hz] at this
    exact this.symm
  have h_loc_8144 (r : 𝓞 K) (hr : r ∈ w.asIdeal) : algebraMap (𝓞 K) O r ∈ maximalIdeal O := by
    rw [← hmax, Ideal.mem_comap] at hr
    rw [← mem_bot_of_is_algebraic, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact hr
  have eva_108 : w.asIdeal.map (algebraMap (𝓞 K) O) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top (Ideal.map_le_iff_le_comap.mpr h_loc_8144)
  have h_inj_168 : Function.Injective (algebraMap (𝓞 K) A.coordinate_field_of_two_families) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K A.coordinate_field_of_two_families]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective (𝓞 K) K)
  obtain ⟨P, hP, h_loc_2631, h_loc_4065⟩ := number_ring_factorization.dedekind_extension_condition_holds_2 number_ring_factorization.polynomial_ideal_criterion (𝓞 K) A.coordinate_field_of_two_families O
    w.asIdeal h_inj_168 w.isMaximal w.ne_bot (Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot) h_loc_13705 h_loc_10963 eva_108
  have h_loc_542 : P = maximalIdeal O := by
    refine le_antisymm (le_maximalIdeal hP.ne_top) fun x hx => ?_
    obtain ⟨s, rfl⟩ := e.surjective x
    let p : PrimeSpectrum (𝒩.left.presheaf.stalk z) := ⟨P.comap (e : 𝒩.left.presheaf.stalk z →+* O), Ideal.comap_isPrime _ _⟩
    have hpz : 𝒩.left.fromSpecStalk z p ⤳ z := by
      have : 𝒩.left.fromSpecStalk z p ∈ Set.range (𝒩.left.fromSpecStalk z) := ⟨p, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have hlo_148 : 𝒩.hom (𝒩.left.fromSpecStalk z p) = 𝒩.hom z := by
      apply PrimeSpectrum.ext
      rw [ideal_image_stalk_eq_comap, hz, ← h_loc_2631, Ideal.comap_comap]
      congr 1
      exact RingHom.ext mem_bot_of_is_algebraic
    have hyz : 𝒩.left.fromSpecStalk z p = 𝒩.left.fromSpecStalk z (closedPoint _) :=
      (hgen _ hpz hlo_148).trans Scheme.fromSpecStalk_closedPoint.symm
    have hp : P.comap (e : 𝒩.left.presheaf.stalk z →+* O) = maximalIdeal (𝒩.left.presheaf.stalk z) :=
      congrArg PrimeSpectrum.asIdeal ((𝒩.left.fromSpecStalk z).isEmbedding.injective hyz)
    have hs : s ∈ maximalIdeal (𝒩.left.presheaf.stalk z) := by
      rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff e]
      exact hx
    rw [← hp] at hs
    exact hs
  subst h_loc_542
  have h_le_4107 : (maximalIdeal O).primeCompl ≤ IsUnit.submonoid O := fun x hx => by
    simpa [IsUnit.mem_submonoid_iff, Ideal.primeCompl, mem_maximalIdeal, mem_nonunits_iff] using hx
  let eL : O ≃ₐ[O] Localization.AtPrime (maximalIdeal O) := IsLocalization.atUnits O _ h_le_4107
  haveI : ValuationRing O :=
    { cond' := fun a b => by
        obtain ⟨c, hc⟩ := PreValuationRing.cond' (eL a) (eL b)
        refine ⟨eL.symm c, ?_⟩
        rcases hc with hc | hc
        · left; apply eL.injective; simpa using hc
        · right; apply eL.injective; simpa using hc }
  haveI : IsFractionRing O A.coordinate_field_of_two_families := by
    refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := scheme_model_condition K (𝓞 K) A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  have com_102 (x : A.coordinate_field_of_two_families) : x ∈ O ∨ x⁻¹ ∈ O := by
    rcases ValuationRing.isInteger_or_isInteger O x with ⟨y, hy⟩ | ⟨y, hy⟩
    · left; rw [← hy]; exact y.2
    · right; rw [← hy]; exact y.2
  let V : ValuationSubring K :=
    { O.toSubring.comap (algebraMap K A.coordinate_field_of_two_families) with
      mem_or_inv_mem' := fun c => by
        change algebraMap K A.coordinate_field_of_two_families c ∈ O ∨ algebraMap K A.coordinate_field_of_two_families c⁻¹ ∈ O
        rw [map_inv₀]
        exact com_102 _ }
  have hV : ∀ c : K, c ∈ V ↔ w.valuation K c ≤ 1 := by
    refine number_ring_factorization.height_one_norm_bound K w V (fun r => ?_) fun r hr x hx hrx => ?_
    · change algebraMap K A.coordinate_field_of_two_families (algebraMap (𝓞 K) K r) ∈ O
      rw [← IsScalarTower.algebraMap_apply]
      exact O.algebraMap_mem r
    · have hx' : algebraMap K A.coordinate_field_of_two_families x ∈ O := hx
      refine h_loc_8144 r hr (isUnit_iff_exists_inv.mpr ⟨⟨_, hx'⟩, Subtype.ext ?_⟩)
      change algebraMap (𝓞 K) A.coordinate_field_of_two_families r * algebraMap K A.coordinate_field_of_two_families x = 1
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K, ← map_mul,
        show algebraMap (𝓞 K) K r * x = 1 from hrx, map_one]
  refine ⟨O, ?_, ⟨com_102, h_loc_10963, h_loc_13705⟩, hV⟩
  rw [local_ring_eq_range 𝒩 h]
  rfl

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
