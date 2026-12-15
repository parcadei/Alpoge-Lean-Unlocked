import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace ded_100

open CategoryTheory AlgebraicGeometry

variable {X : Scheme.{0}} [IsIntegral X]

theorem inj (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem is_unit_iff_finite_place_eq_one (x : X) (a : X.presheaf.stalk x) :
    IsUnit a ↔ is_unit_at x (algebraMap (X.presheaf.stalk x) X.functionField a) := by
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have h1 : algebraMap (X.presheaf.stalk x) X.functionField a *
        algebraMap (X.presheaf.stalk x) X.functionField b = 1 := by
      rw [← map_mul, hb, map_one]
    refine ⟨left_ne_zero_of_mul_eq_one h1, ⟨a, rfl⟩, ⟨b, ?_⟩⟩
    exact (eq_inv_of_mul_eq_one_right h1).symm ▸ rfl
  · rintro ⟨eva_108, -, ⟨b, hb⟩⟩
    refine IsUnit.of_mul_eq_one b (inj x ?_)
    rw [map_mul, map_one, hb, mul_inv_cancel₀ eva_108]

noncomputable def option_equiv_marked_label (x : X) : X.presheaf.stalk x ≃+* localRing_1 x :=
  RingEquiv.ofBijective (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    ⟨fun _ _ h => inj x (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

theorem stalk_value_eq_algebra_map (x : X) (a : X.presheaf.stalk x) :
    (option_equiv_marked_label x a : X.functionField) = algebraMap (X.presheaf.stalk x) X.functionField a := rfl

theorem field_hom_is_local_2 {K K' : Type} [Field K] [Field K'] (σ : K →+* K') : IsLocalHom σ :=
  ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩

theorem algebra_map_germ_eq_generic_germ (U : X.Opens) (h : genericPoint X ∈ U) (x : X) (hx : x ∈ U)
    (a : Γ(X, U)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx _ a

omit [IsIntegral X] in
theorem germ_closed_point_eq {L : Type} [Field L] (q₁ q₂ : Spec (.of L) ⟶ X) (e : q₁ = q₂) (U : X.Opens)
    (h₁ : combine_projector_height_bounds q₁ ∈ U) (h₂ : combine_projector_height_bounds q₂ ∈ U) :
    X.presheaf.germ U _ h₁ ≫ Scheme.stalkClosedPointTo q₁ =
      X.presheaf.germ U _ h₂ ≫ Scheme.stalkClosedPointTo q₂ := by
  subst e; rfl

theorem germ_closed_point_compatibility {L : Type} [Field L] (q : Spec (.of L) ⟶ X) (x : X)
    (ψ : X.presheaf.stalk x ⟶ CommRingCat.of L) (hx : combine_projector_height_bounds q = x)
    (hψ : ∀ (U : X.Opens) (hU : combine_projector_height_bounds q ∈ U),
      X.presheaf.germ U _ hU ≫ Scheme.stalkClosedPointTo q = X.presheaf.germ U x (hx ▸ hU) ≫ ψ)
    (f : X.functionField) (z : L) :
    has_rational_function_value q f z ↔ ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = f ∧ ψ a = z := by
  subst hx
  have : Scheme.stalkClosedPointTo q = ψ :=
    TopCat.Presheaf.stalk_hom_ext _ fun U hU => hψ U hU
  simp only [has_rational_function_value, this]

theorem prime_specialization_of_uniformizer : ded_100 := by
  intro X _ L _ p
  have com_102 : ∀ f z, has_rational_function_value p f z ↔ ∃ a : X.presheaf.stalk (combine_projector_height_bounds p),
      algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · let e := option_equiv_marked_label (combine_projector_height_bounds p)
    refine ⟨(Scheme.stalkClosedPointTo p).hom.comp e.symm.toRingHom, ?_, ?_⟩
    · intro f z
      rw [com_102]
      constructor
      · rintro ⟨a, rfl, rfl⟩
        refine ⟨⟨a, rfl⟩, ?_⟩
        have : (⟨_, ⟨a, rfl⟩⟩ : localRing_1 (combine_projector_height_bounds p)) = e a := rfl
        simp [this]
      · rintro ⟨h, rfl⟩
        refine ⟨e.symm ⟨f, h⟩, ?_, rfl⟩
        rw [← stalk_value_eq_algebra_map, RingEquiv.apply_symm_apply]
    · intro f
      have hf : f.1 = algebraMap _ X.functionField (e.symm f) := by
        rw [← stalk_value_eq_algebra_map, RingEquiv.apply_symm_apply]
      rw [hf, ← is_unit_iff_finite_place_eq_one, RingHom.comp_apply, ← isUnit_iff_ne_zero]
      exact isUnit_map_iff _ _
  · intro U h a z hx
    rw [com_102]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨hx, congrArg _ (inj _ ?_)⟩
      rw [hb, algebra_map_germ_eq_generic_germ U h _ hx]
    · rintro ⟨hx', rfl⟩
      exact ⟨_, algebra_map_germ_eq_generic_germ U h _ hx' a, rfl⟩
  · intro L' _ σ
    have : IsLocalHom σ := field_hom_is_local_2 σ
    have : IsLocalHom (CommRingCat.ofHom σ).hom := field_hom_is_local_2 σ
    have exists_ad_nilpotent_eigenvector_of_row_pairings : combine_projector_height_bounds (spec σ ≫ p) = combine_projector_height_bounds p :=
      (Scheme.Hom.comp_apply (spec σ) p _).trans (congrArg p Spec_closedPoint)
    refine ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, fun f z' => ?_⟩
    have : IsLocalHom (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ).hom :=
      CommRingCat.isLocalHom_comp _ _
    have heq : spec σ ≫ p =
        Spec.map (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) ≫
          X.fromSpecStalk (combine_projector_height_bounds p) := by
      rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    rw [germ_closed_point_compatibility (spec σ ≫ p) (combine_projector_height_bounds p)
      (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) exists_ad_nilpotent_eigenvector_of_row_pairings
      (fun U hU => (germ_closed_point_eq _ _ heq U hU (heq ▸ hU)).trans
        (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk _ U _))]
    simp only [com_102]
    constructor
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
      exact ⟨a, rfl, rfl⟩

end ded_100


theorem scheme_criterion_2 : admissibility_core_hypothesis_1 := by
  exact fun _ _ => ded_100.prime_specialization_of_uniformizer

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
