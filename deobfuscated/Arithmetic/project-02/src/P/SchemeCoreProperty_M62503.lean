import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



namespace scheme_core_property
open CategoryTheory AlgebraicGeometry

variable {F : Type} [Field F] (C : SmoothCurve_1 F)

lemma spec_ideal_is_prime (z : Spec (CommRingCat.of F)) : z.asIdeal.IsPrime := PrimeSpectrum.isPrime z

attribute [local instance] spec_ideal_is_prime

def φ (y : C.X) : CommRingCat.of F ⟶ C.X.residueField y :=
  Spec.preimage (C.X.fromSpecResidueField y ≫ C.hom)

lemma spec_map_residue_point (y : C.X) : Spec.map (φ C y) = C.X.fromSpecResidueField y ≫ C.hom :=
  Spec.map_preimage _

lemma residue_field_map_factorization_1 (y : C.X) : φ C y = CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
    (Scheme.Spec.residueFieldIso _ (C.hom y)).inv ≫ C.hom.residueFieldMap y := by
  apply Spec.map_injective
  rw [spec_map_residue_point, Spec.map_comp, Spec.map_comp, Category.assoc,
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

lemma residue_field_map_factorization (y : C.X) : Function.Surjective
    (CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv) := by
  have : (C.hom y).asIdeal.IsMaximal := by
    simpa [(C.hom y).asIdeal.eq_bot_of_prime] using Ideal.bot_isMaximal
  have h1 := (C.hom y).asIdeal.algebraMap_residueField_surjective
  have h2 : Function.Surjective (Scheme.Spec.residueFieldIso _ (C.hom y)).inv :=
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2
  exact h2.comp h1

lemma residue_degree_one_iff_surjective (y : C.X) :
    C.hom.residueDegree y = 1 ↔ Function.Surjective (C.hom.residueFieldMap y) := by
  let := (C.hom.residueFieldMap y).hom.toAlgebra
  unfold Scheme.Hom.residueDegree
  rw [← Subalgebra.bot_eq_top_iff_finrank_eq_one, Algebra.eq_top_iff]
  simp only [Algebra.mem_bot, Set.mem_range]
  exact Iff.rfl

lemma residue_degree_one_iff_surjective_1 (y : C.X) :
    C.hom.residueDegree y = 1 ↔ Function.Surjective (φ C y) := by
  rw [residue_degree_one_iff_surjective, residue_field_map_factorization_1]
  constructor
  · intro h
    exact h.comp (residue_field_map_factorization C y)
  · intro h b
    obtain ⟨a, ha⟩ := h b
    exact ⟨(CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv) a, by rw [← ha]; rfl⟩

lemma residue_degree_pos_of_closed (y : C.X) (hy : IsClosed {y}) : 0 < C.hom.residueDegree y := by
  have : IsFinite (C.X.fromSpecResidueField y ≫ C.hom) := by
    have := isClosed_singleton_iff_isClosedImmersion.mp hy
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  rw [← spec_map_residue_point, IsFinite.SpecMap_iff, residue_field_map_factorization_1] at this
  have hψ : (C.hom.residueFieldMap y).hom.Finite :=
    RingHom.Finite.of_comp_finite (f := (CommRingCat.Hom.hom
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv).comp (algebraMap F _)) this
  let := (C.hom.residueFieldMap y).hom.toAlgebra
  have : Module.Finite _ _ := hψ
  exact Module.finrank_pos

lemma rational_point_factorization (p : C.FieldValuedPoint) : IsIso (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F)))) ∧
    ∀ _ : IsIso (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F)))),
      p.1 = Spec.map (inv (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))))) ≫
        C.X.fromSpecResidueField (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))) := by
  have hp := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField F C.X p.1
  set τ := C.X.descResidueField (Scheme.stalkClosedPointTo p.1)
  have h1 : φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))) ≫ τ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, spec_map_residue_point, Spec.map_id, ← Category.assoc, hp, p.2]
  have hτ : IsIso τ := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨RingHom.injective τ.hom, fun a => ⟨φ C _ a, ?_⟩⟩
    change (φ C _ ≫ τ) a = a
    rw [h1]; rfl
  have h2 : φ C _ = inv τ := IsIso.eq_inv_of_inv_hom_id h1
  refine ⟨by rw [h2]; infer_instance, fun _ => ?_⟩
  have h3 : inv (φ C _) = τ := by simp [h2]
  rw [h3]
  exact hp.symm

lemma residue_field_point_factorization (p : C.FieldValuedPoint) : IsIso (φ C p.exists_balanced_affine_rescaling) ∧
    ∀ _ : IsIso (φ C p.exists_balanced_affine_rescaling),
      p.1 = Spec.map (inv (φ C p.exists_balanced_affine_rescaling)) ≫ C.X.fromSpecResidueField p.exists_balanced_affine_rescaling :=
  rational_point_factorization C p

lemma is_iso_of_surjective_residue_map (y : C.X) (h : Function.Surjective (φ C y)) : IsIso (φ C y) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨RingHom.injective _, h⟩

def filtered_witt_construction (y : C.X) (h : IsIso (φ C y)) : C.FieldValuedPoint :=
  ⟨Spec.map (inv (φ C y)) ≫ C.X.fromSpecResidueField y, by
    rw [Category.assoc, ← spec_map_residue_point, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]⟩

lemma point_of_iso_image (y : C.X) (h : IsIso (φ C y)) : (filtered_witt_construction C y h).exists_balanced_affine_rescaling = y := by
  show C.X.fromSpecResidueField y
    ((Spec.map (inv (φ C y))) (IsLocalRing.closedPoint ↑(CommRingCat.of F))) = y
  exact Scheme.fromSpecResidueField_apply y _

lemma residue_morphism_congr {y z : C.X} (h : y = z) (hy : IsIso (φ C y)) (hz : IsIso (φ C z)) :
    Spec.map (inv (φ C y)) ≫ C.X.fromSpecResidueField y =
      Spec.map (inv (φ C z)) ≫ C.X.fromSpecResidueField z := by
  subst h
  rfl

lemma field_point_injective : Function.Injective (FieldValuedPoint.exists_balanced_affine_rescaling (C := C)) := by
  intro p q h
  obtain ⟨hp, hp'⟩ := residue_field_point_factorization C p
  obtain ⟨hq, hq'⟩ := residue_field_point_factorization C q
  exact Subtype.ext ((hp' hp).trans ((residue_morphism_congr C h hp hq).trans (hq' hq).symm))

end scheme_core_property

theorem scheme_core_property : degree_growth_condition_1 := by
  classical
  intro _ F _ P n
  refine ⟨scheme_core_property.field_point_injective P.C, ?_⟩
  constructor
  · rintro ⟨hcard, exists_weighted_homogeneous_monic_relation⟩
    have hle : ∀ y ∈ P.Δ, (fun _ => 1) y ≤ P.C.hom.residueDegree y :=
      fun y hy => scheme_core_property.residue_degree_pos_of_closed P.C y (P.closed y hy)
    have hsum : ∑ y ∈ P.Δ, (fun _ => 1) y = ∑ y ∈ P.Δ, P.C.hom.residueDegree y := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [hcard]
      exact exists_weighted_homogeneous_monic_relation.symm
    have hiso : ∀ y : P.Δ, CategoryTheory.IsIso (scheme_core_property.φ P.C y.1) := fun y =>
      scheme_core_property.is_iso_of_surjective_residue_map P.C _
        ((scheme_core_property.residue_degree_one_iff_surjective_1 P.C _).mp
          ((Finset.sum_eq_sum_iff_of_le hle).mp hsum y.1 y.2).symm)
    let e : Fin n ≃ P.Δ := (finCongr hcard.symm).trans P.Δ.equivFin.symm
    refine ⟨fun i => scheme_core_property.filtered_witt_construction P.C (e i).1 (hiso (e i)), ?_, ?_⟩
    · intro i j hij
      have := congrArg FieldValuedPoint.exists_balanced_affine_rescaling hij
      simp only [scheme_core_property.point_of_iso_image] at this
      exact e.injective (Subtype.ext this)
    · ext y
      simp only [Finset.mem_coe, Set.mem_range, scheme_core_property.point_of_iso_image]
      constructor
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact (e i).2
  · rintro ⟨y, hy, hΔ⟩
    have hinj : Function.Injective fun i => (y i).exists_balanced_affine_rescaling :=
      (scheme_core_property.field_point_injective P.C).comp hy
    have h_loc_21985 : P.Δ = Finset.univ.image (fun i => (y i).exists_balanced_affine_rescaling) := by
      apply Finset.coe_injective
      rw [hΔ]
      simp
    have hcard : P.Δ.card = n := by
      rw [h_loc_21985, Finset.card_image_of_injective _ hinj]
      simp
    refine ⟨hcard, ?_⟩
    unfold Pair.residue_degree_eq_finrank_of_surjective
    rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, hcard, smul_eq_mul, mul_one]
    intro z hz
    have hz' : z ∈ Set.range fun i => (y i).exists_balanced_affine_rescaling := by
      rw [← hΔ]
      exact hz
    obtain ⟨i, rfl⟩ := hz'
    obtain ⟨h1, -⟩ := scheme_core_property.residue_field_point_factorization P.C (y i)
    exact (scheme_core_property.residue_degree_one_iff_surjective_1 P.C _).mpr
      ((CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mp h1).2

end w_arith.SmoothCurve_1
