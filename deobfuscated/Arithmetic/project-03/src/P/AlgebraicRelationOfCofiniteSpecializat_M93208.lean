import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.ExistsRingMapsWithNilpotentImages_M29018
import P.LinearMapOfSpanningKernel_M13168
import P.SpecializationComparison_M72377
import P.PointMapInjective_M26732
import P.ExistsAlgEquivOfFixedValues_M19504
import P.ExistsFinitePointwiseStabilizerWitness_M16361
import P.MemRangeOfFixedByAut_M50096

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K F M M' : Equ_100} {A : Abe_100 K} {B : Abe_100 F} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ BoundedCoefficientFamily A e}
  {j' : V (Fin g') →+ BoundedCoefficientFamily B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {π' : auxiliary_index_type (Fin g') →+ PairedCoreHypotheses.TranslatedThresholdFamily B}
section
open Limits maximal_valuation_difference MonObj

theorem exists_spec_map_factorization_2 {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z) {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = specMap_1 w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by rw [specMap_1, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

theorem spec_map_injective_2 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S} (h : specMap_1 a = specMap_1 b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem spec_map_field_epi {L : Type} [Field L] (i : L →+* ℂ) : Epi (specMap_1 i) := by
  have : Flat (specMap_1 i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (specMap_1 i) := ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem descend_invariant_complex_point {Z : Scheme.{0}} {L : Type} [Field L] (i : L →+* ℂ) (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → specMap_1 (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, specMap_1 i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := exists_spec_map_factorization_2 y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using mem_range_of_fixed_by_aut_1 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, exists_dvd_of_box_dimension.spec_map_comp_2] at this
      exact RingHom.congr_fun (spec_map_injective_2 this) r
  refine ⟨specMap_1 ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ, ?_⟩
  rw [← Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2]
  exact congrArg (specMap_1 · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

theorem exists_dominant_stalk_map {W : Scheme.{0}} [IsIntegral W] (t : W ⟶ Spec (.of Alg_100)) [LocallyOfFiniteType t]
    (e : Alg_100 →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (specMap_1 i ≫ W.fromSpecStalk _) ≫ t = specMap_1 e ∧ IsDominant (specMap_1 i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, specMap_1 (σ : ℂ →+* ℂ) ≫ specMap_1 i ≫ W.fromSpecStalk _ = ξ := by
  have := countable_algebraic_numbers_1
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of Alg_100), ⊤) :=
      (Scheme.ΓSpecIso (.of Alg_100)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of Alg_100), ⊤)) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := exists_common_closed_extension e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have ist_101 : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((ist_101 _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact exists_dvd_of_box_dimension.spec_map_comp_2 (r.comp i₀) a.hom
  · refine Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))
    rintro _ rfl
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ (Subsingleton.elim
      (α := PrimeSpectrum W.functionField) _ _)).trans Scheme.fromSpecStalk_closedPoint)
  · have q : ξ (IsLocalRing.closedPoint ℂ) = genericPoint W := IsGenericPoint.eq
      ((hξ.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        rfl)).closure_eq) (genericPoint_spec W)
    obtain ⟨b, hb⟩ : ∃ b : W.presheaf.stalk (genericPoint W) ⟶ .of ℂ,
        Spec.map b ≫ W.fromSpecStalk _ = ξ :=
      q ▸ ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ⟩
    obtain ⟨σ, hσ⟩ := exists_action_comp_embedding (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2, ← hb]
    exact congrArg (specMap_1 · ≫ _) (RingHom.ext (g := b.hom) hσ)

theorem dominant_cover_compatibility {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W] (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (map_zeta_ratio_inv_action : ∀ i, ζ i ≫ C.f i = ξ) (determinant_product_equations_of_fintype : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have admissible_polynomial_family_estimate := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (map_zeta_ratio_inv_action P).trans (map_zeta_ratio_inv_action P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, map_zeta_ratio_inv_action]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, determinant_product_equations_of_fintype, determinant_product_equations_of_fintype]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% admissible_polynomial_family_estimate P, w], admissible_polynomial_family_estimate⟩

def algebraic_relation_of_cofinite_specializations {T : Scheme.{0}} (t : T ⟶ Spec (.of Alg_100)) (P : PairedCoreHypotheses.TranslatedThresholdFamily A) :
    Over.mk (t ≫ specMap_1 (algebraMap K Alg_100)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ spec (algebraMap K Alg_100)) ≫ P.hom

theorem spec_point_restrict_scalars {T : Scheme.{0}} {t : T ⟶ Spec (.of Alg_100)} {R : Type} [CommRing R] {c : Alg_100 →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = specMap_1 c) {a} (ha : c.comp (algebraMap K Alg_100) = a)
    (x : Over.mk (t ≫ specMap_1 (algebraMap K Alg_100)) ⟶ A.X) {Q : WittCoordinateLift A a} (h : s ≫ x.left = Q.derivation_compatibility_of_realizations)
    (P : PairedCoreHypotheses.TranslatedThresholdFamily A) : s ≫ (x * algebraic_relation_of_cofinite_specializations t P).left = (Q + WittCoordinateLift.map A c ha P).derivation_compatibility_of_realizations := by
  have := MonObj.comp_mul (exists_level_compatible_map t ha s hs) x (algebraic_relation_of_cofinite_specializations t P)
  rw [show exists_level_compatible_map t ha s hs ≫ x = Q.hom from Over.OverMorphism.ext h,
    show exists_level_compatible_map t ha s hs ≫ algebraic_relation_of_cofinite_specializations t P = (WittCoordinateLift.map A c ha P).hom from Over.OverMorphism.ext
      ((Category.assoc s t P.derivation_compatibility_of_realizations).symm.trans (congrArg (· ≫ P.derivation_compatibility_of_realizations) hs))] at this
  exact congrArg CommaMorphism.left this

theorem witt_map_identity (P : PairedCoreHypotheses.TranslatedThresholdFamily A) : WittCoordinateLift.map A (RingHom.id Alg_100) (id_comp_algebra_map K) P = P :=
  WittCoordinateLift.ext ((congrArg (· ≫ P.derivation_compatibility_of_realizations) (spec_map_id Alg_100)).trans (Category.id_comp _))

def average_endomorphism (P : PairedCoreHypotheses.TranslatedThresholdFamily A) : disjoint_average_norm_dist_bounds A ⟶ disjoint_average_norm_dist_bounds A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * algebraic_relation_of_cofinite_specializations (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem translation_comp_snd (P : PairedCoreHypotheses.TranslatedThresholdFamily A) : average_endomorphism P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem witt_translation_formula {R : Type} [CommRing R] {c : Alg_100 →+* R} {a}
    (ha : c.comp (algebraMap K Alg_100) = a) (Q : WittCoordinateLift A a) (P : PairedCoreHypotheses.TranslatedThresholdFamily A) :
    valuation_bound_of_derivation_stability c ha Q ≫ average_endomorphism P = valuation_bound_of_derivation_stability c ha (Q + WittCoordinateLift.map A c ha P) := pullback.hom_ext
  (by rw [Category.assoc, average_endomorphism, pullback.lift_fst, pullback_lift_fst]
      exact spec_point_restrict_scalars (lift_comp_pullback_snd _ _ _) ha _ (pullback_lift_fst _ _ _) P)
  (by rw [Category.assoc, translation_comp_snd, lift_comp_pullback_snd, lift_comp_pullback_snd])

theorem translation_comp_eq_id {P Q : PairedCoreHypotheses.TranslatedThresholdFamily A} (h : P + Q = 0) : average_endomorphism P ≫ average_endomorphism Q = 𝟙 _ := pullback.hom_ext
  (algebraic_over_generated_field_1 (by simp only [Category.assoc, pullback.condition, translation_comp_snd_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, witt_translation_formula_assoc, witt_translation_formula_assoc, add_assoc, ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, translation_comp_snd, translation_comp_snd, Category.id_comp])

instance (P : PairedCoreHypotheses.TranslatedThresholdFamily A) : IsIso (average_endomorphism P) :=
  ⟨average_endomorphism (-P), translation_comp_eq_id (add_neg_cancel P), translation_comp_eq_id (neg_add_cancel P)⟩

theorem exists_point_of_section {R : Type} [CommRing R] {c : Alg_100 →+* R} {a} (ha : c.comp (algebraMap K Alg_100) = a)
    {s : Spec (.of R) ⟶ disjoint_average_norm_dist_bounds A} (hs : s ≫ pullback.snd _ _ = specMap_1 c) : ∃ Q, s = valuation_bound_of_derivation_stability c ha Q :=
  ⟨witt_lift_of_spec_map (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, exists_dvd_of_box_dimension.spec_map_comp_2, ha]),
    pullback.hom_ext (by rw [pullback_lift_fst]; rfl) (by rw [lift_comp_pullback_snd, hs])⟩

theorem is_algebraic_of_mul_le_span_pow (f : BoundedCoefficientFamily A e →+ BoundedCoefficientFamily B e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (exists_alg_equiv_of_fixed_values A (fun z _ => k z) Q) = exists_alg_equiv_of_fixed_values B (fun z _ => k z) (f Q)) :
    ∃ φ : PairedCoreHypotheses.TranslatedThresholdFamily A →+ PairedCoreHypotheses.TranslatedThresholdFamily B, CommutingLefschetzData φ ∧ ∀ P, WittCoordinateLift.map B e rfl (φ P) = f (WittCoordinateLift.map A e rfl P) := by
  have := spec_map_field_epi e
  choose φ hφ using fun P : PairedCoreHypotheses.TranslatedThresholdFamily A => show ∃ R, WittCoordinateLift.map B e rfl R = f (WittCoordinateLift.map A e rfl P) by
    obtain ⟨y, hy⟩ := descend_invariant_complex_point e (f (WittCoordinateLift.map A e rfl P)).derivation_compatibility_of_realizations fun σ k => congrArg WittCoordinateLift.derivation_compatibility_of_realizations
      ((h σ k _).symm.trans (congrArg f (ThetaLevelHypotheses.ring_hom_comp_compatible (RingHom.ext k) _ _ rfl P)))
    exact ⟨witt_lift_of_spec_map y (by rw [← cancel_epi (specMap_1 e), reassoc_of% hy, exists_dvd_of_box_dimension.witt_lift_comp_structure_map, exists_dvd_of_box_dimension.spec_map_comp_2]),
      WittCoordinateLift.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => point_map_injective B e rfl (by simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, ist_101, ite_101, ite_102⟩ := exists_dominant_stalk_map (pullback.snd _ _ : disjoint_average_norm_dist_bounds A ⟶ _) e
  obtain ⟨Q, hQ⟩ := exists_point_of_section rfl ist_101
  have mv : ∀ (σ : RingAut ℂ) R, specMap_1 (σ : ℂ →+* ℂ) ≫ valuation_bound_of_derivation_stability e rfl Q = valuation_bound_of_derivation_stability e rfl R →
      specMap_1 (σ : ℂ →+* ℂ) ≫ (f Q).derivation_compatibility_of_realizations = (f R).derivation_compatibility_of_realizations := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, lift_comp_pullback_snd, pullback_lift_fst, exists_dvd_of_box_dimension.spec_map_comp_2] at k k'
    exact congrArg WittCoordinateLift.derivation_compatibility_of_realizations ((h σ (RingHom.congr_fun (spec_map_injective_2 k)) Q).symm.trans (congrArg f (WittCoordinateLift.ext k')))
  obtain ⟨y, hy⟩ := descend_invariant_complex_point i (f Q).derivation_compatibility_of_realizations fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2, RingHom.ext (f := RingHom.comp _ i) k])
  have := spec_map_field_epi i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : disjoint_average_norm_dist_bounds A ⟶ _) ≫ specMap_1 (algebraMap F Alg_100)) B.X.hom (x := genericPoint _) y
    ((cancel_epi (specMap_1 i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, exists_dvd_of_box_dimension.witt_lift_comp_structure_map, ← exists_dvd_of_box_dimension.spec_map_comp_2, ← ist_101, Category.assoc, Category.assoc])))
  obtain ⟨ξ, n1, power_growth_estimate_of_le_pow⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = valuation_bound_of_derivation_stability e rfl Q ∧ ξ ≫ ρ = (f Q).derivation_compatibility_of_realizations :=
    ⟨specMap_1 i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at ite_101 ite_102
  let t := U.ι ≫ (pullback.snd _ _ : disjoint_average_norm_dist_bounds A ⟶ _)
  let r : Over.mk (t ≫ specMap_1 (algebraMap F Alg_100)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (disjoint_average_norm_dist_bounds A) := LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : disjoint_average_norm_dist_bounds A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = specMap_1 (RingHom.id Alg_100) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (spec_map_id Alg_100).symm⟩
  obtain ⟨P₀, h₀⟩ := exists_point_of_section (id_comp_algebra_map K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ average_endomorphism (P - P₀) = valuation_bound_of_derivation_stability _ (id_comp_algebra_map K) P := fun P => by
    rw [reassoc_of% h₀, witt_translation_formula, witt_map_identity, add_sub_cancel]
  let R₀ : PairedCoreHypotheses.TranslatedThresholdFamily B := witt_lift_of_scheme_point (exists_level_compatible_map t (id_comp_algebra_map F) s hs ≫ r)
  let C : (disjoint_average_norm_dist_bounds A).OpenCover := Scheme.Cover.mkOfCovers (PairedCoreHypotheses.TranslatedThresholdFamily A) (fun _ => U)
    (fun P => U.ι ≫ average_endomorphism (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ average_endomorphism (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := exists_point_of_section (id_comp_algebra_map K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : disjoint_average_norm_dist_bounds A ⟶ _) z determinant_product_equations_of_fintype).trans (spec_map_id Alg_100).symm)
      refine map_zeta_ratio_inv_action (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint Alg_100), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ map_zeta_ratio_inv_action determinant_product_equations_of_fintype using fun P : PairedCoreHypotheses.TranslatedThresholdFamily A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ average_endomorphism (P - P₀) = valuation_bound_of_derivation_stability e rfl Q ∧ ζ ≫ (r * algebraic_relation_of_cofinite_specializations t (φ P - R₀)).left =
        (f Q + f (WittCoordinateLift.map A e rfl P₀) - WittCoordinateLift.map B e rfl R₀).derivation_compatibility_of_realizations by
    obtain ⟨σ, hσ⟩ := ite_102 (valuation_bound_of_derivation_stability e rfl Q ≫ average_endomorphism (P₀ - P)) inferInstance
    refine ⟨specMap_1 (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, translation_comp_eq_id (by abel), Category.comp_id], ?_⟩
    rw [witt_translation_formula] at hσ
    refine (spec_point_restrict_scalars (c := e) (by rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, lift_comp_pullback_snd]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ power_growth_estimate_of_le_pow).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ := dominant_cover_compatibility C (fun P => (r * algebraic_relation_of_cofinite_specializations t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ specMap_1 (algebraMap F Alg_100)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ average_endomorphism _) ≫ _
      rw [Category.assoc, Category.assoc, translation_comp_snd_assoc])) ζ map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  refine ⟨G, g1, fun P q bracket_quadratic_form_le definable_formula_exists_arrays => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ average_endomorphism (P - P₀) := (pullback.hom_ext (by rw [bracket_quadratic_form_le, pullback_lift_fst])
    (by rw [definable_formula_exists_arrays, lift_comp_pullback_snd, spec_map_id])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (spec_point_restrict_scalars hs (id_comp_algebra_map F) r (Q := R₀) rfl _).symm
  rw [witt_map_identity, add_sub_cancel]
  rfl

end

end finite_place_sum.ControlledFiberMap

end
