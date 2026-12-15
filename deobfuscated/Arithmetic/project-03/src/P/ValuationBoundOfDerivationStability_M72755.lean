import P.Core_M97261
import P.ParameterIdentities_M80337
import P.ExistsLocalIntegralOfValuationMem_M03451
import P.WittLiftCompStructureMap_M18501

namespace PairedCoreHypotheses.arithmetic_polynomial_condition_5

open int_106 CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : Equ_100} {A B : Abe_100 K}

theorem spec_map_comp_galois (g : compatible_group_actions K) :
    specMap_1 (g.1 : Alg_100 →+* Alg_100) ≫ specMap_1 (algebraMap K Alg_100) = specMap_1 (algebraMap K Alg_100) := by
  rw [exists_dvd_of_box_dimension.spec_map_comp_2, automorphism_fixes_base_map]

noncomputable def hat (A : Abe_100 K) (g : compatible_group_actions K) :
    pullback A.X.hom (specMap_1 (algebraMap K Alg_100)) ⟶ pullback A.X.hom (specMap_1 (algebraMap K Alg_100)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap_1 (g.1 : Alg_100 →+* Alg_100)) (by
    rw [Category.assoc, spec_map_comp_galois, pullback.condition])

noncomputable def valuation_bound_of_derivation_stability (P : TranslatedThresholdFamily A) :
    Spec (.of Alg_100) ⟶ pullback A.X.hom (specMap_1 (algebraMap K Alg_100)) :=
  pullback.lift P.derivation_compatibility_of_realizations (𝟙 _) ((exists_dvd_of_box_dimension.witt_lift_comp_structure_map P).trans (Category.id_comp _).symm)

theorem spec_map_composition (g : compatible_group_actions K) (P : TranslatedThresholdFamily A) :
    valuation_bound_of_derivation_stability (g • P) ≫ hat A g = specMap_1 (g.1 : Alg_100 →+* Alg_100) ≫ valuation_bound_of_derivation_stability P := by
  apply pullback.hom_ext
  · simp only [hat, valuation_bound_of_derivation_stability, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [hat, valuation_bound_of_derivation_stability, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem commuting_lefschetz_conjugate {φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B} (h : CommutingLefschetzData φ) (g : compatible_group_actions K) :
    CommutingLefschetzData ((DistribSMul.toAddMonoidHom (TranslatedThresholdFamily B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (TranslatedThresholdFamily A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨hat A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, spec_map_comp_galois]
  · obtain rfl : s = valuation_bound_of_derivation_stability (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, valuation_bound_of_derivation_stability, pullback.lift_fst]) (by rw [h₂, valuation_bound_of_derivation_stability, pullback.lift_snd])
    rw [← Category.assoc, spec_map_composition, Category.assoc,
      ← h _ (valuation_bound_of_derivation_stability (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

theorem exists_siegel_combination_matrix {Ω : Type} [Field Ω] (B : Abe_100 K) (m : Spec (.of Ω) ⟶ B.X.left) :
    ∃ (R : CommRingCat) (j : Spec R ⟶ B.X.left) (_ : IsOpenImmersion j) (a : R ⟶ .of Ω)
      (b : CommRingCat.of K ⟶ R), Spec.map a ≫ j = m ∧ Spec.map b = j ≫ B.X.hom ∧
        b.hom.FiniteType := by
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (m x))
  have hr : Set.range m ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j m hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ B.X.hom)
  refine ⟨R, j, inferInstance, a, b, by rw [ha, IsOpenImmersion.lift_fac], hb, ?_⟩
  rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
  infer_instance

theorem tensor_fixed_of_fixes_generators {R : Type} [CommRing R] [Algebra K R] (c : R ⊗[K] Alg_100) : ∃ S : Finset Alg_100,
    ∀ σ : R ⊗[K] Alg_100 →+* R ⊗[K] Alg_100, (∀ r : R, σ (r ⊗ₜ 1) = r ⊗ₜ 1) →
      (∀ z ∈ S, σ (1 ⊗ₜ z) = 1 ⊗ₜ z) → σ c = c := by
  classical
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun σ _ _ => map_zero σ⟩
  | tmul r z =>
    refine ⟨{z}, fun σ h h' => ?_⟩
    have : r ⊗ₜ[K] z = (r ⊗ₜ 1) * (1 ⊗ₜ z) := by simp
    rw [this, map_mul, h, h' z (by simp)]
  | add c d hc hd =>
    obtain ⟨S, hS⟩ := hc
    obtain ⟨T, hT⟩ := hd
    exact ⟨S ∪ T, fun σ h h' => by
      rw [map_add, hS σ h fun z hz => h' z (by simp [hz]), hT σ h fun z hz => h' z (by simp [hz])]⟩

theorem integral_abelian_variety_base_change (A : Abe_100 K) :
    IsIntegral (pullback A.X.hom (specMap_1 (algebraMap K Alg_100))) :=
  have : IsLocallyNoetherian (pullback A.X.hom (specMap_1 (algebraMap K Alg_100))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)

theorem exists_generic_evaluation (A : Abe_100 K) : ∃ (Ω : Type) (_ : Field Ω)
    (η : Spec (.of Ω) ⟶ pullback A.X.hom (specMap_1 (algebraMap K Alg_100))) (_ : IsDominant η)
    (σ : compatible_group_actions K → Ω →+* Ω), (∀ g, specMap_1 (σ g) ≫ η = η ≫ hat A g) ∧
      ∀ x : Ω, ∃ S : Finset Alg_100, ∀ g : compatible_group_actions K, (∀ z ∈ S, g.1 z = z) → σ g x = x := by
  classical
  obtain ⟨R, j, _, a, b, -, hb, -⟩ := exists_siegel_combination_matrix A (0 : TranslatedThresholdFamily A).derivation_compatibility_of_realizations
  let _ : Algebra K R := b.hom.toAlgebra
  have := integral_abelian_variety_base_change A
  have : Nontrivial (R ⊗[K] Alg_100) := by
    have : Nontrivial R := a.hom.domain_nontrivial
    exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K R Alg_100
      (algebraMap K Alg_100).injective
  let k : Spec (.of (R ⊗[K] Alg_100)) ⟶ pullback A.X.hom (specMap_1 (algebraMap K Alg_100)) :=
    (pullbackSpecIso K R Alg_100).inv ≫ pullback.map _ _ _ _ j (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hb) (by simp)
  have shifted_commutator_sandwich_eq_zero : k ≫ pullback.fst _ _ = specMap_1 Algebra.TensorProduct.includeLeftRingHom ≫ j := by
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]
  have mul_106 : k ≫ pullback.snd _ _ =
      specMap_1 (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := Alg_100)).toRingHom := by
    rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSpecIso_inv_snd]
    rfl
  have : IsOpenImmersion k := inferInstance
  have : IsDomain (R ⊗[K] Alg_100) :=
    (affine_isIntegral_iff (.of (R ⊗[K] Alg_100))).1 (isIntegral_of_isOpenImmersion k)
  have : IsDominant k := ⟨k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have inj := IsFractionRing.injective (R ⊗[K] Alg_100) (FractionRing (R ⊗[K] Alg_100))
  have : IsDominant (specMap_1 (algebraMap (R ⊗[K] Alg_100) (FractionRing (R ⊗[K] Alg_100)))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 
      (((RingHom.injective_iff_ker_eq_bot _).1 inj).trans_le bot_le)⟩
  let t : compatible_group_actions K → R ⊗[K] Alg_100 ≃+* R ⊗[K] Alg_100 := fun g => (Algebra.TensorProduct.congr
    (AlgEquiv.refl (R := K) (A₁ := R)) 
      ({ g.1 with commutes' := fun z => g.2 z z.2 } : Alg_100 ≃ₐ[K] Alg_100)).toRingEquiv
  have ht : ∀ g (r : R) (z : Alg_100), t g (r ⊗ₜ z) = r ⊗ₜ g.1 z := fun _ _ _ => rfl
  let σ : compatible_group_actions K → FractionRing (R ⊗[K] Alg_100) →+* FractionRing (R ⊗[K] Alg_100) := fun g =>
    (IsFractionRing.ringEquivOfRingEquiv (t g) : FractionRing (R ⊗[K] Alg_100) ≃+* _).toRingHom
  have hσ : ∀ g c, σ g (algebraMap (R ⊗[K] Alg_100) _ c) = algebraMap (R ⊗[K] Alg_100) _ (t g c) :=
    fun g c => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  refine ⟨FractionRing (R ⊗[K] Alg_100), inferInstance, specMap_1 (algebraMap _ _) ≫ k, inferInstance, σ,
    fun g => pullback.hom_ext ?_ ?_, fun x => ?_⟩
  · simp only [Category.assoc, hat, pullback.lift_fst, shifted_commutator_sandwich_eq_zero]
    simp only [← Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2]
    congr 2
    exact RingHom.ext fun r => (hσ g (r ⊗ₜ 1)).trans (by rw [ht, map_one]; rfl)
  · simp only [Category.assoc, hat, pullback.lift_snd, mul_106, reassoc_of% mul_106, exists_dvd_of_box_dimension.spec_map_comp_2]
    congr 1
    exact RingHom.ext fun z => hσ g (1 ⊗ₜ z)
  · obtain ⟨c, d, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⊗[K] Alg_100) x
    obtain ⟨S, hS⟩ := tensor_fixed_of_fixes_generators c
    obtain ⟨T, hT⟩ := tensor_fixed_of_fixes_generators d
    refine ⟨S ∪ T, fun g hg => ?_⟩
    have e1 : ∀ r : R, t g (r ⊗ₜ 1) = r ⊗ₜ 1 := fun r => by rw [ht, map_one]
    have e2 : ∀ z ∈ S ∪ T, t g (1 ⊗ₜ z) = 1 ⊗ₜ z := fun z hz => by rw [ht, hg z hz]
    rw [map_div₀, hσ, hσ]
    exact congrArg₂ (fun u v => algebraMap _ _ u / algebraMap _ _ v)
      (hS (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))
      (hT (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))

theorem exists_finite_equivariance_support {φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B} (h : CommutingLefschetzData φ) : ∃ S : Finset Alg_100, ∀ g : compatible_group_actions K,
    (∀ z ∈ S, g.1 z = z) → ∀ P, φ (g • P) = g • φ P := by
  classical
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨Ω, _, η, _, σ, h1, h2⟩ := exists_generic_evaluation A
  obtain ⟨R, j, _, a, b, ha, hb, hft⟩ := exists_siegel_combination_matrix B (η ≫ f)
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  choose S hS using h2
  refine ⟨T.biUnion fun r => S (a r), fun g hg P => WittCoordinateLift.ext ?_⟩
  have exists_invariant_of_bounded_degree : (hat A g ≫ f) ≫ B.X.hom = f ≫ B.X.hom := by
    rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, spec_map_comp_galois]
  have e0 : b ≫ a ≫ CommRingCat.ofHom (σ g) = b ≫ a := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Category.assoc, hb, reassoc_of% ha]
    rw [reassoc_of% h1 g, ← Category.assoc (hat A g), exists_invariant_of_bounded_degree]
  have e1 : a ≫ CommRingCat.ofHom (σ g) = a := by
    ext z
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    show σ g (a z) = a z
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact hS _ g fun w hw => hg w (Finset.mem_biUnion.2 ⟨y, hy, hw⟩)
    | algebraMap y => exact congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) e0
    | add y y' _ _ h h' => rw [map_add, map_add, h, h']
    | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']
  have := integral_abelian_variety_base_change A
  have e2 : hat A g ≫ f = f := ext_of_isDominant_of_isSeparated B.X.hom exists_invariant_of_bounded_degree η (by
    rw [← reassoc_of% h1 g, ← ha, ← Category.assoc, ← Spec.map_comp, e1])
  show _ = specMap_1 (g.1 : Alg_100 →+* Alg_100) ≫ (φ P).derivation_compatibility_of_realizations
  rw [h P (valuation_bound_of_derivation_stability P) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
    h _ (valuation_bound_of_derivation_stability (g • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _), ← Category.assoc,
    ← spec_map_composition, Category.assoc, e2]

end PairedCoreHypotheses.arithmetic_polynomial_condition_5
