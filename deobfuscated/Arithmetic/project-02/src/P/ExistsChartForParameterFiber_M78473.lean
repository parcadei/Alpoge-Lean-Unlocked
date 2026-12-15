import P.ExistsQuarticDuplicationMatrix_M97013
noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1.integer_integral_estimate
open CategoryTheory AlgebraicGeometry SmoothCurve_1

lemma mem_basic_open_iff_not_mem_prime_3 {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) (y : U) (a : Γ(X, U)) :
    (y : X) ∈ X.basicOpen a ↔ a ∉ (hU.primeIdealOf y).asIdeal := by
  let p : Spec Γ(X, U) := hU.primeIdealOf y
  have hp : hU.fromSpec p = y := hU.fromSpec_primeIdealOf y
  rw [← hp]
  change p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen _ _

lemma generic_point_mem_of_affine_cover {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) : genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨y, trivial, hy⟩

lemma generic_germ_restriction {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) (g : Γ(X, W)) :
    algebraMap (X.presheaf.stalk y) X.functionField ((X.presheaf.germ W y hy).hom g) =
      (X.presheaf.germ W (genericPoint X) (generic_point_mem_of_affine_cover W y hy)).hom g :=
  TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hy ((genericPoint_spec X).specializes trivial) g

theorem exists_chart_for_parameter_fiber (exists_map_of_projective_relations : CurveArithmeticHypotheses) {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : SmoothCurve_1 E) [Algebra A C.field] [IsScalarTower A E C.field] {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of A)) (e : 𝒳.functionField ≃+* C.field)
    (he : ∀ a, e (constants_1 f a) = algebraMap A C.field a) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U))
    (hc : AnalyticGroupCoordinatesAtOne f U δ) (y : 𝒳) (hy : y ∈ U) :
    (f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a) := by
  obtain ⟨V, h, hU, hV, d, h_lt_315, hd, -⟩ := hc
  let self_adjoint_projection_unit : U := ⟨y, hy⟩
  have hfy : f y ∈ V := h hy
  let h_loc_20914 : V := ⟨f y, hfy⟩
  let R := Γ(Spec (.of A), V)
  let B := Γ(𝒳, U)
  let S := 𝒳.presheaf.stalk (self_adjoint_projection_unit : 𝒳)
  let LieRepresentationData := (Spec (.of A)).presheaf.stalk (h_loc_20914 : Spec (.of A))
  let EtaleSolution := Γ(Spec (.of A), ⊤)
  letI : Algebra R B := (f.appLE V U h).hom.toAlgebra
  letI : Algebra B S := (𝒳.presheaf.germ U y hy).hom.toAlgebra
  letI : Algebra R LieRepresentationData := ((Spec (.of A)).presheaf.germ V (f y) hfy).hom.toAlgebra
  have : IsLocalization.AtPrime S (hU.primeIdealOf self_adjoint_projection_unit).asIdeal := hU.isLocalization_stalk self_adjoint_projection_unit
  have : IsLocalization.AtPrime LieRepresentationData (hV.primeIdealOf h_loc_20914).asIdeal := hV.isLocalization_stalk h_loc_20914
  letI : Algebra LieRepresentationData S := (f.stalkMap y).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R LieRepresentationData S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (𝒳.presheaf.germ U y hy).hom ((f.appLE V U h).hom r) =
      (f.stalkMap y).hom (((Spec (.of A)).presheaf.germ V (f y) hfy).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  letI : Algebra S C.field := (e.toRingHom.comp (algebraMap S 𝒳.functionField)).toAlgebra
  have : IsFractionRing S C.field :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors S) (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))
  letI : Algebra LieRepresentationData C.field := ((algebraMap S C.field).comp (algebraMap LieRepresentationData S)).toAlgebra
  have : IsScalarTower LieRepresentationData S C.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A EtaleSolution := (Scheme.ΓSpecIso (.of A)).inv.hom.toAlgebra
  letI : Algebra EtaleSolution LieRepresentationData := ((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom.toAlgebra
  letI : Algebra A LieRepresentationData := ((algebraMap EtaleSolution LieRepresentationData).comp (algebraMap A EtaleSolution)).toAlgebra
  have : IsScalarTower A EtaleSolution LieRepresentationData := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyUnramified A EtaleSolution := Algebra.FormallyUnramified.of_surjective (Algebra.ofId A EtaleSolution)
    (fun x => ⟨(Scheme.ΓSpecIso (.of A)).hom x, by
      change (Scheme.ΓSpecIso (.of A)).inv.hom ((Scheme.ΓSpecIso (.of A)).hom.hom x) = x
      simp⟩)
  have : IsLocalization.AtPrime LieRepresentationData ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal :=
    (isAffineOpen_top (Spec (.of A))).isLocalization_stalk ⟨f y, trivial⟩
  have : Algebra.FormallyEtale EtaleSolution LieRepresentationData := Algebra.FormallyEtale.of_isLocalization
    ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal.primeCompl
  have : Algebra.FormallyUnramified A LieRepresentationData := Algebra.FormallyUnramified.comp A EtaleSolution LieRepresentationData
  have : IsScalarTower A LieRepresentationData C.field := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [← he a]
    change e _ = e (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField ((f.stalkMap y).hom
      (((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a))))
    have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) (Scheme.Hom.germ_stalkMap f ⊤ y trivial)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    rw [h1]
    exact congrArg e (generic_germ_restriction (X := 𝒳) (f ⁻¹ᵁ ⊤) y trivial _).symm)
  have hE : Module.finrank C.field Ω[C.field⁄E] = 1 := by
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := exists_map_of_projective_relations.valuation_growth_of_transcendental E C.field (exists_map_of_projective_relations.dedekind_domain_data E C).1
    exact cyclic_galois_extension_criterion E C.field t (hbij t ht)
  have key := exists_quartic_duplication_matrix A R LieRepresentationData B S C.field E (hV.primeIdealOf h_loc_20914).asIdeal.primeCompl (hU.primeIdealOf self_adjoint_projection_unit).asIdeal hE
    exists_map_of_projective_relations.rank exists_map_of_projective_relations.witt_prime_ideal_condition d hd
  refine key.trans ?_
  simp only [← h_lt_315]
  exact exists_congr fun a => (mem_basic_open_iff_not_mem_prime_3 hU self_adjoint_projection_unit (d a)).symm

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1.integer_integral_estimate
