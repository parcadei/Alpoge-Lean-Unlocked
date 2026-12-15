import Mathlib
import R.FormallySmoothResidueFieldProperty_M48151
import R.IterateIdealSucc_M70167
import R.FormallyEtalePolynomialExtension_M74618
import R.OpenLePreimageTop_M26590
import R.LeIdealOrderIff_M13793
import R.MemOrderAtLeastLocus_M29553
import R.SumSmulDerivationApply_M01054

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

noncomputable def base_to_stalk (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x (Opens.mem_top x)).hom.comp (base_to_sections_map_1 k p ⊤)

@[reducible] noncomputable def stalk_algebra_of_spec_map (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : Algebra k (X.presheaf.stalk x) :=
  (base_to_stalk k p x).toAlgebra

theorem stalk_algebra_map_eq (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) :
    @algebraMap k (X.presheaf.stalk x) _ _ (stalk_algebra_of_spec_map k p x) = base_to_stalk k p x :=
  rfl

theorem germ_comp_base_to_sections (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) :
    (X.presheaf.germ U x hx).hom.comp (base_to_sections_map_1 k p U) = base_to_stalk k p x := by
  have hle : U ≤ (⊤ : X.Opens) := le_top
  have key : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ U x hx
      = X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x) := by
    simp
  have commutator_of_weight_vector : (X.presheaf.germ U x hx).hom.comp (X.presheaf.map (homOfLE hle).op).hom
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom := by
    rw [← CommRingCat.hom_comp, key]
  show (X.presheaf.germ U x hx).hom.comp (base_to_sections_map_1 k p U)
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom.comp (base_to_sections_map_1 k p ⊤)
  rw [← commutator_of_weight_vector, RingHom.comp_assoc, base_to_sections_restrict k p hle]

theorem germ_base_sections_map (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) (a : k) :
    (X.presheaf.germ U x hx).hom (base_to_sections_map_1 k p U a) = base_to_stalk k p x a :=
  DFunLike.congr_fun (germ_comp_base_to_sections k p U x hx) a

theorem stalk_algebra_compatibility (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U)
    [Algebra k Γ(X, U)] [Algebra k (X.presheaf.stalk x)] [Algebra Γ(X, U) (X.presheaf.stalk x)]
    (hU : algebraMap k Γ(X, U) = base_to_sections_map_1 k p U)
    (h_loc_4605 : algebraMap k (X.presheaf.stalk x) = base_to_stalk k p x)
    (h_loc_18476 : algebraMap Γ(X, U) (X.presheaf.stalk x) = (X.presheaf.germ U x hx).hom) :
    IsScalarTower k Γ(X, U) (X.presheaf.stalk x) := by
  refine IsScalarTower.of_algebraMap_eq' ?_
  rw [h_loc_4605, h_loc_18476, hU, germ_comp_base_to_sections]

theorem stalk_relative_ideal_transform (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) :
    ideal_sheaf_stalk (relative_differential_ideal k p I) x =
      @relative_ideal_transform_1 k _ _ _ (stalk_algebra_of_spec_map k p x) (ideal_sheaf_stalk I x) := by
  rcases isEmpty_or_nonempty {U : X.affineOpens // x ∈ U.1.1} with hE | ⟨⟨U, hx⟩⟩
  · have h1 : ∀ J : X.IdealSheafData, ideal_sheaf_stalk J x = ⊥ := fun J =>
      iSup_of_empty (fun U : {U : X.affineOpens // x ∈ U.1.1} =>
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (J.ideal U.1))
    rw [h1 (relative_differential_ideal k p I), h1 I]
    exact (@relative_transform_bot k _ _ _ (stalk_algebra_of_spec_map k p x)).symm
  · have hU : IsAffineOpen U.1 := U.2
    let weighted_bounds_of_iterated_estimate : Algebra k Γ(X, U.1) := sections_algebra k p U.1
    let h_loc_7271 : Algebra k (X.presheaf.stalk x) := stalk_algebra_of_spec_map k p x
    let directional_valuation_map : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
      (X.presheaf.germ U.1 x hx).hom.toAlgebra
    have : IsScalarTower k Γ(X, U.1) (X.presheaf.stalk x) :=
      stalk_algebra_compatibility k p U.1 x hx rfl rfl rfl
    have : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
      affine_sections_module_property k p U rfl
    have h_loc_170 : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    rw [stalk_ideal_eq_map_germ (relative_differential_ideal k p I) x U hx,
      stalk_ideal_eq_map_germ I x U hx, differential_ideal_sections]
    exact formally_etale_polynomial_extension (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (I.ideal U)

theorem stalk_iterated_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ)
    (I : X.IdealSheafData) (x : X) :
    ideal_sheaf_stalk (iterate_ideal_sheaf_1 k p r I) x =
      @iterate_ideal_operation k _ _ _ (stalk_algebra_of_spec_map k p x) r (ideal_sheaf_stalk I x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have h := stalk_relative_ideal_transform k p (iterate_ideal_sheaf_1 k p r I) x
      rw [iterate_differential_ideal_succ, h, ih, iterate_ideal_succ]

theorem order_le_of_succ_le (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n : ℕ) (h : ((n + 1 : ℕ) : ℕ∞) ≤ ideal_order_at I x) :
    (n : ℕ∞) ≤ ideal_order_at (relative_differential_ideal k p I) x := by
  rw [stalk_le_maximal_ideal_pow] at h ⊢
  rw [stalk_relative_ideal_transform k p I x]
  have key := @relative_transform_le_pow_pred k _ _ _ (stalk_algebra_of_spec_map k p x)
    (ideal_sheaf_stalk I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + 1) h
  rwa [Nat.add_sub_cancel] at key

theorem order_bound_after_differentiation (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n r : ℕ) (h : ((n + r : ℕ) : ℕ∞) ≤ ideal_order_at I x) :
    (n : ℕ∞) ≤ ideal_order_at (iterate_ideal_sheaf_1 k p r I) x := by
  rw [stalk_le_maximal_ideal_pow] at h ⊢
  rw [stalk_iterated_ideal_sheaf k p r I x]
  have key := @iterate_ideal_operation_le_pow k _ _ _ (stalk_algebra_of_spec_map k p x)
    (ideal_sheaf_stalk I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + r) r h
  rwa [Nat.add_sub_cancel] at key

theorem order_locus_subset_iterate (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (r m : ℕ) :
    order_at_least_locus I m ⊆ order_at_least_locus (iterate_ideal_sheaf_1 k p r I) (m - r) := by
  rcases Nat.lt_or_ge m r with h | h
  · rw [show m - r = 0 from Nat.sub_eq_zero_of_le (le_of_lt h), order_at_least_zero]
    exact Set.subset_univ _
  · intro x hx
    rw [mem_order_at_least_locus] at hx ⊢
    refine order_bound_after_differentiation k p I x (m - r) r ?_
    rw [Nat.sub_add_cancel h]
    exact hx

private theorem formally_smooth_of_ring_equiv (k : Type u) [CommRing k] (R : Type u)
    [CommRing R] [Algebra k R] (e : k ≃+* R) (he : ∀ x : k, e x = algebraMap k R x) :
    Algebra.FormallySmooth k R := by
  have : Algebra.FormallySmooth k k := inferInstance
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := e) (fun x => he x))

theorem formally_smooth_affine_sections (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) [Algebra k Γ(X, U)]
    (h : algebraMap k Γ(X, U) = base_to_sections_map_1 k p U) :
    Algebra.FormallySmooth k Γ(X, U) := by
  have hQ : RingHom.Smooth (p.appLE ⊤ U (open_le_preimage_top k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (open_le_preimage_top k p U)
  let h_loc_4225 : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (open_le_preimage_top k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have : Algebra.FormallySmooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hS.formallySmooth
  let h_loc_6 : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toAlgebra
  have : Algebra.FormallySmooth k Γ(Spec (CommRingCat.of k), ⊤) :=
    formally_smooth_of_ring_equiv k Γ(Spec (CommRingCat.of k), ⊤)
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv (fun _ => rfl)
  have : IsScalarTower k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    IsScalarTower.of_algebraMap_eq' (h.trans rfl)
  exact Algebra.FormallySmooth.comp k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U)

private theorem noetherian_sections_of_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) : IsNoetherianRing Γ(X, U) := by
  have : IsNoetherianRing k := inferInstance
  have hQ : RingHom.Smooth (p.appLE ⊤ U (open_le_preimage_top k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (open_le_preimage_top k p U)
  let h_loc_4225 : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (open_le_preimage_top k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have e : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have : IsNoetherianRing Γ(Spec (CommRingCat.of k), ⊤) :=
    isNoetherianRing_of_surjective k (↥Γ(Spec (CommRingCat.of k), ⊤)) e.toRingHom e.surjective
  obtain ⟨n, f, hf, -⟩ := hS.finitePresentation
  exact isNoetherianRing_of_surjective
    (MvPolynomial (Fin n) (↥Γ(Spec (CommRingCat.of k), ⊤))) (↥Γ(X, U)) f.toRingHom hf

theorem noetherian_stalk_of_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    IsNoetherianRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := ⟨fun U => noetherian_sections_of_smooth k p U.1 U.2⟩
  infer_instance

private theorem exists_affine_open_neighborhood_1 (X : Scheme.{u}) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U :=
  ⟨(X.affineCover.f (X.affineCover.idx x)).opensRange, X.affineCover.covers x,
    isAffineOpen_opensRange _⟩

theorem formally_smooth_stalk (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    @Algebra.FormallySmooth k _ _ _ (stalk_algebra_of_spec_map k p x) := by
  obtain ⟨U, hxU, hU⟩ := exists_affine_open_neighborhood_1 X x
  let derivation_relation_of_algebraicity : Algebra k Γ(X, U) := sections_algebra k p U
  let h_loc_19109 : Algebra k (X.presheaf.stalk x) := stalk_algebra_of_spec_map k p x
  let h_loc_12383 : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have h_loc_19149 : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    stalk_algebra_compatibility k p U x hxU rfl rfl rfl
  have h_loc_5441 : Algebra.FormallySmooth k Γ(X, U) := formally_smooth_affine_sections k p U hU rfl
  have h_loc_20341 : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have h_loc_9790 : Algebra.FormallySmooth Γ(X, U) (X.presheaf.stalk x) :=
    Algebra.FormallySmooth.of_isLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  exact Algebra.FormallySmooth.comp k Γ(X, U) (X.presheaf.stalk x)

private theorem finite_differentials_localization (k A B : Type u) [CommRing k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (M : Submonoid A) [IsLocalization M B]
    (hfin : Module.Finite A (KaehlerDifferential k A)) :
    Module.Finite B (KaehlerDifferential k B) := by
  have := hfin
  have : IsLocalizedModule M (KaehlerDifferential.map k k A B) := inferInstance
  have hbc : IsBaseChange B (KaehlerDifferential.map k k A B) :=
    IsLocalizedModule.isBaseChange M B (KaehlerDifferential.map k k A B)
  have : Module.Finite B (TensorProduct A B (KaehlerDifferential k A)) := inferInstance
  exact Module.Finite.equiv hbc.equiv

theorem smooth_stalk_algebra (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := stalk_algebra_of_spec_map k p x
    Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let h_loc_19109 : Algebra k (X.presheaf.stalk x) := stalk_algebra_of_spec_map k p x
  show Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x))
  obtain ⟨U, hxU, h_loc_14748⟩ := exists_affine_open_neighborhood_1 X x
  let h_loc_4225 : Algebra k Γ(X, U) := sections_algebra k p U
  let h_loc_12383 : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    stalk_algebra_compatibility k p U x hxU rfl rfl rfl
  have : IsLocalization (h_loc_14748.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := h_loc_14748.isLocalization_stalk ⟨x, hxU⟩
  have : Module.FinitePresentation Γ(X, U) (KaehlerDifferential k Γ(X, U)) :=
    affine_sections_module_property k p ⟨U, h_loc_14748⟩ rfl
  exact finite_differentials_localization k Γ(X, U) (X.presheaf.stalk x)
    (h_loc_14748.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl inferInstance

private theorem free_kaehler_differentials (k : Type u) [Field k] (A : Type u)
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    [Module.Finite A (KaehlerDifferential k A)] :
    Module.Free A (KaehlerDifferential k A) := by
  have _h1 : Module.FinitePresentation A (KaehlerDifferential k A) :=
    Module.finitePresentation_of_finite ..
  have _h2 : Module.Projective A (KaehlerDifferential k A) := inferInstance
  have h_loc_6392 : Module.Flat A (KaehlerDifferential k A) := inferInstance
  exact Module.free_of_flat_of_isLocalRing

theorem smooth_scheme_stalk (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := stalk_algebra_of_spec_map k p x
    Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let h_loc_7271 : Algebra k (X.presheaf.stalk x) := stalk_algebra_of_spec_map k p x
  have h_loc_21871 : IsNoetherianRing (X.presheaf.stalk x) := noetherian_stalk_of_smooth k p x
  have h_loc_1889 : Algebra.FormallySmooth k (X.presheaf.stalk x) := formally_smooth_stalk k p x
  have h_finite_76 : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    smooth_stalk_algebra k p x
  exact free_kaehler_differentials k (X.presheaf.stalk x)

theorem nat_cast_is_unit_in_stalk (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : X.presheaf.stalk x) := by
  have eva_108 : ((n : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk : IsUnit ((n : ℕ) : k) := IsUnit.mk0 _ eva_108
  have h := hk.map (base_to_stalk k p x)
  rwa [map_natCast] at h

private theorem formally_smooth_algebraic_extension (k : Type u) [Field k] [CharZero k] (L : Type u)
    [Field L] [Algebra k L] (A₀ : Type u) [CommRing A₀] [IsDomain A₀] [Algebra k A₀] [Algebra A₀ L]
    [IsScalarTower k A₀ L] [Algebra.FormallySmooth k A₀] [Algebra.IsAlgebraic A₀ L]
    (hinj : Function.Injective (algebraMap A₀ L)) :
    Algebra.FormallySmooth k L := by
  have hunit : ∀ y : nonZeroDivisors A₀, IsUnit (algebraMap A₀ L y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr (fun hy => ?_)
    have h0 : (y : A₀) = 0 := hinj (by rw [hy, map_zero])
    exact nonZeroDivisors.coe_ne_zero y h0
  let h_loc_3406 : Algebra (FractionRing A₀) L := (IsLocalization.lift hunit).toAlgebra
  have h_loc_10018 : IsScalarTower k A₀ (FractionRing A₀) := inferInstance
  have h_loc_21756 : IsScalarTower A₀ (FractionRing A₀) L :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq hunit a).symm)
  have h_loc_11763 : IsScalarTower k (FractionRing A₀) L := by
    refine IsScalarTower.of_algebraMap_eq (fun c => ?_)
    rw [IsScalarTower.algebraMap_apply k A₀ (FractionRing A₀) c,
      ← IsScalarTower.algebraMap_apply A₀ (FractionRing A₀) L,
      ← IsScalarTower.algebraMap_apply k A₀ L]
  have h_loc_4439 : Algebra.FormallySmooth A₀ (FractionRing A₀) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A₀)
  have h_loc_13683 : Algebra.FormallySmooth k (FractionRing A₀) :=
    Algebra.FormallySmooth.comp k A₀ (FractionRing A₀)
  have h_loc_6457 : CharZero (FractionRing A₀) :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap k (FractionRing A₀)))
  have h_loc_22776 : Algebra.IsAlgebraic (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    obtain ⟨q, tan_101, hqa⟩ := (Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic A₀ a)
    refine ⟨q.map (algebraMap A₀ (FractionRing A₀)), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff
        (IsFractionRing.injective A₀ (FractionRing A₀))).mpr tan_101
    · rw [Polynomial.aeval_map_algebraMap]
      exact hqa
  have h_loc_15776 : Algebra.IsSeparable (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    exact (minpoly.irreducible
      ((Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic (FractionRing A₀) a).isIntegral)).separable
  have h_loc_13588 : Algebra.FormallyEtale (FractionRing A₀) L :=
    Algebra.FormallyEtale.of_isSeparable ..
  have h_loc_5691 : Algebra.FormallySmooth (FractionRing A₀) L := inferInstance
  exact Algebra.FormallySmooth.comp k (FractionRing A₀) L

private theorem formally_smooth_of_transcendence_basis (k : Type u) [Field k] [CharZero k]
    (L : Type u) [Field L] [Algebra k L] {ι : Type u} {x : ι → L}
    (hx : IsTranscendenceBasis k x) : Algebra.FormallySmooth k L := by
  have hai : AlgebraicIndependent k x := hx.1
  have h_loc_10414 : Algebra.FormallySmooth k ↥(Algebra.adjoin k (Set.range x)) :=
    Algebra.FormallySmooth.of_equiv hai.aevalEquiv
  have h_loc_16336 : Algebra.IsAlgebraic ↥(Algebra.adjoin k (Set.range x)) L := hx.isAlgebraic
  have h_loc_9305 : IsDomain ↥(Algebra.adjoin k (Set.range x)) := inferInstance
  exact formally_smooth_algebraic_extension k L ↥(Algebra.adjoin k (Set.range x))
    (fun a b h => Subtype.ext h)

private theorem formally_smooth_field_char_zero (k : Type u) [Field k] [CharZero k] (L : Type u) [Field L]
    [Algebra k L] : Algebra.FormallySmooth k L := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis k L
  exact formally_smooth_of_transcendence_basis k L hB

theorem residue_field_map_at_point (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X)
    [Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x))]
    (_h : algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x)) =
      (IsLocalRing.residue (X.presheaf.stalk x)).comp (base_to_stalk k p x)) :
    Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
  formally_smooth_field_char_zero k (IsLocalRing.ResidueField (X.presheaf.stalk x))

theorem order_iterate_of_finite_order (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (x : X) {r : ℕ} (hr : ideal_order_at I x = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    ideal_order_at (iterate_ideal_sheaf_1 k p j I) x = ((r - j : ℕ) : ℕ∞) := by
  let h_loc_7271 : Algebra k (X.presheaf.stalk x) := stalk_algebra_of_spec_map k p x
  have h_loc_21871 : IsNoetherianRing (X.presheaf.stalk x) := noetherian_stalk_of_smooth k p x
  have h_loc_1889 : Algebra.FormallySmooth k (X.presheaf.stalk x) := formally_smooth_stalk k p x
  have h_finite_76 : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    smooth_stalk_algebra k p x
  have h_loc_11400 : Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    smooth_scheme_stalk k p x
  let h_loc_23035 : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    ((IsLocalRing.residue (X.presheaf.stalk x)).comp (base_to_stalk k p x)).toAlgebra
  have h_loc_19149 : IsScalarTower k (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have h_loc_7652 : Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    residue_field_map_at_point k p x rfl
  obtain ⟨h, y, δ, hlo_136, hδ⟩ := exists_dual_derivations_4 k (X.presheaf.stalk x)
  have hI' : ideal_order_1 (ideal_sheaf_stalk I x) = (r : ℕ∞) := by
    rw [← ideal_order_equals_stalk_order]; exact hr
  rw [ideal_order_equals_stalk_order, stalk_iterated_ideal_sheaf k p j I x]
  exact local_coordinate_transform_bound k y δ hδ hlo_136
    (fun n hn => nat_cast_is_unit_in_stalk k p x hn) hI' hj

private theorem enat_eq_top_or_nat (a : ℕ∞) : a = ⊤ ∨ ∃ n : ℕ, a = (n : ℕ∞) := by
  rcases eq_or_ne a ⊤ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨a.toNat, (ENat.natCast_toNat h).symm⟩

theorem order_locus_iterate (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    {r m : ℕ} (h : r < m) :
    order_at_least_locus (iterate_ideal_sheaf_1 k p r I) (m - r) = order_at_least_locus I m := by
  refine Set.Subset.antisymm ?_ (order_locus_subset_iterate k p I r m)
  intro x hx
  rw [mem_order_at_least_locus] at hx ⊢
  rcases enat_eq_top_or_nat (ideal_order_at I x) with htop | ⟨n, hn⟩
  · rw [htop]
    exact le_top
  · rcases Nat.lt_or_ge n r with hnr | hrn
    · exfalso
      have house_zero_2 : ideal_order_at (iterate_ideal_sheaf_1 k p n I) x = ((n - n : ℕ) : ℕ∞) :=
        order_iterate_of_finite_order k p I x hn le_rfl
      simp only [Nat.sub_self, Nat.cast_zero] at house_zero_2
      have hsplit : r - n + n = r := by omega
      have log_height_add_le_of_finrank_le : iterate_ideal_sheaf_1 k p (r - n + n) I =
          iterate_ideal_sheaf_1 k p (r - n) (iterate_ideal_sheaf_1 k p n I) :=
        iterate_ideal_sheaf_add k p (r - n) n I
      rw [hsplit] at log_height_add_le_of_finrank_le
      have hle : iterate_ideal_sheaf_1 k p n I ≤ iterate_ideal_sheaf_1 k p r I := by
        rw [log_height_add_le_of_finrank_le]
        exact le_iterated_differential_ideal k p (r - n) (iterate_ideal_sheaf_1 k p n I)
      have h1 : ideal_order_at (iterate_ideal_sheaf_1 k p r I) x ≤ 0 := by
        have h2 := ideal_order_antitone_2 hle x
        rwa [house_zero_2] at h2
      have h3 : ((m - r : ℕ) : ℕ∞) ≤ 0 := le_trans hx h1
      have h4 : m - r ≤ 0 := by exact_mod_cast h3
      omega
    · have key : ideal_order_at (iterate_ideal_sheaf_1 k p r I) x = ((n - r : ℕ) : ℕ∞) :=
        order_iterate_of_finite_order k p I x hn hrn
      rw [key] at hx
      have hmn : m - r ≤ n - r := by exact_mod_cast hx
      have hmn' : m ≤ n := by omega
      rw [hn]
      exact_mod_cast hmn'

theorem support_iterate_eq_order_locus (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) :
    ((iterate_ideal_sheaf_1 k p (m - 1) I).support : Set X) = order_at_least_locus I m := by
  have h1 : m - 1 < m := by omega
  have h2 : m - (m - 1) = 1 := by omega
  have h3 := order_locus_iterate k p I (r := m - 1) (m := m) h1
  rw [h2] at h3
  rw [← h3]
  ext x
  exact (order_one_locus_iff_support (iterate_ideal_sheaf_1 k p (m - 1) I) x).symm

theorem is_closed_order_at_least_locus (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) : IsClosed (order_at_least_locus I m) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [order_at_least_zero]
    exact isClosed_univ
  · have hm1 : 1 ≤ m := by omega
    rw [← support_iterate_eq_order_locus           k p I hm1]
    exact (iterate_ideal_sheaf_1          k p (m - 1) I).support.2

private theorem ideal_eq_top_of_empty_support {X : Scheme.{u}} (J : X.IdealSheafData)
    (blo_104 : (J.support : Set X) = (∅ : Set X)) (U : X.affineOpens) :
    J.ideal U = ⊤ := by
  have hcover : (⨆ f : (J.ideal U : Set Γ(X, U.1)), X.basicOpen (f : Γ(X, U.1))) = U.1 := by
    refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, U.1))) ?_
    rw [SetLike.le_def]
    intro x hxU
    have hxs : x ∉ J.support := by
      intro hc
      have hmem : x ∈ (J.support : Set X) := hc
      rw [blo_104] at hmem
      simp at hmem
    have hnle : ¬ ideal_sheaf_stalk J x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := fun hc =>
      hxs ((mem_support_iff_stalk_le_maximal_ideal J x).mpr hc)
    rw [stalk_ideal_eq_map_germ J x U hxU, Ideal.map_le_iff_le_comap,
      SetLike.not_le_iff_exists] at hnle
    obtain ⟨a, ha, polynomial_differentiation⟩ := hnle
    have hbo : x ∈ X.basicOpen a := by
      refine (X.mem_basicOpen a x hxU).mpr ?_
      by_contra hc
      exact polynomial_differentiation (Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr
        (mem_nonunits_iff.mpr hc)))
    exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hbo⟩
  have hlo_136 := (IsAffineOpen.iSup_basicOpen_eq_self_iff U.2).mp hcover
  rwa [Ideal.span_eq] at hlo_136

theorem iterate_ideal_eq_top_of_empty_locus (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) (h : order_at_least_locus I (m + 1) = (∅ : Set X)) :
    iterate_ideal_sheaf_1 k p m I = ⊤ := by
  have hsupp : ((iterate_ideal_sheaf_1 k p m I).support : Set X) = (∅ : Set X) := by
    have h2 := support_iterate_eq_order_locus k p I (m := m + 1) (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at h2
    exact h2.trans h
  refine le_antisymm le_top ?_
  intro U
  rw [ideal_eq_top_of_empty_support (iterate_ideal_sheaf_1 k p m I) hsupp U]
  exact le_top

end SchemeGeometry_7
