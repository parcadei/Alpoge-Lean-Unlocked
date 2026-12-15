import Mathlib
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.DifferentialBasisOfUnitDet_M51147
import R.ExistsGeometricBoundOfGenerators_M03951
import R.FormallySmoothResidueFieldProperty_M48151
import R.EtaleCoordinateChart_M97060
import R.CoordinateIdealSpanRestriction_M33473
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M95754
import R.MemSupportComapOfMemSupport_M17658
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

open scoped TensorProduct

namespace SchemeGeometry_7

private theorem presheaf_map_eq_of_parallel {X : Scheme.{u}} {A B : X.Opens} (f g : B ⟶ A) :
    X.presheaf.map f.op = X.presheaf.map g.op := by
  rw [Subsingleton.elim f g]

private theorem top_iso_hom_comp_inv {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.hom.hom).comp (U.topIso.inv.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]

private theorem top_iso_inv_comp_hom {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.inv.hom).comp (U.topIso.hom.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]

private theorem open_inclusion_app_eq_top_iso_inv {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    Scheme.Hom.appLE U.ι U ⊤ h = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  exact presheaf_map_eq_of_parallel _ _

private theorem top_iso_hom_comp_restriction {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    (U.topIso.hom.hom).comp ((Scheme.Hom.appLE U.ι U ⊤ h).hom) = RingHom.id _ := by
  rw [open_inclusion_app_eq_top_iso_inv]
  exact top_iso_hom_comp_inv U

private theorem partial_deriv_of_differential_basis {k : Type*} {S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι S (KaehlerDifferential k S))
    (y : ι → S) (hb : ∀ i, b i = KaehlerDifferential.D k S (y i))
    (i0 : ι) (z : S) (a : ι → S)
    (hz : KaehlerDifferential.D k S z = ∑ i, a i • b i) :
    b.det (fun i => KaehlerDifferential.D k S (Function.update y i0 z i)) = a i0 := by
  have h_loc_21243 : b.toMatrix (fun i => KaehlerDifferential.D k S (Function.update y i0 z i))
      = Matrix.updateCol (1 : Matrix ι ι S) i0 a := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Matrix.updateCol_apply]
    by_cases hj : j = i0
    · subst hj
      rw [if_pos rfl, Function.update_self, hz]
      simp [Finsupp.single_apply]
    · rw [if_neg hj, Function.update_of_ne hj, ← hb, Matrix.one_apply]
      simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  rw [Module.Basis.det_apply, h_loc_21243, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

section h_arg_7237

private theorem one_tensor_maximal_ideal_ne_zero {A : Type*} [CommRing A] [IsLocalRing A]
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (polynomial_differentiation : a ∉ IsLocalRing.maximalIdeal A ^ 2) :
    (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A)) ≠ 0 := by
  intro h
  apply polynomial_differentiation
  have exists_det_difference_representation : IsLocalRing.maximalIdeal A ≤ LinearMap.ker
      (LinearMap.toSpanSingleton A
        (↥(IsLocalRing.maximalIdeal A) →ₗ[A] (IsLocalRing.maximalIdeal A).Cotangent)
        (Ideal.toCotangent (IsLocalRing.maximalIdeal A))) := by
    intro b hb
    rw [LinearMap.mem_ker]
    ext y
    have hy : ((b • y : ↥(IsLocalRing.maximalIdeal A)) : A) ∈
        IsLocalRing.maximalIdeal A ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul hb y.2
    have h0 : (Ideal.toCotangent (IsLocalRing.maximalIdeal A)) (b • y) = 0 :=
      (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal A) (b • y)).mpr hy
    rw [map_smul] at h0
    show b • (Ideal.toCotangent (IsLocalRing.maximalIdeal A)) y = 0
    exact h0
  have h' : (1 : A ⧸ IsLocalRing.maximalIdeal A) ⊗ₜ[A]
      (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A)) = 0 := h
  have key := congrArg (TensorProduct.lift
      (Submodule.liftQ (IsLocalRing.maximalIdeal A) _ exists_det_difference_representation)) h'
  rw [TensorProduct.lift.tmul, map_zero] at key
  have h1 : (Submodule.liftQ (IsLocalRing.maximalIdeal A)
      (LinearMap.toSpanSingleton A
        (↥(IsLocalRing.maximalIdeal A) →ₗ[A] (IsLocalRing.maximalIdeal A).Cotangent)
        (Ideal.toCotangent (IsLocalRing.maximalIdeal A))) exists_det_difference_representation)
      (1 : A ⧸ IsLocalRing.maximalIdeal A)
      = Ideal.toCotangent (IsLocalRing.maximalIdeal A) := by
    have e1 : (1 : A ⧸ IsLocalRing.maximalIdeal A) = Submodule.Quotient.mk (1 : A) := rfl
    rw [e1, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
  rw [h1] at key
  exact (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal A) ⟨a, ha⟩).mp key

theorem cotangent_space_of_formally_smooth
    (k : Type*) (A : Type*) [CommRing k] [CommRing A] [Algebra k A] [IsLocalRing A]
    [IsNoetherianRing A] [Algebra.FormallySmooth k A]
    [Module.Free A (KaehlerDifferential k A)] [Module.Finite A (KaehlerDifferential k A)]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (polynomial_differentiation : a ∉ IsLocalRing.maximalIdeal A ^ 2) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun _ : Fin 1 =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
  have key : LinearIndependent (IsLocalRing.ResidueField A)
      (fun _ : Fin 1 => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    rcases smul_eq_zero.mp hg with house_zero_2 | house_zero_2
    · rw [Subsingleton.elim i 0]
      exact house_zero_2
    · exact absurd house_zero_2 (one_tensor_maximal_ideal_ne_zero a ha polynomial_differentiation)
  exact linear_independent_residue_tensor k A
    (fun _ : Fin 1 => (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A))) key

end h_arg_7237

section Geometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))

theorem coordinate_ideal_le_iff_mem {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j : Fin n) (J : X.IdealSheafData) :
    c.coordinate_stratum_ideal_1 {j} ≤ restrict_ideal_sheaf J U ↔ c.exists_geometric_bound_of_generators j ∈ J.ideal ⟨U, hU⟩ := by
  have : IsAffine (↑U : Scheme.{u}) := hU
  have htop : IsAffineOpen (⊤ : (↑U : Scheme.{u}).Opens) := isAffineOpen_top _
  obtain ⟨t, h_arg_10601⟩ : ∃ t : Γ((↑U : Scheme.{u}), ⊤), t = (c.map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := ⟨_, rfl⟩
  have h_loc_18213 : c.exists_geometric_bound_of_generators j = U.topIso.hom.hom t := by rw [h_arg_10601]; rfl
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, affine_coordinate_span, restrict_ideal_sheaf_eq_comap_1,
    Scheme.IdealSheafData.comap_of_ideal_top]
  simp only [Ideal.map_span, Set.image_singleton, Finset.coe_singleton]
  rw [← h_arg_10601]
  constructor
  · intro h
    have h2 := h ⟨⊤, htop⟩
    rw [Scheme.IdealSheafData.comap_ideal_affine J U.ι ⟨U, hU⟩ ⟨⊤, htop⟩ (by simp),
      Scheme.IdealSheafData.ideal_of_top_sections] at h2
    have ht := h2 (Ideal.mem_span_singleton_self t)
    have h_mem_378 := Ideal.mem_map_of_mem (U.topIso.hom.hom) ht
    rw [Ideal.map_map, top_iso_hom_comp_restriction U (by simp), Ideal.map_id] at h_mem_378
    rw [h_loc_18213]
    exact h_mem_378
  · intro h V
    rw [Scheme.IdealSheafData.comap_ideal_affine J U.ι ⟨U, hU⟩ V (by simp),
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.span_le, Set.singleton_subset_iff]
    have h_loc_22015 : Scheme.Hom.appLE U.ι U (V : (↑U : Scheme.{u}).Opens) (by simp)
        = U.topIso.inv ≫ (↑U : Scheme.{u}).presheaf.map
          (homOfLE (le_top : (V : (↑U : Scheme.{u}).Opens) ≤ ⊤)).op := by
      rw [← open_inclusion_app_eq_top_iso_inv U (by simp), Scheme.Hom.appLE_map]
    rw [h_loc_22015, CommRingCat.hom_comp, ← Ideal.map_map]
    refine Ideal.mem_map_of_mem _ ?_
    have e2 : U.topIso.inv.hom (c.exists_geometric_bound_of_generators j) = t := by
      rw [h_loc_18213]
      exact DFunLike.congr_fun (top_iso_inv_comp_hom U) t
    rw [← e2]
    exact Ideal.mem_map_of_mem _ h

variable [LocallyOfFiniteType p]

def etale_coordinate_condition (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j : Fin n) : Prop :=
  c.coordinate_stratum_ideal_1 {j} ≤ restrict_ideal_sheaf (ideal_sheaf_transform k p I m) U

theorem coordinate_condition_iff_le (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j : Fin n) :
    etale_coordinate_condition k p I m c j ↔
      c.coordinate_stratum_ideal_1 {j} ≤ restrict_ideal_sheaf (ideal_sheaf_transform k p I m) U :=
  Iff.rfl

theorem coordinate_mem_iff_stratum_le (I : X.IdealSheafData) {U : X.Opens} {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j : Fin n) :
    etale_coordinate_condition k p I 1 c j ↔ c.coordinate_stratum_ideal_1 {j} ≤ restrict_ideal_sheaf I U := by
  rw [coordinate_condition_iff_le, ideal_sheaf_transform_one k p I]

theorem chart_coordinate_condition_iff (I : X.IdealSheafData) (m : ℕ) {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n) (j : Fin n) :
    etale_coordinate_condition k p I m c j ↔ c.exists_geometric_bound_of_generators j ∈ (ideal_sheaf_transform k p I m).ideal ⟨U, hU⟩ :=
  coordinate_ideal_le_iff_mem k p hU c j (ideal_sheaf_transform k p I m)

variable [CharZero k] [AlgebraicGeometry.Smooth p]

theorem order_locus_subset_transform_support (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : x ∈ order_at_least_locus I m) :
    x ∈ (ideal_sheaf_transform k p I m).support := by
  have h := support_iterate_eq_order_locus k p I hm
  have hx' : x ∈ ((iterate_ideal_sheaf_1 k p (m - 1) I).support : Set X) := by
    rw [h]; exact hx
  exact hx'

theorem transform_order_one_of_exact_order (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) {x : X}
    (hx : ideal_order_at I x = (m : ℕ∞)) :
    ideal_order_at (ideal_sheaf_transform k p I m) x = (1 : ℕ∞) := by
  have h := order_iterate_of_finite_order k p I x hx (Nat.sub_le m 1)
  rw [ideal_transform_eq_iterate, h, show m - (m - 1) = 1 from by omega, Nat.cast_one]

theorem transform_stalk_le_maximal_ideal (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : ideal_order_at I x = (m : ℕ∞)) :
    ideal_sheaf_stalk (ideal_sheaf_transform k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  have h1 : ideal_order_at (ideal_sheaf_transform k p I m) x = (1 : ℕ∞) :=
    transform_order_one_of_exact_order k p I hm hx
  have h2 := (stalk_le_maximal_ideal_pow (ideal_sheaf_transform k p I m) x 1).mp (by rw [Nat.cast_one, h1])
  rw [pow_one] at h2
  exact h2

theorem transform_germ_mem_maximal_ideal (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : ideal_order_at I x = (m : ℕ∞)) {U : X.Opens} (hU : IsAffineOpen U)
    (hxU : x ∈ U) :
    ∃ s ∈ (ideal_sheaf_transform k p I m).ideal ⟨U, hU⟩,
      (X.presheaf.germ U x hxU).hom s ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
        (X.presheaf.germ U x hxU).hom s ∉
          IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ^ 2 := by
  have h1 : ideal_order_at (ideal_sheaf_transform k p I m) x = (1 : ℕ∞) :=
    transform_order_one_of_exact_order k p I hm hx
  have hle : ideal_sheaf_stalk (ideal_sheaf_transform k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) :=
    transform_stalk_le_maximal_ideal k p I hm hx
  have is_unit_of_matrix_base_change : ideal_sheaf_stalk (ideal_sheaf_transform k p I m) x =
      Ideal.map (X.presheaf.germ U x hxU).hom ((ideal_sheaf_transform k p I m).ideal ⟨U, hU⟩) :=
    stalk_ideal_eq_map_germ _ x ⟨U, hU⟩ hxU
  by_contra hno
  push Not at hno
  have h2 : ideal_sheaf_stalk (ideal_sheaf_transform k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ^ 2 := by
    rw [is_unit_of_matrix_base_change, Ideal.map_le_iff_le_comap]
    intro s hs
    simp only [Ideal.mem_comap]
    exact hno s hs (hle (germ_mem_ideal_stalk _ x ⟨U, hU⟩ hxU hs))
  have h3 := (stalk_le_maximal_ideal_pow (ideal_sheaf_transform k p I m) x 2).mpr h2
  rw [h1] at h3
  simp at h3

theorem exists_coefficient_chart (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) (x : X)
    (hx : ideal_order_at I x = (m : ℕ∞)) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hxU : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n)
      (j : Fin n),
      etale_coordinate_condition k p I m c j ∧
        (X.presheaf.germ U x hxU).hom (c.exists_geometric_bound_of_generators j) ∈
          IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  classical
  obtain ⟨U, n, hxU, hU, ⟨c⟩⟩ := exists_affine_etale_chart p x
  obtain ⟨s, hs, hs1, det_eq_weight_two_minor⟩ :=
    transform_germ_mem_maximal_ideal k p I hm hx hU hxU
  let h_loc_2091 : Algebra k Γ(X, U) := sections_algebra k p U
  let h_loc_10592 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.etale_chart_is_scalar_tower
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.formally_etale_of_affine_chart hU
  let h_loc_25037 : Algebra k ↑(X.presheaf.stalk x) := stalk_algebra_of_spec_map k p x
  let h_loc_11099 : Algebra Γ(X, U) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) ↑(X.presheaf.stalk x) :=
    stalk_algebra_compatibility k p U x hxU (algebra_map_sections_eq k p U)
      (stalk_algebra_map_eq k p x) rfl
  have : IsNoetherianRing ↑(X.presheaf.stalk x) := noetherian_stalk_of_smooth k p x
  have : Algebra.FormallySmooth k ↑(X.presheaf.stalk x) := formally_smooth_stalk k p x
  have : Module.Finite ↑(X.presheaf.stalk x) (KaehlerDifferential k ↑(X.presheaf.stalk x)) :=
    smooth_stalk_algebra k p x
  have : Module.Free ↑(X.presheaf.stalk x) (KaehlerDifferential k ↑(X.presheaf.stalk x)) :=
    smooth_scheme_stalk k p x
  let h_loc_23931 : Algebra k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    ((IsLocalRing.residue ↑(X.presheaf.stalk x)).comp (base_to_stalk k p x)).toAlgebra
  have : IsScalarTower k ↑(X.presheaf.stalk x)
      (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    residue_field_map_at_point k p x rfl
  have hli := cotangent_space_of_formally_smooth k ↑(X.presheaf.stalk x)
    ((X.presheaf.germ U x hxU).hom s) hs1 det_eq_weight_two_minor
  have eva_108 : (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) ⊗ₜ[↑(X.presheaf.stalk x)]
      KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        ((X.presheaf.germ U x hxU).hom s) ≠ 0 := hli.ne_zero 0
  obtain ⟨a, ha⟩ : ∃ a : ULift.{u} (Fin n) → Γ(X, U), ∀ i,
      a i = (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, U)).repr
        (KaehlerDifferential.D k Γ(X, U) s) i := ⟨_, fun i => rfl⟩
  have h_loc_10914 : KaehlerDifferential.D k Γ(X, U) s
      = ∑ i, a i • (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, U) i) := by
    have h := (Module.Basis.sum_repr
      (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, U))
      (KaehlerDifferential.D k Γ(X, U) s)).symm
    simpa only [← ha] using h
  have hex : ∃ i : ULift.{u} (Fin n), IsUnit ((X.presheaf.germ U x hxU).hom (a i)) := by
    by_contra hcon
    push Not at hcon
    apply eva_108
    show (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) ⊗ₜ[↑(X.presheaf.stalk x)]
      KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        (algebraMap Γ(X, U) ↑(X.presheaf.stalk x) s) = 0
    have h0 : KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        (algebraMap Γ(X, U) ↑(X.presheaf.stalk x) s)
        = ∑ i, (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
            (a i • (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, U) i)) := by
      rw [← KaehlerDifferential.map_D k k Γ(X, U) ↑(X.presheaf.stalk x) s, h_loc_10914, map_sum]
    rw [h0, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
        (a i • (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, U) i))
        = ((X.presheaf.germ U x hxU).hom (a i)) •
          (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
            (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, U) i) := by
      rw [map_smul]
      exact (algebraMap_smul (↑(X.presheaf.stalk x)) (a i) _).symm
    rw [h1, ← TensorProduct.smul_tmul]
    have h2 : ((X.presheaf.germ U x hxU).hom (a i)) •
        (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) = 0 := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (hcon i))
    rw [h2, TensorProduct.zero_tmul]
  obtain ⟨i0, hunit⟩ := hex
  have hV : IsAffineOpen (X.basicOpen (a i0)) := hU.basicOpen (a i0)
  have hxV : x ∈ X.basicOpen (a i0) :=
    (X.toLocallyRingedSpace.toRingedSpace.mem_basicOpen (a i0) x hxU).mpr hunit
  let h_loc_22938 : Algebra k Γ(X, X.basicOpen (a i0)) :=
    sections_algebra k p (X.basicOpen (a i0))
  let h_loc_1922 : Algebra Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le (a i0))).op).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    basic_open_algebra_map_compatible k p U (a i0) (algebra_map_sections_eq k p U)
      (algebra_map_sections_eq k p (X.basicOpen (a i0))) rfl
  have : IsLocalization.Away (a i0) Γ(X, X.basicOpen (a i0)) :=
    hU.isLocalization_basicOpen (a i0)
  have : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (a i0))
  have : Algebra.FormallySmooth k Γ(X, X.basicOpen (a i0)) :=
    formally_smooth_affine_sections k p (X.basicOpen (a i0)) hV
      (algebra_map_sections_eq k p (X.basicOpen (a i0)))
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (ULift.{u} (Fin n)) Γ(X, X.basicOpen (a i0))
      (KaehlerDifferential k Γ(X, X.basicOpen (a i0))),
      e = PolynomialIdentities.base_change_differential_basis k (ULift.{u} (Fin n)) Γ(X, U)
        Γ(X, X.basicOpen (a i0))
        (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, U)) := ⟨_, rfl⟩
  have h_loc_4156 : ∀ i, e i = (KaehlerDifferential.map k k Γ(X, U) Γ(X, X.basicOpen (a i0)))
      (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, U) i) := by
    intro i
    rw [he]
    exact PolynomialIdentities.mapped_differential_basis_apply k (ULift.{u} (Fin n)) Γ(X, U)
      Γ(X, X.basicOpen (a i0))
      (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, U)) i
  have h_loc_2699 : ∀ i, e i = KaehlerDifferential.D k Γ(X, X.basicOpen (a i0))
      (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0))
        (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n)) Γ(X, U) i)) := by
    intro i
    rw [he]
    exact PolynomialIdentities.base_change_basis_apply k (ULift.{u} (Fin n)) Γ(X, U)
      Γ(X, X.basicOpen (a i0))
      (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, U))
      (fun i => PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n)) Γ(X, U) i)
      (fun i => PolynomialGeometry.kaehler_basis_eq_differential k (ULift.{u} (Fin n)) Γ(X, U) i) i
  have hz : KaehlerDifferential.D k Γ(X, X.basicOpen (a i0))
      (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s)
      = ∑ i, (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i)) • e i := by
    rw [← KaehlerDifferential.map_D k k Γ(X, U) Γ(X, X.basicOpen (a i0)) s, h_loc_10914, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h_loc_4156 i, algebraMap_smul]
  obtain ⟨w, hw⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, X.basicOpen (a i0)),
      w = Function.update (fun i => algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0))
        (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n)) Γ(X, U) i)) i0
        (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s) := ⟨_, rfl⟩
  have h_loc_2247 : (e.det fun i => KaehlerDifferential.D k Γ(X, X.basicOpen (a i0)) (w i))
      = algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i0) := by
    rw [hw]
    exact partial_deriv_of_differential_basis e _ h_loc_2699 i0 _
      (fun i => algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i)) hz
  have dif_105 : IsUnit (e.det fun i => KaehlerDifferential.D k Γ(X, X.basicOpen (a i0)) (w i)) := by
    rw [h_loc_2247]
    exact IsLocalization.map_units Γ(X, X.basicOpen (a i0))
      (⟨a i0, Submonoid.mem_powers _⟩ : Submonoid.powers (a i0))
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, X.basicOpen (a i0)),
      f = (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(X, X.basicOpen (a i0))).toRingHom := ⟨_, rfl⟩
  have hC : ∀ b : k, f (MvPolynomial.C b) = base_to_sections_map_1 k p (X.basicOpen (a i0)) b := by
    intro b
    rw [hf]
    show MvPolynomial.aeval w (MvPolynomial.C b) = _
    rw [MvPolynomial.aeval_C, algebra_map_sections_eq]
  have h_loc_8274 : ∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) = w i := by
    intro i
    rw [hf]
    show MvPolynomial.aeval w (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X]
  have h_loc_10003 : f.Etale := by
    subst hf
    let inst : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0)) :=
      (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(X, X.basicOpen (a i0))).toRingHom.toAlgebra
    have : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) _ _ inst :=
      PolynomialGeometry.differential_basis_of_unit_det_1 e w dif_105
    have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) :=
      IsScalarTower.of_algebraMap_eq fun r => (hC r).symm
    have : Algebra.FiniteType k Γ(X, X.basicOpen (a i0)) :=
      finite_type_affine_sections k p ⟨X.basicOpen (a i0), hV⟩
        (algebra_map_sections_eq k p (X.basicOpen (a i0)))
    have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) :=
      Algebra.FiniteType.of_restrictScalars_finiteType k
        (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0))
    have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact (⟨inferInstance, inferInstance⟩ :
      Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0)))
  obtain ⟨c', hc'⟩ := polynomial_section_map_ext p hV w f hC h_loc_8274 h_loc_10003
  have hwi : w (ULift.up i0.down) = algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s := by
    rw [ULift.up_down, hw, Function.update_self]
  refine ⟨X.basicOpen (a i0), hV, hxV, n, c', i0.down, ?_, ?_⟩
  · rw [chart_coordinate_condition_iff k p I m hV c' i0.down, hc' i0.down, hwi]
    have h2 : Ideal.map ((X.presheaf.map (homOfLE (X.basicOpen_le (a i0))).op).hom)
        ((ideal_sheaf_transform k p I m).ideal ⟨U, hU⟩)
        = (ideal_sheaf_transform k p I m).ideal ⟨X.basicOpen (a i0), hV⟩ :=
      Scheme.IdealSheafData.map_ideal_basicOpen _ ⟨U, hU⟩ (a i0)
    rw [← h2]
    exact Ideal.mem_map_of_mem _ hs
  · rw [hc' i0.down, hwi]
    have h3 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (X.presheaf.germ_res (homOfLE (X.basicOpen_le (a i0))) x hxV)) s
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3
    have h4 : (X.presheaf.germ (X.basicOpen (a i0)) x hxV).hom
        (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s)
        = (X.presheaf.germ U x hxU).hom s := h3
    rw [h4]
    exact hs1

end Geometry

end SchemeGeometry_7
