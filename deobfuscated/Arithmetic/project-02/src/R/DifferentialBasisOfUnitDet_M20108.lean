import Mathlib
import R.FormallySmoothResidueFieldProperty_M03138
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.DifferentialBasisOfUnitDet_M51147
import R.OpenLePreimageTop_M26590
import R.FormallyEtaleModuleProperty_M17731
import R.MemOrderAtLeastLocus_M29553
import R.MemMultiIndicesIffSumEq_M15166
import R.ExistsAffineOpenNeighborhood_M95754
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

namespace PolynomialGeometry

theorem formally_etale_coordinate_derivations (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (T : Type*) [CommRing T] [Algebra k T] [Algebra (MvPolynomial ι k) T]
    [IsScalarTower k (MvPolynomial ι k) T] [Algebra.FormallyEtale (MvPolynomial ι k) T]
    (i j : ι) (a : T) :
    coordinate_derivation_2 k ι T i (coordinate_derivation_2 k ι T j a)
      = coordinate_derivation_2 k ι T j (coordinate_derivation_2 k ι T i a) := by
  have house_zero_2 : ⁅coordinate_derivation_2 k ι T i, coordinate_derivation_2 k ι T j⁆ = (0 : Derivation k T T) := by
    refine formally_etale_module_property k ι T T _ _ ?_
    intro l
    rw [Derivation.commutator_apply]
    simp only [coordinate_derivation_generator]
    split_ifs <;> simp
  have h2 : ⁅coordinate_derivation_2 k ι T i, coordinate_derivation_2 k ι T j⁆ a = 0 := by
    rw [house_zero_2]; simp
  rw [Derivation.commutator_apply] at h2
  linear_combination h2

end PolynomialGeometry

private theorem differential_basis_of_unit_det (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (A : Type*) [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    (e : Module.Basis ι A (KaehlerDifferential k A)) (w : ι → A)
    (dif_105 : IsUnit (e.det fun i : ι => KaehlerDifferential.D k A (w i))) :
    ∃ D : ι → Derivation k A A,
      (∀ i j : ι, D i (w j) = if i = j then 1 else 0) ∧
      (∀ i j : ι, ∀ a : A, D i (D j a) = D j (D i a)) := by
  let _ : Algebra (MvPolynomial ι k) A :=
    (MvPolynomial.aeval w : MvPolynomial ι k →ₐ[k] A).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [RingHom.algebraMap_toAlgebra]
      simp [MvPolynomial.algebraMap_eq]
  have : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    PolynomialGeometry.differential_basis_of_unit_det_1 e w dif_105
  have h_loc_18213 : ∀ i : ι, PolynomialGeometry.exists_geometric_bound_of_generators k ι A i = w i := by
    intro i
    rw [PolynomialGeometry.chart_coordinate_eq_pullback, RingHom.algebraMap_toAlgebra]
    simp
  refine ⟨fun i => PolynomialGeometry.coordinate_derivation_2 k ι A i, ?_, ?_⟩
  · intro i j
    rw [← h_loc_18213 j]
    exact PolynomialGeometry.coordinate_derivation_generator k ι A i j
  · intro i j a
    exact PolynomialGeometry.formally_etale_coordinate_derivations k ι A i j a

theorem formally_etale_coordinates (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (q : Ideal S) [q.IsPrime] (A : Type*) [CommRing A] [Algebra S A] [Algebra k A]
    [IsScalarTower k S A] [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)] :
    ∃ (h : ℕ) (x : Fin h → A) (D : Fin h → Derivation k A A),
      Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A ∧
      (∀ i j : Fin h, D i (x j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin h, ∀ a : A, D i (D j a) = D j (D i a)) := by
  obtain ⟨g, w, J, hgq, -, hlo_136, -, h_lt_1143, -⟩ :=
    PolynomialGeometry.formally_etale_coordinate_basis k ι S q A
  let _ : Algebra (MvPolynomial ι k) A :=
    ((algebraMap S A).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have halg : (algebraMap (MvPolynomial ι k) A)
      = (algebraMap S A).comp (algebraMap (MvPolynomial ι k) S) := rfl
  have : IsScalarTower (MvPolynomial ι k) S A :=
    IsScalarTower.of_algebraMap_eq fun z => by rw [halg]; rfl
  have : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S,
        ← IsScalarTower.algebraMap_apply k S A]
  have : Algebra.FormallyEtale S A := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S A
  have : Algebra.FormallySmooth k A := Algebra.FormallySmooth.comp k (MvPolynomial ι k) A
  obtain ⟨e, he⟩ : ∃ e : Module.Basis ι A (KaehlerDifferential k A),
      IsUnit (e.det fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) := by
    refine ⟨PolynomialGeometry.kaehler_differential_basis k ι A, ?_⟩
    rw [← PolynomialGeometry.differential_det_base_change k ι S A w, ← h_lt_1143]
    exact IsLocalization.map_units (M := q.primeCompl) A ⟨g, hgq⟩
  obtain ⟨D, hD, h_loc_1639⟩ :=
    differential_basis_of_unit_det k ι A e (fun i => algebraMap S A (w i)) he
  obtain ⟨h, reindex_sigma_of_admissible, hix, hrange⟩ :
      ∃ (h : ℕ) (reindex_sigma_of_admissible : Fin h → ι), Function.Injective reindex_sigma_of_admissible ∧ Set.range reindex_sigma_of_admissible = (↑J : Set ι) := by
    refine ⟨J.card, fun i => ((J.equivFin.symm i : {a : ι // a ∈ J}) : ι), ?_, ?_⟩
    · intro a b hab
      exact J.equivFin.symm.injective (Subtype.ext hab)
    · ext l
      simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        exact (J.equivFin.symm i).2
      · intro hl
        exact ⟨J.equivFin ⟨l, hl⟩, by simp⟩
  have h_loc_4613 : (algebraMap S A) '' (w '' (↑J : Set ι))
      = Set.range fun i => algebraMap S A (w (reindex_sigma_of_admissible i)) := by
    rw [← hrange]
    ext a
    constructor
    · rintro ⟨b, ⟨l, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨w (reindex_sigma_of_admissible i), ⟨reindex_sigma_of_admissible i, ⟨i, rfl⟩, rfl⟩, rfl⟩
  refine ⟨h, fun i => algebraMap S A (w (reindex_sigma_of_admissible i)), fun i => D (reindex_sigma_of_admissible i), ?_, ?_, ?_⟩
  · rw [← hlo_136, Ideal.map_span, h_loc_4613]
  · intro i j
    rw [hD]
    simp only [show (reindex_sigma_of_admissible i = reindex_sigma_of_admissible j) ↔ (i = j) from ⟨fun hc => hix hc, fun hc => by rw [hc]⟩]
  · intro i j a
    exact h_loc_1639 (reindex_sigma_of_admissible i) (reindex_sigma_of_admissible j) a

theorem smooth_stalk_local_algebra (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := stalk_algebra_of_spec_map k p x
    ∃ (h : ℕ) (y : Fin h → X.presheaf.stalk x)
      (D : Fin h → Derivation k (X.presheaf.stalk x) (X.presheaf.stalk x)),
      Ideal.span (Set.range y) = IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      (∀ i j : Fin h, D i (y j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin h, ∀ a : X.presheaf.stalk x, D i (D j a) = D j (D i a)) := by
  let _ := stalk_algebra_of_spec_map k p x
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_affine_etale_chart p x
  let _ := sections_algebra k p U
  let _ := c.algebra
  let _ : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  have := c.formally_etale_of_affine_chart hU
  have := c.etale_chart_is_scalar_tower
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    stalk_algebra_compatibility k p U x hxU (algebra_map_sections_eq k p U)
      (stalk_algebra_map_eq k p x) rfl
  have : IsLocalization ((hU.primeIdealOf ⟨x, hxU⟩).asIdeal).primeCompl
      (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have := noetherian_stalk_of_smooth k p x
  let _ : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    ((IsLocalRing.residue (X.presheaf.stalk x)).comp (base_to_stalk k p x)).toAlgebra
  have : IsScalarTower k (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsLocalRing.ResidueField.algebraMap_eq]
      rfl
  have := residue_field_map_at_point k p x rfl
  exact formally_etale_coordinates k (ULift.{u} (Fin m)) Γ(X, U)
    ((hU.primeIdealOf ⟨x, hxU⟩).asIdeal) (X.presheaf.stalk x)

theorem ideal_order_mul (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I J : X.IdealSheafData) (x : X) :
    ideal_order_at (I * J) x = ideal_order_at I x + ideal_order_at J x := by
  let _ := stalk_algebra_of_spec_map k p x
  have := noetherian_stalk_of_smooth k p x
  obtain ⟨h, y, D, hlo_136, hD, h_loc_1639⟩ := smooth_stalk_local_algebra k p x
  simp only [ideal_order_equals_stalk_order, ideal_sheaf_stalk_mul]
  exact local_order_of_coordinate_derivations y D hlo_136 hD h_loc_1639 (fun n hn => nat_cast_is_unit_in_stalk k p x hn)
    (ideal_sheaf_stalk I x) (ideal_sheaf_stalk J x)

theorem ideal_order_pow (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (c : ℕ) (x : X) :
    ideal_order_at (I ^ c) x = (c : ℕ∞) * ideal_order_at I x := by
  let _ := stalk_algebra_of_spec_map k p x
  have := noetherian_stalk_of_smooth k p x
  obtain ⟨h, y, D, hlo_136, hD, h_loc_1639⟩ := smooth_stalk_local_algebra k p x
  simp only [ideal_order_equals_stalk_order, ideal_stalk_pow]
  exact coordinate_derivation_detects_order y D hlo_136 hD h_loc_1639 (fun n hn => nat_cast_is_unit_in_stalk k p x hn)
    (ideal_sheaf_stalk I x) c

theorem enat_mul_le_mul_iff {c : ℕ} (hc : 1 ≤ c) (m : ℕ) (a : ℕ∞) :
    (c : ℕ∞) * (m : ℕ∞) ≤ (c : ℕ∞) * a ↔ (m : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top =>
    have hc0 : (c : ℕ∞) ≠ 0 := by
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    have htop : (c : ℕ∞) * ⊤ = ⊤ := by simp [hc0]
    simp [htop]
  | coe n =>
    constructor
    · intro hle
      have h' : c * m ≤ c * n := by exact_mod_cast hle
      have h'' : m ≤ n := Nat.le_of_mul_le_mul_left h' (by omega)
      exact_mod_cast h''
    · intro hle
      have h' : m ≤ n := by exact_mod_cast hle
      have h'' : c * m ≤ c * n := Nat.mul_le_mul (le_refl c) h'
      exact_mod_cast h''

theorem order_locus_pow_1 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    order_at_least_locus (I ^ c) (c * m) = order_at_least_locus I m := by
  ext x
  rw [mem_order_at_least_locus, mem_order_at_least_locus, ideal_order_pow k p I c x, Nat.cast_mul]
  exact enat_mul_le_mul_iff hc m (ideal_order_at I x)

end SchemeGeometry_7
