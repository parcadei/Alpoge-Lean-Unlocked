import Mathlib
import R.ExistsGeometricBoundOfGenerators_M88175
import R.IterateIdealSucc_M70167
import R.FormallyEtaleModuleProperty_M17731

namespace SchemeGeometry_7
namespace PolynomialGeometry_1

open PolynomialGeometry

private theorem etale_coordinate_derivation_span {k : Type*} [CommRing k] {ι : Type*} [Finite ι]
    {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (X : Set S) (K : Ideal S)
    (h : ∀ i : ι, ∀ x ∈ X, coordinate_derivation_2 k ι S i x ∈ K)
    (D : Derivation k S S) {x : S} (hx : x ∈ X) : D x ∈ K := by
  classical
  let N : Submodule S (Derivation k S S) :=
    { carrier := {D : Derivation k S S | ∀ y ∈ X, D y ∈ K}
      add_mem' := by
        intro a b ha hb
        show ∀ y ∈ X, (a + b) y ∈ K
        intro y hy
        have hab : (a + b) y = a y + b y := rfl
        rw [hab]
        exact Ideal.add_mem K (ha y hy) (hb y hy)
      zero_mem' := by
        show ∀ y ∈ X, (0 : Derivation k S S) y ∈ K
        intro y _
        have h0 : (0 : Derivation k S S) y = 0 := rfl
        rw [h0]
        exact Ideal.zero_mem K
      smul_mem' := by
        intro c a ha
        show ∀ y ∈ X, (c • a) y ∈ K
        intro y hy
        have hc : (c • a) y = c * a y := rfl
        rw [hc]
        exact Ideal.mul_mem_left K _ (ha y hy) }
  have hlo_136 : (⊤ : Submodule S (Derivation k S S)) ≤ N := by
    rw [← coordinate_derivations_span k ι S, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hDN : D ∈ N := hlo_136 Submodule.mem_top
  exact hDN x hx

section

variable (k : Type*) [CommRing k] (L : Type*) [CommRing L] [Algebra k L]
  (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S' : Type*) [CommRing S'] [Algebra L S'] [Algebra (MvPolynomial ι L) S']
  [IsScalarTower L (MvPolynomial ι L) S'] [Algebra.FormallyEtale (MvPolynomial ι L) S']
  [Algebra k S'] [IsScalarTower k L S']

theorem coordinate_derivation_map_1 (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators L ι S' i) (i : ι) (f : S) :
    coordinate_derivation_2 L ι S' i (φ f) = φ (coordinate_derivation_2 k ι S i f) := by
  let _ : Algebra S S' := φ.toRingHom.toAlgebra
  have h_le_893 : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have aeval_smul_of_homogeneous_2 : ∀ (s : S) (x : S'), s • x = φ s * x := fun _ _ => rfl
  have h_loc_10115 : ∀ (c : k) (x : S), φ (c • x) = c • φ x := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, φ.commutes]
  have hcomp : ∀ (c : k) (y : S'), c • y = (algebraMap k L c) • y := by
    intro c y
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k L S']
  have h_loc_17817 : ∀ x y : S', coordinate_derivation_2 L ι S' i (x + y)
      = coordinate_derivation_2 L ι S' i x + coordinate_derivation_2 L ι S' i y :=
    fun x y => (coordinate_derivation_2 L ι S' i).toLinearMap.map_add x y
  have h_loc_6789 : ∀ x y : S, coordinate_derivation_2 k ι S i (x + y)
      = coordinate_derivation_2 k ι S i x + coordinate_derivation_2 k ι S i y :=
    fun x y => (coordinate_derivation_2 k ι S i).toLinearMap.map_add x y
  have h_loc_20402 : ∀ (c : L) (y : S'), coordinate_derivation_2 L ι S' i (c • y) = c • coordinate_derivation_2 L ι S' i y :=
    fun c y => (coordinate_derivation_2 L ι S' i).toLinearMap.map_smul c y
  have h_le_6341 : ∀ (c : k) (x : S), coordinate_derivation_2 k ι S i (c • x) = c • coordinate_derivation_2 k ι S i x :=
    fun c x => (coordinate_derivation_2 k ι S i).toLinearMap.map_smul c x
  have h_loc_5148 : ∀ (c : k) (y : S'),
      coordinate_derivation_2 L ι S' i (c • y) = c • coordinate_derivation_2 L ι S' i y := by
    intro c y
    rw [hcomp c y, h_loc_20402, ← hcomp]
  let F₁ : S →ₗ[k] S' :=
    { toFun := fun s => coordinate_derivation_2 L ι S' i (φ s)
      map_add' := by
        intro x y
        show coordinate_derivation_2 L ι S' i (φ (x + y))
            = coordinate_derivation_2 L ι S' i (φ x) + coordinate_derivation_2 L ι S' i (φ y)
        rw [map_add, h_loc_17817]
      map_smul' := by
        intro c x
        show coordinate_derivation_2 L ι S' i (φ (c • x)) = c • coordinate_derivation_2 L ι S' i (φ x)
        rw [h_loc_10115, h_loc_5148] }
  let F₂ : S →ₗ[k] S' :=
    { toFun := fun s => φ (coordinate_derivation_2 k ι S i s)
      map_add' := by
        intro x y
        show φ (coordinate_derivation_2 k ι S i (x + y))
            = φ (coordinate_derivation_2 k ι S i x) + φ (coordinate_derivation_2 k ι S i y)
        rw [h_loc_6789, map_add]
      map_smul' := by
        intro c x
        show φ (coordinate_derivation_2 k ι S i (c • x)) = c • φ (coordinate_derivation_2 k ι S i x)
        rw [h_le_6341, h_loc_10115] }
  let D₁ : Derivation k S S' := Derivation.mk' F₁ (by
    intro a b
    show coordinate_derivation_2 L ι S' i (φ (a * b))
        = a • coordinate_derivation_2 L ι S' i (φ b) + b • coordinate_derivation_2 L ι S' i (φ a)
    rw [map_mul, (coordinate_derivation_2 L ι S' i).leibniz]
    simp only [aeval_smul_of_homogeneous_2, smul_eq_mul])
  let D₂ : Derivation k S S' := Derivation.mk' F₂ (by
    intro a b
    show φ (coordinate_derivation_2 k ι S i (a * b))
        = a • φ (coordinate_derivation_2 k ι S i b) + b • φ (coordinate_derivation_2 k ι S i a)
    rw [(coordinate_derivation_2 k ι S i).leibniz]
    simp only [aeval_smul_of_homogeneous_2, smul_eq_mul, map_add, map_mul])
  have h_loc_4054 : ∀ j : ι, D₁ (exists_geometric_bound_of_generators k ι S j) = D₂ (exists_geometric_bound_of_generators k ι S j) := by
    intro j
    show coordinate_derivation_2 L ι S' i (φ (exists_geometric_bound_of_generators k ι S j)) = φ (coordinate_derivation_2 k ι S i (exists_geometric_bound_of_generators k ι S j))
    rw [hφ j, coordinate_derivation_generator, coordinate_derivation_generator]
    split_ifs with hij
    · exact (map_one φ).symm
    · exact (map_zero φ).symm
  have hD : D₁ = D₂ := formally_etale_module_property k ι S S' D₁ D₂ h_loc_4054
  exact DFunLike.congr_fun hD f

theorem map_relative_transform_le_1 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators L ι S' i) (J : Ideal S) :
    Ideal.map φ (relative_ideal_transform_1 k J) ≤ relative_ideal_transform_1 L (Ideal.map φ J) := by
  rw [Ideal.map_le_iff_le_comap, derivative_ideal_le_iff]
  constructor
  · intro y hy
    rw [Ideal.mem_comap]
    exact ideal_le_enlargement L (Ideal.map φ J) (Ideal.mem_map_of_mem φ hy)
  · intro D x hx
    have key : ∀ i : ι, ∀ y ∈ (J : Set S),
        coordinate_derivation_2 k ι S i y ∈ Ideal.comap φ (relative_ideal_transform_1 L (Ideal.map φ J)) := by
      intro i y hy
      rw [Ideal.mem_comap,
        ← coordinate_derivation_map_1 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
      exact derivation_mem_differential_ideal_1 L (Ideal.map φ J) (coordinate_derivation_2 L ι S' i)
        (Ideal.mem_map_of_mem φ (show y ∈ J from hy))
    exact etale_coordinate_derivation_span (ι := ι) (J : Set S)
      (Ideal.comap φ (relative_ideal_transform_1 L (Ideal.map φ J))) key D (show x ∈ (J : Set S) from hx)

theorem coordinate_derivation_mem_map (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators L ι S' i) (i : ι) (J : Ideal S)
    {g : S'} (hg : g ∈ Ideal.map φ J) :
    coordinate_derivation_2 L ι S' i g ∈ Ideal.map φ (relative_ideal_transform_1 k J) := by
  have hle : Ideal.map φ J ≤ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap]
    exact Ideal.subset_span ⟨y, hy, rfl⟩
  have h_loc_5913 : Ideal.span (⇑φ '' (J : Set S)) ≤ Ideal.map φ (relative_ideal_transform_1 k J) := by
    rw [Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact Ideal.mem_map_of_mem φ (ideal_le_enlargement k J (show y ∈ J from hy))
  have hD : ∀ z ∈ (⇑φ '' (J : Set S)),
      coordinate_derivation_2 L ι S' i z ∈ Ideal.map φ (relative_ideal_transform_1 k J) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [coordinate_derivation_map_1 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
    exact Ideal.mem_map_of_mem φ
      (derivation_mem_differential_ideal_1 k J (coordinate_derivation_2 k ι S i) (show y ∈ J from hy))
  exact derivation_mem_of_span_1 (coordinate_derivation_2 L ι S' i) h_loc_5913 hD (hle hg)

theorem relative_transform_base_change_1 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators L ι S' i) (J : Ideal S) :
    relative_ideal_transform_1 L (Ideal.map φ J) ≤ Ideal.map φ (relative_ideal_transform_1 k J) := by
  rw [derivative_ideal_le_iff]
  refine ⟨Ideal.map_mono (ideal_le_enlargement k J), ?_⟩
  intro D g hg
  have key : ∀ i : ι, ∀ y ∈ ((Ideal.map φ J : Ideal S') : Set S'),
      coordinate_derivation_2 L ι S' i y ∈ Ideal.map φ (relative_ideal_transform_1 k J) := by
    intro i y hy
    exact coordinate_derivation_mem_map (k := k) (L := L) (ι := ι) (S := S) (S' := S')
      φ hφ i J (show y ∈ Ideal.map φ J from hy)
  exact etale_coordinate_derivation_span (ι := ι) ((Ideal.map φ J : Ideal S') : Set S')
    (Ideal.map φ (relative_ideal_transform_1 k J)) key D
    (show g ∈ ((Ideal.map φ J : Ideal S') : Set S') from hg)

theorem formally_etale_polynomial_extension [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators L ι S' i) (J : Ideal S) :
    Ideal.map φ (relative_ideal_transform_1 k J) = relative_ideal_transform_1 L (Ideal.map φ J) :=
  le_antisymm
    (map_relative_transform_le_1 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)
    (relative_transform_base_change_1 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)

theorem formally_etale_coordinate_property [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators L ι S' i) (r : ℕ) (J : Ideal S) :
    Ideal.map φ (iterate_ideal_operation k r J) = iterate_ideal_operation L r (Ideal.map φ J) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [iterate_ideal_succ, iterate_ideal_succ, ← ih,
        PolynomialGeometry_1.formally_etale_polynomial_extension (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ]

end

end PolynomialGeometry_1
end SchemeGeometry_7
