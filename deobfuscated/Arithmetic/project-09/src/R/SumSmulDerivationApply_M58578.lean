import Mathlib
import R.ExistsGeometricBoundOfGenerators_M88175
import R.IterateIdealSucc_M70167
import R.FormallyEtaleModuleProperty_M17731

namespace SchemeGeometry_7
namespace PolynomialGeometry

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem chart_coordinate_of_ne_pivot
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (i : ι) (h_mem_2404 : i ∈ T) (his : i ≠ s) (f : S) :
    coordinate_derivation_2 k ι S₁ i (φ f)
      = exists_geometric_bound_of_generators k ι S₁ s * φ (coordinate_derivation_2 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show algebraMap k S₁ x = φ (algebraMap k S x)
    exact (φ.commutes x).symm
  have aeval_smul_of_homogeneous_2 : ∀ (a : S) (z : S₁), a • z = φ a * z := fun _ _ => rfl
  let L₁ : S →ₗ[k] S₁ := (coordinate_derivation_2 k ι S₁ i).toLinearMap.comp φ.toLinearMap
  let L₂ : S →ₗ[k] S₁ :=
    (LinearMap.mulLeft k (exists_geometric_bound_of_generators k ι S₁ s)).comp
      (φ.toLinearMap.comp (coordinate_derivation_2 k ι S i).toLinearMap)
  have h₁ : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show coordinate_derivation_2 k ι S₁ i (φ (a * b))
        = a • coordinate_derivation_2 k ι S₁ i (φ b) + b • coordinate_derivation_2 k ι S₁ i (φ a)
    simp only [aeval_smul_of_homogeneous_2, map_mul, (coordinate_derivation_2 k ι S₁ i).leibniz, smul_eq_mul]
  have h₂ : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show exists_geometric_bound_of_generators k ι S₁ s * φ (coordinate_derivation_2 k ι S i (a * b))
        = a • (exists_geometric_bound_of_generators k ι S₁ s * φ (coordinate_derivation_2 k ι S i b))
          + b • (exists_geometric_bound_of_generators k ι S₁ s * φ (coordinate_derivation_2 k ι S i a))
    simp only [aeval_smul_of_homogeneous_2, (coordinate_derivation_2 k ι S i).leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have hD : Derivation.mk' L₁ h₁ = Derivation.mk' L₂ h₂ := by
    refine formally_etale_module_property k ι S S₁ _ _ ?_
    intro j
    show coordinate_derivation_2 k ι S₁ i (φ (exists_geometric_bound_of_generators k ι S j))
        = exists_geometric_bound_of_generators k ι S₁ s * φ (coordinate_derivation_2 k ι S i (exists_geometric_bound_of_generators k ι S j))
    by_cases h_loc_10535 : j ∈ T
    · by_cases hjs : j = s
      · subst hjs
        rw [hs]
        simp only [coordinate_derivation_generator, if_neg his, map_zero, mul_zero]
      · rw [combine_arithmetic_bounds j h_loc_10535 hjs, (coordinate_derivation_2 k ι S₁ i).leibniz]
        simp only [smul_eq_mul, coordinate_derivation_generator, if_neg his, mul_zero, zero_add]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]
    · rw [hout j h_loc_10535]
      have hij : i ≠ j := by rintro rfl; exact h_loc_10535 h_mem_2404
      simp only [coordinate_derivation_generator, if_neg hij, map_zero, mul_zero]
  exact DFunLike.congr_fun hD f

theorem chart_change_coordinate
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (h_loc_23778 : s ∈ T) (i : ι) (h_mem_2404 : i ∉ T) (f : S) :
    coordinate_derivation_2 k ι S₁ i (φ f) = φ (coordinate_derivation_2 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have halg : ∀ x : S, algebraMap S S₁ x = φ x := fun x => rfl
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun x => by rw [halg]; exact (φ.commutes x).symm
  have aeval_smul_of_homogeneous_2 : ∀ (a : S) (x : S₁), a • x = φ a * x := by
    intro a x
    rw [Algebra.smul_def, halg]
  have his : i ≠ s := fun h => h_mem_2404 (by rw [h]; exact h_loc_23778)
  have h₁ : ∀ a b : S,
      ((coordinate_derivation_2 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) (a * b)
        = a • ((coordinate_derivation_2 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) b
          + b • ((coordinate_derivation_2 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) a := by
    intro a b
    show coordinate_derivation_2 k ι S₁ i (φ (a * b))
        = a • coordinate_derivation_2 k ι S₁ i (φ b) + b • coordinate_derivation_2 k ι S₁ i (φ a)
    rw [map_mul, Derivation.leibniz]
    simp only [aeval_smul_of_homogeneous_2, smul_eq_mul]
  have h₂ : ∀ a b : S,
      ((φ.toLinearMap : S →ₗ[k] S₁).comp (coordinate_derivation_2 k ι S i).toLinearMap) (a * b)
        = a • ((φ.toLinearMap : S →ₗ[k] S₁).comp (coordinate_derivation_2 k ι S i).toLinearMap) b
          + b • ((φ.toLinearMap : S →ₗ[k] S₁).comp (coordinate_derivation_2 k ι S i).toLinearMap) a := by
    intro a b
    show φ (coordinate_derivation_2 k ι S i (a * b))
        = a • φ (coordinate_derivation_2 k ι S i b) + b • φ (coordinate_derivation_2 k ι S i a)
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, aeval_smul_of_homogeneous_2]
  have key :
      Derivation.mk' ((coordinate_derivation_2 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) h₁
        = Derivation.mk' ((φ.toLinearMap : S →ₗ[k] S₁).comp
            (coordinate_derivation_2 k ι S i).toLinearMap) h₂ := by
    refine formally_etale_module_property k ι S S₁ _ _ ?_
    intro j
    show coordinate_derivation_2 k ι S₁ i (φ (exists_geometric_bound_of_generators k ι S j)) = φ (coordinate_derivation_2 k ι S i (exists_geometric_bound_of_generators k ι S j))
    by_cases hj : j ∈ T
    · by_cases hjs : j = s
      · rw [hjs, hs, coordinate_eval_ne k ι S₁ i s his,
          coordinate_eval_ne k ι S i s his, map_zero]
      · have hij : i ≠ j := fun h => h_mem_2404 (by rw [h]; exact hj)
        rw [combine_arithmetic_bounds j hj hjs, Derivation.leibniz, coordinate_eval_ne k ι S₁ i s his,
          coordinate_eval_ne k ι S₁ i j hij, coordinate_eval_ne k ι S i j hij,
          smul_zero, smul_zero, add_zero, map_zero]
    · rw [hout j hj, coordinate_derivation_generator, coordinate_derivation_generator]
      split_ifs with h
      · exact (map_one φ).symm
      · exact (map_zero φ).symm
  exact DFunLike.congr_fun key f

theorem chart_change_on_elements
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (h_loc_23778 : s ∈ T) (f : S) :
    exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ f)
      = φ (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have aeval_smul_of_homogeneous_2 : ∀ (a : S) (z : S₁), a • z = φ a * z := fun a z => Algebra.smul_def a z
  have weighted_power_sum_add : ∀ x y : S,
      (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i (x + y))
        = (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i x)
          + (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i y) := by
    intro x y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, mul_add]
  have weighted_power_sum_smul : ∀ (c : k) (x : S),
      (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i (c • x))
        = c • (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i x) := by
    intro c x
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, mul_smul_comm]
  have h_loc_8221 : ∀ a b : S,
      (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i (a * b))
        = a * (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i b)
          + b * (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i a) := by
    intro a b
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  let L₁ : S →ₗ[k] S₁ :=
    { toFun := fun x => exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ x)
      map_add' := by
        intro x y
        show exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ (x + y))
          = exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ x)
            + exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ y)
        rw [map_add, map_add, mul_add]
      map_smul' := by
        intro c x
        show exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ (c • x))
          = c • (exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ x))
        rw [map_smul, Derivation.map_smul, mul_smul_comm] }
  let L₂ : S →ₗ[k] S₁ :=
    { toFun := fun x => φ (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i x)
      map_add' := by
        intro x y
        show φ (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i (x + y))
          = φ (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i x)
            + φ (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i y)
        rw [weighted_power_sum_add, map_add]
      map_smul' := by
        intro c x
        show φ (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i (c • x))
          = c • φ (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i x)
        rw [weighted_power_sum_smul, map_smul] }
  have h_loc_7636 : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ (a * b))
      = a • (exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ b))
        + b • (exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ a))
    rw [map_mul, Derivation.leibniz, aeval_smul_of_homogeneous_2 a, aeval_smul_of_homogeneous_2 b]
    simp only [smul_eq_mul]
    ring
  have h_loc_2666 : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show φ (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i (a * b))
      = a • φ (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i b)
        + b • φ (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i a)
    rw [h_loc_8221, map_add, map_mul, map_mul, aeval_smul_of_homogeneous_2 a, aeval_smul_of_homogeneous_2 b]
  have hD : Derivation.mk' L₁ h_loc_7636 = Derivation.mk' L₂ h_loc_2666 := by
    refine formally_etale_module_property k ι S S₁ _ _ fun j => ?_
    show exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ (exists_geometric_bound_of_generators k ι S j))
      = φ (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i (exists_geometric_bound_of_generators k ι S j))
    have hsum : (∑ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i (exists_geometric_bound_of_generators k ι S j))
        = if j ∈ T then exists_geometric_bound_of_generators k ι S j else 0 := by
      have h_loc_5629 : ∀ i ∈ T, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i (exists_geometric_bound_of_generators k ι S j)
          = if i = j then exists_geometric_bound_of_generators k ι S j else 0 := by
        intro i _
        rw [coordinate_derivation_generator]
        by_cases h : i = j
        · subst h
          simp
        · simp [h]
      rw [Finset.sum_congr rfl h_loc_5629]
      by_cases hj : j ∈ T
      · rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro i _ hij
          rw [if_neg hij]
        · intro h
          exact absurd hj h
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i ≠ j := by
          rintro rfl
          exact hj hi
        rw [if_neg hij]
    rw [hsum]
    by_cases hjs : j = s
    · subst hjs
      rw [hs, if_pos h_loc_23778, hs, generator_coordinate_equals_one, mul_one]
    · by_cases h_loc_10535 : j ∈ T
      · have h1 : coordinate_derivation_2 k ι S₁ s (exists_geometric_bound_of_generators k ι S₁ s) = 1 :=
          generator_coordinate_equals_one k ι S₁ s
        have h2 : coordinate_derivation_2 k ι S₁ s (exists_geometric_bound_of_generators k ι S₁ j) = 0 :=
          coordinate_eval_ne k ι S₁ s j (Ne.symm hjs)
        rw [if_pos h_loc_10535, combine_arithmetic_bounds j h_loc_10535 hjs, Derivation.leibniz, h1, h2]
        simp only [smul_eq_mul]
        ring
      · have eva_108 : s ≠ j := by
          rintro rfl
          exact h_loc_10535 h_loc_23778
        rw [if_neg h_loc_10535, map_zero, hout j h_loc_10535,
          coordinate_eval_ne k ι S₁ s j eva_108, mul_zero]
  exact DFunLike.congr_fun hD f

theorem exceptional_coordinate_formula
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (h_loc_23778 : s ∈ T) (f : S) :
    exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ f)
      = φ (exists_geometric_bound_of_generators k ι S s * coordinate_derivation_2 k ι S s f
          + ∑ i ∈ T.erase s, exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i f) := by
  rw [chart_change_on_elements k ι S S₁ φ T s combine_arithmetic_bounds hs hout h_loc_23778 f]
  refine congrArg φ ?_
  exact (Finset.add_sum_erase T (fun i => exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i f) h_loc_23778).symm

theorem coordinate_map_of_regular_generator
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (hnzd : exists_geometric_bound_of_generators k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_mem_2404 : i ∈ T) (his : i ≠ s)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1) * g) :
    φ (coordinate_derivation_2 k ι S i f) = exists_geometric_bound_of_generators k ι S₁ s ^ e * coordinate_derivation_2 k ι S₁ i g := by
  have h1 : coordinate_derivation_2 k ι S₁ i (φ f)
      = exists_geometric_bound_of_generators k ι S₁ s * φ (coordinate_derivation_2 k ι S i f) :=
    chart_coordinate_of_ne_pivot k ι S S₁ φ T s combine_arithmetic_bounds hs hout i h_mem_2404 his f
  have hy : coordinate_derivation_2 k ι S₁ i (exists_geometric_bound_of_generators k ι S₁ s) = 0 :=
    coordinate_eval_ne k ι S₁ i s his
  have ten_101 : coordinate_derivation_2 k ι S₁ i (exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hy, smul_zero, smul_zero]
  rw [hfg, Derivation.leibniz, ten_101, smul_zero, add_zero, smul_eq_mul] at h1
  have key : (φ (coordinate_derivation_2 k ι S i f)
      - exists_geometric_bound_of_generators k ι S₁ s ^ e * coordinate_derivation_2 k ι S₁ i g) * exists_geometric_bound_of_generators k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 : φ (coordinate_derivation_2 k ι S i f)
      - exists_geometric_bound_of_generators k ι S₁ s ^ e * coordinate_derivation_2 k ι S₁ i g = 0 :=
    (mem_nonZeroDivisors_iff.mp hnzd).2 _ key
  linear_combination h3

theorem chart_coordinate_of_mem
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (h_loc_23778 : s ∈ T) (i : ι) (h_mem_2404 : i ∉ T)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1) * g) :
    φ (coordinate_derivation_2 k ι S i f) = exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1) * coordinate_derivation_2 k ι S₁ i g := by
  have his : i ≠ s := fun h => h_mem_2404 (by rw [h]; exact h_loc_23778)
  have hz : coordinate_derivation_2 k ι S₁ i (exists_geometric_bound_of_generators k ι S₁ s) = 0 :=
    coordinate_eval_ne k ι S₁ i s his
  have ten_101 : coordinate_derivation_2 k ι S₁ i (exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  rw [← chart_change_coordinate k ι S S₁ φ T s combine_arithmetic_bounds hs hout h_loc_23778 i h_mem_2404 f, hfg,
    Derivation.leibniz, ten_101, smul_zero, add_zero, smul_eq_mul]

theorem chart_product_of_regular_pivot
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (h_loc_23778 : s ∈ T) (hnzd : exists_geometric_bound_of_generators k ι S₁ s ∈ nonZeroDivisors S₁)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1) * g) :
    φ (coordinate_derivation_2 k ι S s f)
      = exists_geometric_bound_of_generators k ι S₁ s ^ e
        * (exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, exists_geometric_bound_of_generators k ι S₁ i * coordinate_derivation_2 k ι S₁ i g) := by
  have ten_101 : coordinate_derivation_2 k ι S₁ s (exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1))
      = ((e + 1 : ℕ) : S₁) * exists_geometric_bound_of_generators k ι S₁ s ^ e := by
    rw [Derivation.leibniz_pow, generator_coordinate_equals_one, Nat.add_sub_cancel]
    simp only [smul_eq_mul, mul_one, nsmul_eq_mul]
  have h2 : coordinate_derivation_2 k ι S₁ s (φ f)
      = exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1) * coordinate_derivation_2 k ι S₁ s g
        + ((e + 1 : ℕ) : S₁) * exists_geometric_bound_of_generators k ι S₁ s ^ e * g := by
    rw [hfg, Derivation.leibniz, ten_101]
    simp only [smul_eq_mul]
    ring
  have h_loc_4651 : ∑ i ∈ T.erase s, φ (exists_geometric_bound_of_generators k ι S i * coordinate_derivation_2 k ι S i f)
      = exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1)
        * ∑ i ∈ T.erase s, exists_geometric_bound_of_generators k ι S₁ i * coordinate_derivation_2 k ι S₁ i g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h_mem_2404 : i ∈ T := Finset.mem_of_mem_erase hi
    have his : i ≠ s := Finset.ne_of_mem_erase hi
    rw [map_mul, combine_arithmetic_bounds i h_mem_2404 his,
      coordinate_map_of_regular_generator k ι S S₁ φ T s combine_arithmetic_bounds hs hout hnzd i h_mem_2404 his f g e hfg]
    ring
  have h1 : exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s (φ f)
      = exists_geometric_bound_of_generators k ι S₁ s * φ (coordinate_derivation_2 k ι S s f)
        + exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1)
          * ∑ i ∈ T.erase s, exists_geometric_bound_of_generators k ι S₁ i * coordinate_derivation_2 k ι S₁ i g := by
    rw [exceptional_coordinate_formula k ι S S₁ φ T s combine_arithmetic_bounds hs hout h_loc_23778 f, map_add, map_mul, hs, map_sum, h_loc_4651]
  rw [h2] at h1
  have h0 : (φ (coordinate_derivation_2 k ι S s f)
      - exists_geometric_bound_of_generators k ι S₁ s ^ e
        * (exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, exists_geometric_bound_of_generators k ι S₁ i * coordinate_derivation_2 k ι S₁ i g))
      * exists_geometric_bound_of_generators k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  linear_combination h3

private theorem mul_mem_span_singleton_mul {R : Type*} [CommRing R] (a : R) (I : Ideal R)
    {g : R} (hg : g ∈ I) : a * g ∈ Ideal.span ({a} : Set R) * I :=
  Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)) hg

private theorem sum_smul_derivation_apply_3 {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {ι : Type*} (t : Finset ι) (c : ι → S) (D : ι → Derivation k S S) (x : S) :
    (∑ i ∈ t, c i • D i) x = ∑ i ∈ t, c i * D i x := by
  refine Finset.cons_induction_on t ?_ ?_
  · simp
  · intro a u ha ih
    rw [Finset.sum_cons, Finset.sum_cons]
    simp [ih]

theorem chart_change_inside_center [Fintype ι]
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (h_loc_23778 : s ∈ T) (hnzd : exists_geometric_bound_of_generators k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (blo_104 : Ideal.map φ J ≤ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (relative_ideal_transform_1 k J)
      ≤ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (m - 1)} * relative_ideal_transform_1 k J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmem : ∀ x ∈ J, ∃ g ∈ J₁, φ x = exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1) * g := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := Ideal.mem_span_singleton_mul.1 (blo_104 (Ideal.mem_map_of_mem φ hx))
    exact ⟨g, hg, hgx.symm⟩
  have hlo_102 : ∀ x ∈ J, ∀ i : ι,
      φ (coordinate_derivation_2 k ι S i x) ∈ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ e} * relative_ideal_transform_1 k J₁ := by
    intro x hx i
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    by_cases h_mem_2404 : i ∈ T
    · by_cases his : i = s
      · have h_loc_19016 : exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ j ∈ T.erase s, exists_geometric_bound_of_generators k ι S₁ j * coordinate_derivation_2 k ι S₁ j g
              ∈ relative_ideal_transform_1 k J₁ := by
          refine sub_mem (add_mem ?_ ?_) ?_
          · exact Ideal.mul_mem_left _ _
              (derivation_mem_differential_ideal_1 k J₁ (coordinate_derivation_2 k ι S₁ s) hg)
          · exact Ideal.mul_mem_left _ _ (ideal_le_enlargement k J₁ hg)
          · refine sum_mem fun j _ => ?_
            exact Ideal.mul_mem_left _ _
              (derivation_mem_differential_ideal_1 k J₁ (coordinate_derivation_2 k ι S₁ j) hg)
        rw [his, chart_product_of_regular_pivot k ι S S₁ φ T s combine_arithmetic_bounds hs hout h_loc_23778 hnzd x g e hgx]
        exact mul_mem_span_singleton_mul _ _ h_loc_19016
      · rw [coordinate_map_of_regular_generator k ι S S₁ φ T s combine_arithmetic_bounds hs hout hnzd i h_mem_2404 his x g e hgx]
        exact mul_mem_span_singleton_mul _ _
          (derivation_mem_differential_ideal_1 k J₁ (coordinate_derivation_2 k ι S₁ i) hg)
    · rw [chart_coordinate_of_mem k ι S S₁ φ T s combine_arithmetic_bounds hs hout h_loc_23778 i h_mem_2404 x g e hgx,
        pow_succ, mul_assoc]
      exact mul_mem_span_singleton_mul _ _
        (Ideal.mul_mem_left _ _
          (derivation_mem_differential_ideal_1 k J₁ (coordinate_derivation_2 k ι S₁ i) hg))
  rw [Ideal.map_le_iff_le_comap, derivative_ideal_le_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    refine Ideal.mem_comap.mpr ?_
    rw [hgx, pow_succ, mul_assoc]
    exact mul_mem_span_singleton_mul _ _
      (Ideal.mul_mem_left _ _ (ideal_le_enlargement k J₁ hg))
  · intro D x hx
    refine Ideal.mem_comap.mpr ?_
    have h1 : D x = (∑ i : ι, D (exists_geometric_bound_of_generators k ι S i) • coordinate_derivation_2 k ι S i) x :=
      congrArg (fun E : Derivation k S S => E x) (derivation_eq_sum_coordinate_derivations k ι S D)
    have hne_103 : D x = ∑ i : ι, D (exists_geometric_bound_of_generators k ι S i) * coordinate_derivation_2 k ι S i x := by
      rw [h1]
      exact sum_smul_derivation_apply_3 Finset.univ (fun i => D (exists_geometric_bound_of_generators k ι S i))
        (fun i => coordinate_derivation_2 k ι S i) x
    rw [hne_103, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (hlo_102 x hx i)

theorem chart_change_outside_center [Fintype ι]
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (h_loc_23778 : s ∈ T) (hnzd : exists_geometric_bound_of_generators k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (blo_104 : Ideal.map φ J ≤ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (iterate_ideal_operation k j J)
      ≤ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (m - j)} * iterate_ideal_operation k j J₁ := by
  have key : ∀ r : ℕ, r ≤ m → Ideal.map φ (iterate_ideal_operation k r J)
      ≤ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (m - r)} * iterate_ideal_operation k r J₁ := by
    intro r
    induction r with
    | zero =>
        intro _
        rw [iterate_ideal_zero k J, iterate_ideal_zero k J₁, Nat.sub_zero]
        exact blo_104
    | succ r ih =>
        intro hr
        have hrm : r ≤ m := Nat.le_of_succ_le hr
        have h1 : 1 ≤ m - r := by omega
        have exists_square_parameter_configuration := chart_change_inside_center k ι S S₁ φ T s combine_arithmetic_bounds hs hout h_loc_23778 hnzd
          (iterate_ideal_operation k r J) (iterate_ideal_operation k r J₁) (m - r) h1 (ih hrm)
        have hmm : m - r - 1 = m - (r + 1) := by omega
        rw [hmm] at exists_square_parameter_configuration
        rw [iterate_ideal_succ k r J, iterate_ideal_succ k r J₁]
        exact exists_square_parameter_configuration
  exact key j hj

end PolynomialGeometry
end SchemeGeometry_7
