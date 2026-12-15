import P.ExistsBihomogeneousCoordinates_M70605

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {k d g : ℕ}

theorem analytic_order_unique {u : GaloisEquivariantPlaneData k d} {β : ℂ} {n n' : ℕ} (h : u.analytic_order_condition_2 β n) (h' : u.analytic_order_condition_2 β n') :
    n = n' :=
  let ⟨_, h₁, h₂⟩ := (h.and h').exists
  h₁.symm.trans h₂

theorem relation_inclusion_eq_zero {A B : Subalgebra ℂ ℂ⸨X⸩} (i : A ≤ B) {c : PairedCoordinateIndices k → ℂ} {φ f : A} (h : alg_hom_eq_of_separable_pow c φ f = 0) :
    alg_hom_eq_of_separable_pow c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 := by
  have := congrArg (Subalgebra.inclusion i) h
  simpa only [alg_hom_eq_of_separable_pow, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero] using this

theorem quadratic_presentation_local_estimate (admissible_polynomial_family_estimate : differential_field_hypothesis) (dl : laurent_subalgebra_monic_polynomial_condition) (exists_integral_commutator_expansion : differential_extension_condition_6) {A B : Subalgebra ℂ ℂ⸨X⸩}
    (hA : laurent_subalgebra_condition A g) (hB : ProperFlatModel A B) (hk : 0 < k) (hd : d + 1 = 2 * g + k) {φ f : A} {u : GaloisEquivariantPlaneData k d}
    (hu : QuadraticAlgebraPresentation φ f u) {β : ℂ} {n : ℕ} (h₂ : u.analytic_order_condition_2 β n)
    (h₃ : (monic_of_monic_specializations u.2).rootMultiplicity β + n = d + 1) :
    laurent_subalgebra_condition B 0 ∧ ∀ y ∈ B, ((φ - algebraMap ℂ A β) ^ g : A).1 * y ∈ A := by
  obtain ⟨i, hn, γ', hγ⟩ := hB.exists_bihomogeneous_coordinates admissible_polynomial_family_estimate hA
  obtain ⟨hφ, hf, he, hD⟩ := hu
  obtain ⟨D', η, hD', hd', hη, hmul, exists_weighted_homogeneous_monic_relation, hmem⟩ := dl.exists_monic_pair_decomposition hA hγ i hk hφ hf (specialization_monic _) hD
  obtain ⟨hb, hm, -⟩ := exists_integral_commutator_expansion B γ' k d _ _ u D' β hγ hk hφ hf (relation_inclusion_eq_zero i he) hn hd'
  have eva_108 : D' * (η * η) ≠ 0 := (hD'.mul (hη.mul hη)).ne_zero
  rw [hmul, pow_two, rootMultiplicity_mul eva_108, rootMultiplicity_mul (right_ne_zero_of_mul eva_108),
    analytic_order_unique h₂ hb] at h₃
  have hdvd : (X - C β) ^ g ∣ η := by
    rw [show g = η.rootMultiplicity β by omega]
    exact pow_rootMultiplicity_dvd η β
  have hg : ((X - C β) ^ g).natDegree = g := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hle := natDegree_le_of_dvd hdvd hη.ne_zero
  obtain rfl : γ' = 0 := by omega
  obtain rfl := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C β).pow g) hη hdvd (by omega)
  refine ⟨hγ, fun y hy => ?_⟩
  simpa using hmem y hy

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
