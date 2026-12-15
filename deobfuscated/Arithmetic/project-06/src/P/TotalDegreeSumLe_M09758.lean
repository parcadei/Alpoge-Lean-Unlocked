module

public import P.MappedPolynomialMemWittRelationSpan_M98386
import P.ExistsHomogeneousPair_M42316

public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition
open Ari_102.Pri_101.PolynomialElimination_2.Alg_101 (exists_homogeneous_pair_1)

namespace polynomial_factorization_condition

variable {K : Type} [Field K] {d r : ℕ}

theorem total_degree_le_of_homogeneous {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem total_degree_sum_le_1 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem total_degree_nat_cast {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def integral_presentation_values (r : ℕ) (i : Fin d) : Fin 2 → SevenIndexConstraint r × Fin d := ![(SevenIndexConstraint.exists_common_polynomial_denominator, i), (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i)]

def bivariate_polynomial_transform_4 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := rename (Equiv.swap (0 : Fin 2) 1) h

theorem binary_lift_ne_zero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : bivariate_polynomial_transform_4 h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem homogeneous_binary_lift {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (bivariate_polynomial_transform_4 h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem rename_binary_lift (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (integral_presentation_values r i) (bivariate_polynomial_transform_4 (h i)) = enlarged_index_coordinate_polynomial K d r h i := by
  have e : (rename (integral_presentation_values r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i), X (SevenIndexConstraint.exists_common_polynomial_denominator, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [integral_presentation_values]
  exact DFunLike.congr_fun e (h i)

def auxiliary_graph_polynomial (r : ℕ) (i : Fin d) : MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  X (SevenIndexConstraint.left_index_constraint, i) * X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) + X (SevenIndexConstraint.right_index_constraint, i) * X (SevenIndexConstraint.exists_common_polynomial_denominator, i)

def indexed_constraint_polynomial (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  X (SevenIndexConstraint.left_index_constraint, i) ^ k * X (SevenIndexConstraint.right_index_constraint, i) ^ (G - k) * (G.choose k : MvPolynomial (SevenIndexConstraint r × Fin d) K)

def constraint_polynomial (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  ∑ j ∈ Finset.range G, auxiliary_graph_polynomial r i ^ j * C c ^ (G - 1 - j)

theorem auxiliary_graph_polynomial_identity (i : Fin d) :
    (auxiliary_graph_polynomial (K := K) r i).totalDegree ≤ 2 := by
  unfold auxiliary_graph_polynomial
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem degree_bound_of_le (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (indexed_constraint_polynomial (K := K) r i G k).totalDegree ≤ G := by
  unfold indexed_constraint_polynomial
  have h1 := totalDegree_mul (X (SevenIndexConstraint.left_index_constraint, i) ^ k * X (SevenIndexConstraint.right_index_constraint, i) ^ (G - k) :
    MvPolynomial (SevenIndexConstraint r × Fin d) K) (G.choose k : MvPolynomial (SevenIndexConstraint r × Fin d) K)
  have h2 := totalDegree_mul (X (SevenIndexConstraint.left_index_constraint, i) ^ k : MvPolynomial (SevenIndexConstraint r × Fin d) K)
    (X (SevenIndexConstraint.right_index_constraint, i) ^ (G - k))
  rw [total_degree_nat_cast] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem graph_term_total_degree_le (i : Fin d) (c : K) (G : ℕ) :
    (constraint_polynomial r i c G).totalDegree ≤ 2 * G := by
  refine total_degree_sum_le_1 _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (auxiliary_graph_polynomial (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (auxiliary_graph_polynomial (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (auxiliary_graph_polynomial_identity (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (SevenIndexConstraint r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem exists_graph_polynomials_degree_bound (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (SevenIndexConstraint r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      enlarged_index_coordinate_polynomial K d r h i * Q₁ + X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ G * Q₂ =
        X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ δ * auxiliary_graph_polynomial r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = bivariate_polynomial_transform_4 (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := exists_homogeneous_pair_1 (binary_lift_ne_zero h0) (homogeneous_binary_lift hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), indexed_constraint_polynomial r i G k * rename (integral_presentation_values r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), indexed_constraint_polynomial r i G k * rename (integral_presentation_values r i) (q₂ k), ?_, ?_, ?_⟩
  · refine total_degree_sum_le_1 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (degree_bound_of_le i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_homogeneous (h₁ k)))).trans (by omega))
  · refine total_degree_sum_le_1 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (degree_bound_of_le i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_homogeneous (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, auxiliary_graph_polynomial, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have prime_bound_of_valuation_reduction := congrArg (rename (integral_presentation_values r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pair_eq_code_of_equality : integral_presentation_values r i 0 = (SevenIndexConstraint.exists_common_polynomial_denominator, i) := rfl
    have f1 : integral_presentation_values r i 1 = (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, rename_binary_lift, pair_eq_code_of_equality, f1] at prime_bound_of_valuation_reduction
    unfold indexed_constraint_polynomial
    simp only [mul_pow]
    linear_combination (-(X (SevenIndexConstraint.left_index_constraint, i) ^ k * X (SevenIndexConstraint.right_index_constraint, i) ^ (G - k) *
      (G.choose k : MvPolynomial (SevenIndexConstraint r × Fin d) K))) * prime_bound_of_valuation_reduction

end polynomial_factorization_condition

open polynomial_factorization_condition in
theorem polynomial_factorization : polynomial_factorization_condition := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := exists_graph_polynomials_degree_bound (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ δ i * constraint_polynomial r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ δ i : MvPolynomial (SevenIndexConstraint r × Fin d) K)
      (constraint_polynomial r i c G)
    have := graph_term_total_degree_le (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : constraint_polynomial r i c G * (auxiliary_graph_polynomial r i - C c) = auxiliary_graph_polynomial r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : scalar_coordinate_polynomial K d r c i = auxiliary_graph_polynomial r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (SevenIndexConstraint r × Fin d) K) * hsum + X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ δ i * hg

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
