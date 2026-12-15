import P.MappedPolynomialMemWittRelationSpan_M63488
import P.ExistsHomogeneousPair_M42316

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm
open Ari_102.Pri_101.PolynomialElimination_2.Alg_101 (exists_homogeneous_pair_1)

section h_arg_11478
variable {K : Type} [Field K]

theorem total_degree_le_of_homogeneous_1 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (h : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (h.totalDegree h0).le

theorem total_degree_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem total_degree_nat_cast_1 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def bivariate_sub_first_from_second (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0] h

theorem binary_form_lift_ne_zero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : bivariate_sub_first_from_second h ≠ 0 := by
  have local_valuation_transfer_of_variable_family : (aeval ![X 0, X 0 + X 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K).comp
      (aeval ![X 0, X 1 - X 0]) = AlgHom.id K _ := algHom_ext fun j => by
    fin_cases j <;> simp
  intro e
  apply h0
  have := DFunLike.congr_fun local_valuation_transfer_of_variable_family h
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  unfold bivariate_sub_first_from_second at e
  rw [e, map_zero]

theorem homogeneous_binary_form_lift {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (bivariate_sub_first_from_second h).IsHomogeneous δ := by
  have := hh.aeval (![X 0, X 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun j => by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [bivariate_sub_first_from_second] using this

def idempotent_index_pair {d : ℕ} (r : ℕ) (i : Fin d) : Fin 2 → IntegralLieBracketBasis r × Fin d := ![(IntegralLieBracketBasis.a, i), (IntegralLieBracketBasis.c, i)]

theorem rename_lift_eq_indexed_coordinate {d r : ℕ} (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (idempotent_index_pair r i) (bivariate_sub_first_from_second h) = enlarged_index_coordinate_polynomial K d r h i := by
  have : (rename (idempotent_index_pair r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp (aeval ![X 0, X 1 - X 0]) =
      aeval ![X (IntegralLieBracketBasis.a, i), X (IntegralLieBracketBasis.c, i) - X (IntegralLieBracketBasis.a, i)] := algHom_ext fun j => by
    fin_cases j <;> simp [idempotent_index_pair]
  exact DFunLike.congr_fun this h

end h_arg_11478

section h_arg_10648
variable (K : Type) [Field K] {d : ℕ} (r : ℕ) (i : Fin d)

def idempotent_coordinate_polynomial_2 : MvPolynomial (IntegralLieBracketBasis r × Fin d) K :=
  X (IntegralLieBracketBasis.t, i) * X (IntegralLieBracketBasis.a, i) + X (IntegralLieBracketBasis.s, i) * (X (IntegralLieBracketBasis.c, i) - X (IntegralLieBracketBasis.a, i))

def idempotent_coordinate_polynomial_1 (G k : ℕ) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K :=
  X (IntegralLieBracketBasis.t, i) ^ k * X (IntegralLieBracketBasis.s, i) ^ (G - k) * (G.choose k : MvPolynomial (IntegralLieBracketBasis r × Fin d) K)

def idempotent_coordinate_polynomial (G : ℕ) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K :=
  ∑ j ∈ Finset.range G, X (IntegralLieBracketBasis.m, i) ^ j * idempotent_coordinate_polynomial_2 K r i ^ (G - 1 - j)

theorem quadratic_coordinate_degree_le_two : (idempotent_coordinate_polynomial_2 K r i).totalDegree ≤ 2 := by
  unfold idempotent_coordinate_polynomial_2
  have h1 := totalDegree_mul (X (IntegralLieBracketBasis.t, i) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K) (X (IntegralLieBracketBasis.a, i))
  have h2 := totalDegree_mul (X (IntegralLieBracketBasis.s, i) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K) (X (IntegralLieBracketBasis.c, i) - X (IntegralLieBracketBasis.a, i))
  have h3 := totalDegree_sub (X (IntegralLieBracketBasis.c, i) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K) (X (IntegralLieBracketBasis.a, i))
  have h4 := totalDegree_add (X (IntegralLieBracketBasis.t, i) * X (IntegralLieBracketBasis.a, i) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K)
    (X (IntegralLieBracketBasis.s, i) * (X (IntegralLieBracketBasis.c, i) - X (IntegralLieBracketBasis.a, i)))
  simp only [totalDegree_X, max_self] at h1 h2 h3
  have h5 : max (X (IntegralLieBracketBasis.t, i) * X (IntegralLieBracketBasis.a, i) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K).totalDegree
      (X (IntegralLieBracketBasis.s, i) * (X (IntegralLieBracketBasis.c, i) - X (IntegralLieBracketBasis.a, i))).totalDegree ≤ 2 := max_le (by omega) (by omega)
  exact h4.trans h5

theorem auxiliary_total_degree_le_2 {G k : ℕ} (hk : k ≤ G) : (idempotent_coordinate_polynomial_1 K r i G k).totalDegree ≤ G := by
  unfold idempotent_coordinate_polynomial_1
  have h1 := totalDegree_mul (X (IntegralLieBracketBasis.t, i) ^ k * X (IntegralLieBracketBasis.s, i) ^ (G - k) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K)
    (G.choose k : MvPolynomial (IntegralLieBracketBasis r × Fin d) K)
  have h2 := totalDegree_mul (X (IntegralLieBracketBasis.t, i) ^ k : MvPolynomial (IntegralLieBracketBasis r × Fin d) K) (X (IntegralLieBracketBasis.s, i) ^ (G - k))
  rw [total_degree_nat_cast_1] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem exists_complementary_exponent (G j : ℕ) (hj : j < G) :
    (X (IntegralLieBracketBasis.s, i) * (X (IntegralLieBracketBasis.m, i) ^ j * idempotent_coordinate_polynomial_2 K r i ^ (G - 1 - j)) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K).totalDegree
      ≤ 2 * G - 1 - j ∧
    (X (IntegralLieBracketBasis.m, i) ^ j * idempotent_coordinate_polynomial_2 K r i ^ (G - 1 - j) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K).totalDegree ≤ 2 * G := by
  have h1 := totalDegree_mul (X (IntegralLieBracketBasis.s, i) : MvPolynomial (IntegralLieBracketBasis r × Fin d) K)
    (X (IntegralLieBracketBasis.m, i) ^ j * idempotent_coordinate_polynomial_2 K r i ^ (G - 1 - j))
  have h2 := totalDegree_mul (X (IntegralLieBracketBasis.m, i) ^ j : MvPolynomial (IntegralLieBracketBasis r × Fin d) K) (idempotent_coordinate_polynomial_2 K r i ^ (G - 1 - j))
  have h3 := totalDegree_pow (idempotent_coordinate_polynomial_2 K r i) (G - 1 - j)
  have h4 := Nat.mul_le_mul_left (G - 1 - j) (quadratic_coordinate_degree_le_two K r i)
  simp only [totalDegree_X, totalDegree_X_pow] at h1 h2
  constructor <;> omega

theorem auxiliary_power_degree_le_twice_exponent (G : ℕ) : (idempotent_coordinate_polynomial K r i G).totalDegree ≤ 2 * G :=
  total_degree_sum_le _ _ _ fun j hj => (exists_complementary_exponent K r i G j (Finset.mem_range.mp hj)).2

theorem variable_mul_auxiliary_degree_bound (G : ℕ) : (X (IntegralLieBracketBasis.s, i) * idempotent_coordinate_polynomial K r i G).totalDegree ≤ 2 * G := by
  unfold idempotent_coordinate_polynomial
  rw [Finset.mul_sum]
  exact total_degree_sum_le _ _ _ fun j hj => (exists_complementary_exponent K r i G j (Finset.mem_range.mp hj)).1.trans (by omega)

end h_arg_10648

section h_arg_13766
variable {K : Type} [Field K] {d r : ℕ}

theorem coordinate_relation_eq_difference_of_sum (i : Fin d) :
    polynomial_weight_submodule K d r 4 i = X (IntegralLieBracketBasis.c, i) - (X (IntegralLieBracketBasis.a, i) + X (IntegralLieBracketBasis.b, i)) := by
  have : rel r 4 = X IntegralLieBracketBasis.c - (X IntegralLieBracketBasis.a + X IntegralLieBracketBasis.b) := rfl
  simp [polynomial_weight_submodule, this]

theorem bilinear_coordinate_relation (i : Fin d) :
    polynomial_weight_submodule K d r 5 i = X (IntegralLieBracketBasis.m, i) - (X (IntegralLieBracketBasis.s, i) * X (IntegralLieBracketBasis.b, i) + X (IntegralLieBracketBasis.t, i) * X (IntegralLieBracketBasis.a, i)) := by
  have : rel r 5 = X IntegralLieBracketBasis.m - (X IntegralLieBracketBasis.s * X IntegralLieBracketBasis.b + X IntegralLieBracketBasis.t * X IntegralLieBracketBasis.a) := rfl
  simp [polynomial_weight_submodule, this]

theorem coordinate_power_identity (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (Q₁ Q₂ : MvPolynomial (IntegralLieBracketBasis r × Fin d) K)
    (hsum : enlarged_index_coordinate_polynomial K d r h i * Q₁ + X (IntegralLieBracketBasis.c, i) ^ G * Q₂ = X (IntegralLieBracketBasis.c, i) ^ δ * idempotent_coordinate_polynomial_2 K r i ^ G) :
    X (IntegralLieBracketBasis.c, i) ^ δ * X (IntegralLieBracketBasis.m, i) ^ G = enlarged_index_coordinate_polynomial K d r h i * Q₁ + X (IntegralLieBracketBasis.c, i) ^ G * Q₂ +
      polynomial_weight_submodule K d r 4 i * (-(X (IntegralLieBracketBasis.c, i) ^ δ * (X (IntegralLieBracketBasis.s, i) * idempotent_coordinate_polynomial K r i G))) +
      polynomial_weight_submodule K d r 5 i * (X (IntegralLieBracketBasis.c, i) ^ δ * idempotent_coordinate_polynomial K r i G) := by
  have hg : idempotent_coordinate_polynomial K r i G * (X (IntegralLieBracketBasis.m, i) - idempotent_coordinate_polynomial_2 K r i) = X (IntegralLieBracketBasis.m, i) ^ G - idempotent_coordinate_polynomial_2 K r i ^ G :=
    geom_sum₂_mul _ _ _
  rw [coordinate_relation_eq_difference_of_sum, bilinear_coordinate_relation]
  unfold idempotent_coordinate_polynomial_2 at hsum hg
  linear_combination (-1 : MvPolynomial (IntegralLieBracketBasis r × Fin d) K) * hsum - X (IntegralLieBracketBasis.c, i) ^ δ * hg

theorem exists_bounded_coordinate_combination (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (IntegralLieBracketBasis r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      enlarged_index_coordinate_polynomial K d r h i * Q₁ + X (IntegralLieBracketBasis.c, i) ^ G * Q₂ = X (IntegralLieBracketBasis.c, i) ^ δ * idempotent_coordinate_polynomial_2 K r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * (X 1 - X 0) ^ (G - k)) = bivariate_sub_first_from_second h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul
          (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := exists_homogeneous_pair_1 (binary_form_lift_ne_zero h0) (homogeneous_binary_form_lift hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), idempotent_coordinate_polynomial_1 K r i G k * rename (idempotent_index_pair r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), idempotent_coordinate_polynomial_1 K r i G k * rename (idempotent_index_pair r i) (q₂ k), ?_, ?_, ?_⟩
  · refine total_degree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (auxiliary_total_degree_le_2 K r i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_homogeneous_1 (h₁ k)))).trans (by omega))
  · refine total_degree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (auxiliary_total_degree_le_2 K r i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_homogeneous_1 (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, idempotent_coordinate_polynomial_2, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have prime_bound_of_valuation_reduction := congrArg (rename (idempotent_index_pair r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pair_eq_code_of_equality : idempotent_index_pair r i 0 = (IntegralLieBracketBasis.a, i) := rfl
    have f1 : idempotent_index_pair r i 1 = (IntegralLieBracketBasis.c, i) := rfl
    simp only [map_mul, map_add, map_pow, map_sub, rename_X, rename_lift_eq_indexed_coordinate, pair_eq_code_of_equality, f1] at prime_bound_of_valuation_reduction
    unfold idempotent_coordinate_polynomial_1
    simp only [mul_pow]
    linear_combination (-(X (IntegralLieBracketBasis.t, i) ^ k * X (IntegralLieBracketBasis.s, i) ^ (G - k) *
      (G.choose k : MvPolynomial (IntegralLieBracketBasis r × Fin d) K))) * prime_bound_of_valuation_reduction

theorem constant_degree_atlas : polynomial_factorization_condition := by
  intro K _ d r h δ G i h0 hh
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := exists_bounded_coordinate_combination (r := r) h δ G i h0 hh
  refine ⟨Q₁, Q₂, -(X (IntegralLieBracketBasis.c, i) ^ δ * (X (IntegralLieBracketBasis.s, i) * idempotent_coordinate_polynomial K r i G)), X (IntegralLieBracketBasis.c, i) ^ δ * idempotent_coordinate_polynomial K r i G,
    hQ₁, hQ₂.trans (by omega), ?_, ?_, coordinate_power_identity h δ G i Q₁ Q₂ hsum⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (IntegralLieBracketBasis.c, i) ^ δ : MvPolynomial (IntegralLieBracketBasis r × Fin d) K) (X (IntegralLieBracketBasis.s, i) * idempotent_coordinate_polynomial K r i G)
    have := variable_mul_auxiliary_degree_bound K r i G
    simp only [totalDegree_X_pow] at *
    omega
  · have := totalDegree_mul (X (IntegralLieBracketBasis.c, i) ^ δ : MvPolynomial (IntegralLieBracketBasis r × Fin d) K) (idempotent_coordinate_polynomial K r i G)
    have := auxiliary_power_degree_le_twice_exponent K r i G
    simp only [totalDegree_X_pow] at *
    omega

end h_arg_13766

end w_arith.A
