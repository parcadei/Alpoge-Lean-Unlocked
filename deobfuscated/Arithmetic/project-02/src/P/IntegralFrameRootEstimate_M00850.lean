module
public import P.ScalarExtensionTernaryMap_M53012

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R S : Type} [CommRing R] [CommRing S]

private theorem bivariate_coeff_sum_monomials {ι : Type} (s : Finset ι) (e : ι → ℕ × ℕ) (A : ι → R) (i j : ℕ) :
    ((∑ q ∈ s, monomial (e q).2 (monomial (e q).1 (A q)) : R[X][Y]).coeff j).coeff i =
      ∑ q ∈ s, if e q = (i, j) then A q else 0 := by
  rw [finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_monomial]
  by_cases h2 : (e q).2 = j
  · rw [ite_eq_left h2, coeff_monomial]
    by_cases h1 : (e q).1 = i
    · rw [ite_eq_left h1, ite_eq_left (Prod.ext h1 h2)]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (by rw [h])]
  · rw [ite_eq_right h2, coeff_zero, ite_eq_right fun h => h2 (by rw [h])]

private def bounded_degree_index_1 {d i j : ℕ} (h : i + j ≤ d) : degree_polynomial_data d :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩

private theorem coeff_coeff_of_triangle {d : ℕ} (A : degree_polynomial_data d → R) (i j : ℕ) :
    ((coordinate_reindex_condition A).coeff j).coeff i = if h : i + j ≤ d then A (bounded_degree_index_1 h) else 0 := by
  have := bivariate_coeff_sum_monomials Finset.univ (fun q : degree_polynomial_data d => (q.1.1.val, q.1.2.val)) A i j
  rw [coordinate_reindex_condition, this]
  split_ifs with h
  · rw [Finset.sum_eq_single (bounded_degree_index_1 h)]
    · simp [bounded_degree_index_1]
    · intro q _ hq
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact hq (Subtype.ext (Prod.ext (Fin.ext he.1) (Fin.ext he.2)))
    · simp
  · refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    intro he
    simp only [Prod.mk.injEq] at he
    exact h (he.1 ▸ he.2 ▸ q.2)

theorem bivariate_coeff_reindex {d : ℕ} (A : degree_polynomial_data d → R) : bivariate_coeff_1 d (coordinate_reindex_condition A) = A := by
  funext q
  rw [bivariate_coeff_1, coeff_coeff_of_triangle, dite_eq_left q.2]
  rfl

theorem coeff_eq_zero_of_total_degree_lt {d : ℕ} (A : degree_polynomial_data d → R) {i j : ℕ} (h : d < i + j) :
    ((coordinate_reindex_condition A).coeff j).coeff i = 0 := by
  rw [coeff_coeff_of_triangle, dite_eq_right (by omega)]

theorem reconstruct_bivariate_coefficients_1 {d : ℕ} {u : R[X][Y]} (hu : ∀ i j : ℕ, (u.coeff j).coeff i ≠ 0 → i + j ≤ d) :
    coordinate_reindex_condition (bivariate_coeff_1 d u) = u := by
  ext j i
  rw [coeff_coeff_of_triangle]
  split_ifs with h
  · rfl
  · by_contra eva_108
    exact h (hu i j (Ne.symm eva_108))

theorem reconstruct_coefficients_map (f : R →+* S) {d : ℕ} (A : degree_polynomial_data d → R) :
    coordinate_reindex_condition (fun q => f (A q)) = (coordinate_reindex_condition A).map (mapRingHom f) := by
  simp only [coordinate_reindex_condition, Polynomial.map_sum, Polynomial.map_monomial, coe_mapRingHom]

theorem coordinate_polynomial_eq_sum {d : ℕ} (A : degree_polynomial_data d → R) :
    coordinate_reindex_condition A = ∑ q : degree_polynomial_data d, A q • (monomial q.1.2.val (monomial q.1.1.val 1) : R[X][Y]) := by
  simp only [coordinate_reindex_condition, smul_monomial, smul_eq_mul, mul_one]

theorem bivariate_coeff_map (f : R →+* S) (d : ℕ) (u : R[X][Y]) (q : degree_polynomial_data d) :
    bivariate_coeff_1 d (u.map (mapRingHom f)) q = f (bivariate_coeff_1 d u q) := by
  simp only [bivariate_coeff_1, coeff_map, coe_mapRingHom]

private theorem degree_truncated_coordinates_lt {n : ℕ} (A : degree_polynomial_data n → R) :
    (coordinate_reindex_condition fun q => if q.1.2.val < n then A q else 0).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  ext i
  rw [coeff_coeff_of_triangle, coeff_zero]
  split_ifs with h h'
  · exact absurd h' (by simp [bounded_degree_index_1]; omega)
  · rfl
  · rfl

theorem monic_bivariate_reconstruction {n : ℕ} (A : degree_polynomial_data n → R) : (polynomial_bound_reindex A).Monic := by
  nontriviality R
  refine (monic_X_pow n).add_of_left ?_
  rw [degree_X_pow]
  exact degree_truncated_coordinates_lt A

theorem nat_degree_bivariate_reconstruction [Nontrivial R] {n : ℕ} (A : degree_polynomial_data n → R) :
    (polynomial_bound_reindex A).natDegree = n := by
  rw [polynomial_bound_reindex, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_truncated_coordinates_lt A

theorem coeff_coeff_eq_zero_of_lt_add {n : ℕ} (A : degree_polynomial_data n → R) {i j : ℕ} (h : n < i + j) :
    ((polynomial_bound_reindex A).coeff j).coeff i = 0 := by
  rw [polynomial_bound_reindex, coeff_add, coeff_add, coeff_eq_zero_of_total_degree_lt _ h, add_zero, coeff_X_pow]
  split_ifs with hj
  · rw [coeff_one, ite_eq_right (by omega)]
  · rw [coeff_zero]

theorem coordinate_polynomial_map (f : R →+* S) {n : ℕ} (A : degree_polynomial_data n → R) :
    polynomial_bound_reindex (fun q => f (A q)) = (polynomial_bound_reindex A).map (mapRingHom f) := by
  rw [polynomial_bound_reindex, polynomial_bound_reindex, Polynomial.map_add, Polynomial.map_pow, map_X, ← reconstruct_coefficients_map]
  congr 2
  funext q
  split_ifs <;> simp

theorem reconstruct_bivariate_coeff {n : ℕ} {G : R[X][Y]} (hm : G.coeff n = 1)
    (hG : ∀ i j : ℕ, (G.coeff j).coeff i ≠ 0 → i + j ≤ n) : polynomial_bound_reindex (bivariate_coeff_1 n G) = G := by
  ext j i
  rw [polynomial_bound_reindex, coeff_add, coeff_add, coeff_coeff_of_triangle, coeff_X_pow]
  by_cases hj : j = n
  · subst hj
    rw [ite_eq_left rfl, hm]
    split_ifs with h h'
    · exact absurd h' (by simp [bounded_degree_index_1])
    all_goals rw [add_zero]
  · rw [ite_eq_right hj, coeff_zero, zero_add]
    split_ifs with h h'
    · rfl
    · exact absurd (by simp only [bounded_degree_index_1]; omega) h'
    · by_contra eva_108
      exact h (hG i j (Ne.symm eva_108))

theorem coefficient_family_condition.map {α : Type} [DecidableEq α] {d : ℕ} {L : α → degree_polynomial_data d → R} {v : α → R[X][Y]}
    (h : coefficient_family_condition L v) (f : R →+* S) : coefficient_family_condition (fun a q => f (L a q)) fun a => (v a).map (mapRingHom f) := by
  intro a b
  simp only [bivariate_coeff_map, ← map_mul, ← map_sum, h a b]
  split_ifs <;> simp

private theorem bivariate_coeff_sum_smul {α : Type} [Fintype α] {d : ℕ} (c : α → R) (v : α → R[X][Y])
    (q : degree_polynomial_data d) : bivariate_coeff_1 d (∑ a, c a • v a) q = ∑ a, c a * bivariate_coeff_1 d (v a) q := by
  simp only [bivariate_coeff_1, finsetSum_coeff, coeff_smul, smul_eq_mul]

theorem coefficient_family_condition.integral_frame_root_estimate {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → degree_polynomial_data d → R}
    {v : α → R[X][Y]} (h : coefficient_family_condition L v) {c : α → R} (hc : ∑ a, c a • v a = 0) : c = 0 := by
  funext a
  have key : ∑ q, L a q * bivariate_coeff_1 d (∑ b, c b • v b) q = c a := by
    simp only [bivariate_coeff_sum_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (L a _), ← Finset.mul_sum, h a, mul_ite, mul_one, mul_zero]
    simp
  rw [← key, hc]
  simp [bivariate_coeff_1]

theorem coefficient_family_condition.coeff_eq_zero_of_dvd_sum {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → degree_polynomial_data d → R}
    {G : R[X][Y]} (hG : G.Monic) {v : α → R[X][Y]} (h : coefficient_family_condition L fun a => v a %ₘ G) {c : α → R}
    (hc : G ∣ ∑ a, c a • v a) : c = 0 := by
  refine h.integral_frame_root_estimate ?_
  have orbit_height : ∀ a, c a • v a %ₘ G = c a • (v a %ₘ G) := fun a => by
    rw [← algebraMap_smul R[X] (c a) (v a), smul_modByMonic, algebraMap_smul]
  rw [← (modByMonic_eq_zero_iff_dvd hG).2 hc, ← modByMonicHom_apply, map_sum]
  simp only [modByMonicHom_apply, orbit_height]

theorem exists_indexed_bivariate_expansion {n : ℕ} {u : R[X][Y]} (hY : u.natDegree + 2 ≤ n)
    (hX : ∀ j, (u.coeff j).natDegree ≤ n) : ∃ c : Fin (n + 1) × Fin (n - 1) → R, u = ∑ a, c a • indexed_bivariate_polynomial R n a := by
  refine ⟨fun a => (u.coeff a.2.val).coeff a.1.val, ?_⟩
  simp only [indexed_bivariate_polynomial, smul_monomial, smul_eq_mul, mul_one]
  ext j i
  rw [bivariate_coeff_sum_monomials Finset.univ (fun a : Fin (n + 1) × Fin (n - 1) => (a.1.val, a.2.val))]
  by_cases h : i ≤ n ∧ j < n - 1
  · rw [Finset.sum_eq_single (⟨i, by omega⟩, ⟨j, h.2⟩)]
    · rw [ite_eq_left rfl]
    · intro a _ ha
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact ha (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
    · simp
  · rw [Finset.sum_eq_zero]
    · rcases not_and_or.1 h with hi | hj
      · exact coeff_eq_zero_of_natDegree_lt (by have := hX j; omega)
      · simp [coeff_eq_zero_of_natDegree_lt (show u.natDegree < j by omega)]
    · intro a _
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact h ⟨he.1 ▸ by omega, he.2 ▸ a.2.2⟩

end w_arith.scalar_extension_condition_1
