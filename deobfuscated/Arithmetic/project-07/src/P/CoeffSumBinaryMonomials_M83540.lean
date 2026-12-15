module
public import P.Value_M15303
public import P.MinpolyNatDegreeLeOfSize_M73279

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin
open Polynomial

namespace dedekind_uniform_bound_2

variable {k : Type} [Field k] [CharZero k]

theorem coeff_sum_binary_monomials {R : Type} [Semiring R] (f : ℕ → R) (d : ℕ) (hf : ∀ j, d < j → f j = 0) (m : ℕ) :
    (∑ j ∈ Finset.range (d + 1), monomial j (f j)).coeff m = f m := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hf m (by simpa [Nat.lt_succ_iff] using h)).symm

def map_coeff_linear_2 (φ : k →ₗ[ℚ] ℚ) (p : k[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), monomial j (φ (p.coeff j))

theorem coeff_map_coeff_linear (φ : k →ₗ[ℚ] ℚ) (p : k[X]) (j : ℕ) : (map_coeff_linear_2 φ p).coeff j = φ (p.coeff j) :=
  coeff_sum_binary_monomials _ _ (fun j hj => by rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]) j

def apply_linear_form_to_coefficients (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : ℚ[X][X] :=
  ∑ i ∈ Finset.range (H.natDegree + 1), monomial i (map_coeff_linear_2 φ (H.coeff i))

theorem coeff_coeff_linear_map (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i j : ℕ) :
    ((apply_linear_form_to_coefficients φ H).coeff i).coeff j = φ ((H.coeff i).coeff j) := by
  rw [apply_linear_form_to_coefficients, coeff_sum_binary_monomials, coeff_map_coeff_linear]
  intro i hi
  ext j
  rw [coeff_map_coeff_linear, coeff_eq_zero_of_natDegree_lt hi]
  simp

theorem eval_eval_eq_double_sum {R : Type} [CommRing R] (p : R[X][X]) (x y : R) {N M : ℕ} (hN : p.natDegree < N)
    (hM : ∀ i, (p.coeff i).natDegree < M) :
    p.evalEval x y = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, (p.coeff i).coeff j * x ^ j * y ^ i := by
  rw [evalEval, eval_eq_sum_range' hN]
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum_range' (hM i), Finset.sum_mul]

theorem projected_degree_le (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : (apply_linear_form_to_coefficients φ H).natDegree ≤ H.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    ext j
    rw [coeff_coeff_linear_map, coeff_eq_zero_of_natDegree_lt hi]
    simp

theorem projected_coeff_degree_le (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i : ℕ) :
    ((apply_linear_form_to_coefficients φ H).coeff i).natDegree ≤ (H.coeff i).natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [coeff_coeff_linear_map, coeff_eq_zero_of_natDegree_lt hj, map_zero]

theorem eval_eval_commutes_linear_map (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) {n : ℕ} (hn : ∀ i, (H.coeff i).natDegree ≤ n)
    (a b : ℚ) : (apply_linear_form_to_coefficients φ H).evalEval a b = φ (H.evalEval (a : k) (b : k)) := by
  rw [eval_eval_eq_double_sum H _ _ (N := H.natDegree + 1) (M := n + 1) (Nat.lt_succ_self _)
      (fun i => Nat.lt_succ_of_le (hn i)),
    eval_eval_eq_double_sum (apply_linear_form_to_coefficients φ H) a b (N := H.natDegree + 1) (M := n + 1)
      (Nat.lt_succ_of_le (projected_degree_le φ H))
      (fun i => Nat.lt_succ_of_le ((projected_coeff_degree_le φ H i).trans (hn i)))]
  simp only [map_sum, coeff_coeff_linear_map]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (H.coeff i).coeff j * (a : k) ^ j * (b : k) ^ i = (a ^ j * b ^ i) • (H.coeff i).coeff j := by
    rw [Rat.smul_def]
    push_cast
    ring
  rw [h, map_smul, smul_eq_mul]
  ring

theorem polynomial_bounds_of_coeff_degrees {Q : ℚ[X][X]} {n : ℕ} (hQ : Q.natDegree ≤ n) (hc : ∀ i, (Q.coeff i).natDegree ≤ n) :
    w_arith.PolynomialMeasure_10.FixedPairDecomposition.bivariate_order_condition Q (2 * n) := by
  intro i j hij
  by_cases hi : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hi)]
    simp
  · exact coeff_eq_zero_of_natDegree_lt (by have := hc i; omega)

end dedekind_uniform_bound_2

open dedekind_uniform_bound_2 in
theorem uniform_dedekind_estimate : dedekind_uniform_bound_2 := by
  intro k _ _ n P H _ hP h_mem_1963 hH h_le_6846 h_le_6175
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := apply_linear_form_to_coefficients φ H with h_loc_7129
  have hne_106 : G ≠ 0 := fun h => hφ (by rw [← coeff_coeff_linear_map, ← h_loc_7129, h]; simp)
  have h_le_8386 : G.natDegree ≤ H.natDegree := projected_degree_le φ H
  have hco_100 : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (projected_coeff_degree_le φ H i).trans (h_le_6175 i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h hne_106
    omega
  have key := w_arith.PolynomialMeasure_10.FixedPairDecomposition.polynomial_matrix_condition_holds_1 (2 * n) P G hP hdvd (polynomial_bounds_of_coeff_degrees h_mem_1963.1 h_mem_1963.2)
    (polynomial_bounds_of_coeff_degrees (by have := h_mem_1963.1; omega) hco_100)
  let f : (Fin 2 → ℤ) → ℚ × ℚ := fun z => ((z 0 : ℚ), (z 1 : ℚ))
  have hinj : Set.InjOn f {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0} :=
    fun z _ w _ h => by
      simp only [f, Prod.mk.injEq, Int.cast_inj] at h
      funext a
      fin_cases a
      exacts [h.1, h.2]
  rw [← hinj.encard_image]
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro _ ⟨z, ⟨coordinate_height_bound_one, hz2⟩, rfl⟩
    refine ⟨coordinate_height_bound_one, ?_⟩
    simp only [f, h_loc_7129, eval_eval_commutes_linear_map φ H h_le_6175, Rat.cast_intCast, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end Corollaries_1.PolynomialAdjoin
