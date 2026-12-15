module
public import P.WeightedRingFiltration_M32676
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1

open Polynomial

variable {k : Type} [Field k]

private def coefficient_functional (b : ℕ → k) : k[X] →ₗ[k] k := Polynomial.lsum fun n => b n • LinearMap.id

private theorem moment_functional_const_mul_pow (b : ℕ → k) (c : k) (n : ℕ) :
    coefficient_functional b (C c * X ^ n) = c * b n := by
  rw [C_mul_X_pow_eq_monomial]
  simp [coefficient_functional, mul_comm]

private theorem moment_functional_pow (b : ℕ → k) (n : ℕ) : coefficient_functional b (X ^ n) = b n := by
  simpa using moment_functional_const_mul_pow b 1 n

private def sequence_matrix (b : ℕ → k) (D : ℕ) : Matrix (Fin D) (Fin D) k :=
  Matrix.of fun i j => b (i + j)

private def polynomial_of_vector {D : ℕ} (v : Fin D → k) : k[X] := ∑ i : Fin D, C (v i) * X ^ (i : ℕ)

private theorem degree_lt_vector_length {D : ℕ} (v : Fin D → k) : (polynomial_of_vector v).degree < D :=
  degree_sum_fin_lt v

private theorem coeff_polynomial_of_vector_1 {D : ℕ} (v : Fin D → k) (i : Fin D) :
    (polynomial_of_vector v).coeff i = v i := by
  classical
  simp only [polynomial_of_vector, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h.symm) hj
  · simp

private theorem polynomial_of_coeff_vector {m : ℕ} {r : k[X]} (hr : r.degree < m) :
    polynomial_of_vector (fun i : Fin m => r.coeff i) = r := by
  ext n
  by_cases hn : n < m
  · exact coeff_polynomial_of_vector_1 (fun i : Fin m => r.coeff i) ⟨n, hn⟩
  · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast not_lt.mp hn))]
    exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (degree_lt_vector_length _) (by exact_mod_cast not_lt.mp hn))

private theorem moment_matrix_mul_vec (b : ℕ → k) {D : ℕ} (v : Fin D → k) (j : Fin D) :
    (sequence_matrix b D).mulVec v j = coefficient_functional b (polynomial_of_vector v * X ^ (j : ℕ)) := by
  simp only [Matrix.mulVec, dotProduct, sequence_matrix, Matrix.of_apply, polynomial_of_vector, Finset.sum_mul,
    map_sum, mul_assoc, ← pow_add, moment_functional_const_mul_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, add_comm]

private theorem exists_moment_annihilator {b : ℕ → k} {D : ℕ} (h : (sequence_matrix b D).det = 0) :
    ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, coefficient_functional b (v * X ^ j) = 0 := by
  classical
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨polynomial_of_vector w, fun h0 => hw0 ?_, degree_lt_vector_length w, fun j hj => ?_⟩
  · funext i
    simpa [coeff_polynomial_of_vector_1] using congrArg (fun p => p.coeff i) h0
  · have := congrFun hw ⟨j, hj⟩
    rwa [moment_matrix_mul_vec] at this

private theorem jacobian_kernel_constraint {b : ℕ → k} {m : ℕ} (h : (sequence_matrix b m).det ≠ 0)
    {r : k[X]} (hr : r.degree < m) (hz : ∀ j < m, coefficient_functional b (r * X ^ j) = 0) : r = 0 := by
  classical
  by_contra hr0
  refine h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i : Fin m => r.coeff i, fun h0 => hr0 ?_, ?_⟩)
  · rw [← polynomial_of_coeff_vector hr, h0]
    simp [polynomial_of_vector]
  · funext j
    rw [moment_matrix_mul_vec, polynomial_of_coeff_vector hr]
    exact hz j j.2

private theorem residue_specialization_of_core {b : ℕ → k} {m : ℕ} (h : (sequence_matrix b m).det ≠ 0) :
    ∃ g : k[X], g.Monic ∧ g.natDegree = m ∧ ∀ j < m, coefficient_functional b (g * X ^ j) = 0 := by
  classical
  set H := sequence_matrix b m
  set w : Fin m → k := fun j => -b (m + j)
  have hc : H.mulVec (H⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  refine ⟨X ^ m + polynomial_of_vector (H⁻¹.mulVec w), monic_X_pow_add (degree_lt_vector_length _), ?_,
    fun j hj => ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_lt_vector_length _),
      natDegree_X_pow]
  · have := congrFun hc ⟨j, hj⟩
    rw [moment_matrix_mul_vec] at this
    rw [add_mul, map_add, this, ← pow_add, moment_functional_pow]
    simp [w]

private theorem linear_system_of_det_ne_zero (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n ≤ h.natDegree, ψ (X ^ n) = 0) : ψ h = 0 := by
  rw [as_sum_range_C_mul_X_pow h, map_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [C_mul', map_smul, hψ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), smul_zero]

private theorem linear_map_eq_leading_term (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n < h.natDegree, ψ (X ^ n) = 0) :
    ψ h = h.leadingCoeff * ψ (X ^ h.natDegree) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow h]
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, C_mul', map_smul, smul_eq_mul]
  · rfl
  · intro n hn
    rw [C_mul', map_smul, hψ n (Finset.mem_range.mp hn), smul_zero]

private theorem moment_relation_of_annihilators {b : ℕ → k} {m N : ℕ} {g : k[X]} (hg : g.Monic)
    (hgm : g.natDegree = m)
    (hm : ∀ r : k[X], r.degree < m → (∀ j < m, coefficient_functional b (r * X ^ j) = 0) → r = 0)
    (h_loc_13305 : ∀ D, m < D → D ≤ N →
      ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, coefficient_functional b (v * X ^ j) = 0)
    (hei_109 : ∀ j < m, coefficient_functional b (g * X ^ j) = 0) : ∀ j < N, coefficient_functional b (g * X ^ j) = 0 := by
  classical
  by_contra hne'
  have eva_108 : ∃ j, j < N ∧ coefficient_functional b (g * X ^ j) ≠ 0 := by
    push Not at hne'
    exact hne'
  set p := Nat.find eva_108
  have h_loc_6042 : p < N := (Nat.find_spec eva_108).1
  have hp : coefficient_functional b (g * X ^ p) ≠ 0 := (Nat.find_spec eva_108).2
  have hbelow : ∀ n < p, coefficient_functional b (g * X ^ n) = 0 := fun n hn => by
    have := Nat.find_min eva_108 hn
    push Not at this
    exact this (by omega)
  have hmp : m ≤ p := by
    by_contra hlt
    exact hp (hei_109 p (not_le.mp hlt))
  obtain ⟨v, height_cons_one_le_sum, h_loc_22464, wed_100⟩ := h_loc_13305 (p + 1) (by omega) (by omega)
  set ψ : k[X] →ₗ[k] k := (coefficient_functional b).comp (LinearMap.mulLeft k g)
  have hψ : ∀ h, ψ h = coefficient_functional b (g * h) := fun h => rfl
  have h_loc_18362 : ∀ n < p, ψ (X ^ n) = 0 := fun n hn => by rw [hψ]; exact hbelow n hn
  have h_le_4416 : v.natDegree ≤ p :=
    Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt height_cons_one_le_sum).mpr (by exact_mod_cast h_loc_22464))
  have h_loc_21179 : v %ₘ g + g * (v /ₘ g) = v := modByMonic_add_div v g
  have hq : (v /ₘ g).natDegree ≤ p - m := by
    rw [natDegree_divByMonic v hg, hgm]
    omega
  have hr : v %ₘ g = 0 := by
    refine hm _ ?_ fun j hj => ?_
    · have := degree_modByMonic_lt v hg
      rwa [degree_eq_natDegree hg.ne_zero, hgm] at this
    · have h1 := wed_100 j (by omega)
      have h2 : ψ (v /ₘ g * X ^ j) = 0 := by
        refine linear_system_of_det_ne_zero ψ _ fun n hn => h_loc_18362 n ?_
        have := (natDegree_mul_le (p := v /ₘ g) (q := X ^ j)).trans
          (add_le_add hq (natDegree_X_pow_le j))
        omega
      rw [hψ] at h2
      rw [← h_loc_21179, add_mul, map_add, mul_assoc, h2, add_zero] at h1
      exact h1
  have tan_101 : v /ₘ g ≠ 0 := by
    intro h0
    apply height_cons_one_le_sum
    rw [← h_loc_21179, hr, h0, mul_zero, add_zero]
  set s := (v /ₘ g).natDegree
  have exists_weighted_homogeneous_monic_relation : (v /ₘ g * X ^ (p - s)).natDegree = p := by
    rw [natDegree_mul_X_pow (p - s) tan_101]
    omega
  have h1 := wed_100 (p - s) (by omega)
  rw [← h_loc_21179, hr, zero_add, mul_assoc, ← hψ,
    linear_map_eq_leading_term ψ _ fun n hn => h_loc_18362 n (exists_weighted_homogeneous_monic_relation ▸ hn), exists_weighted_homogeneous_monic_relation, leadingCoeff_mul_X_pow, hψ] at h1
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr tan_101) hp h1

private theorem moment_functional_mul_pow (b : ℕ → k) (g : k[X]) (j : ℕ) :
    coefficient_functional b (g * X ^ j) = ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * b (i + j) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow g]
  simp only [Finset.sum_mul, map_sum, mul_assoc, ← pow_add, moment_functional_const_mul_pow]

private theorem coeff_mul_series_eq_moment (b : ℕ → k) (g : k[X]) (j : ℕ) :
    PowerSeries.coeff (g.natDegree + j) ((g.reverse : PowerSeries k) * PowerSeries.mk b) =
      coefficient_functional b (g * X ^ j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, moment_functional_mul_pow]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  rw [← Finset.sum_subset
    (Finset.range_subset_range.mpr (by omega : g.natDegree + 1 ≤ g.natDegree + j + 1))]
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [coeff_reverse, revAt_le (by omega)]
    congr 2 <;> omega
  · intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reverse_natDegree_le g)
      (by simpa using hi)), zero_mul]

theorem polynomial_matrix_moment_criterion : pade_approximation_of_vanishing_hankel_dets := by
  intro k _ f D₀ D₁ hD dif_105
  classical
  set b : ℕ → k := fun n => PowerSeries.coeff (n + 1) f
  set m := Nat.findGreatest (fun D => (sequence_matrix b D).det ≠ 0) D₀
  have hm : (sequence_matrix b m).det ≠ 0 :=
    Nat.findGreatest_spec (P := fun D => (sequence_matrix b D).det ≠ 0) (Nat.zero_le _) (by simp)
  have h_le_3673 : m ≤ D₀ := Nat.findGreatest_le D₀
  have h_loc_13305 : ∀ D, m < D → D ≤ D₁ → (sequence_matrix b D).det = 0 := fun D hD' h_le_6526 => by
    by_cases h : D ≤ D₀
    · exact not_not.mp (Nat.findGreatest_is_greatest hD' h)
    · exact dif_105 D (by omega) h_le_6526
  obtain ⟨g, hg, hgm, hei_109⟩ := residue_specialization_of_core hm
  have szp_100 := moment_relation_of_annihilators hg hgm (fun r hr hz => jacobian_kernel_constraint hm hr hz)
    (fun D hD' h_le_6526 => exists_moment_annihilator (h_loc_13305 D hD' h_le_6526)) hei_109
  set B := PowerSeries.mk b
  set Q := g.reverse
  have h_le_3407 : Q.natDegree ≤ m := hgm ▸ reverse_natDegree_le g
  have uniform_intermediate_valuation_condition_1 : f = ((C (PowerSeries.coeff 0 f) : k[X]) : PowerSeries k) + PowerSeries.X * B := by
    ext n
    cases n with
    | zero => simp [B]
    | succ n => simp [PowerSeries.coeff_succ_X_mul, B, b]
  set T := PowerSeries.trunc m ((Q : PowerSeries k) * B)
  have hT : T.natDegree < m ∨ T = 0 := by
    by_cases adj_101 : T = 0
    · exact Or.inr adj_101
    · left
      exact (natDegree_lt_iff_degree_lt adj_101).mpr (PowerSeries.degree_trunc_lt _ _)
  generalize PowerSeries.coeff 0 f = c₀ at uniform_intermediate_valuation_condition_1 ⊢
  refine ⟨C c₀ * Q + X * T, Q, ?_, ?_, h_le_3407.trans h_le_3673, ?_⟩
  · rw [coeff_zero_reverse, hg.leadingCoeff]
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (h_le_3407.trans h_le_3673)
    · rcases hT with hT | hT
      · refine (natDegree_mul_le).trans ?_
        have := natDegree_X_le (R := k)
        omega
      · simp [hT]
  · rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have key : (Q : PowerSeries k) * f - ((C c₀ * Q + X * T : k[X]) : PowerSeries k) =
        PowerSeries.X * ((Q : PowerSeries k) * B - (T : PowerSeries k)) := by
      rw [uniform_intermediate_valuation_condition_1]
      push_cast
      ring
    rw [key]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hnm
      · exact sub_self _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hnm)
        rw [← hgm, coeff_mul_series_eq_moment, szp_100 j (by omega), sub_zero]

end Corollaries_1.Curves_1
