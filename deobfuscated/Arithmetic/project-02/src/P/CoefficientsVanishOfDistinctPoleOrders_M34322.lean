import P.ResidueBasisLifts_M35447
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.SubfieldAlgebra

open w_arith.IntermediateFieldIndependence_2

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem coefficients_vanish_of_distinct_pole_orders (hL : Bou_101) (P : Place_1 k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m n : ℕ} (hmn : m.Coprime n) (hxm : P.valuation_pow_degree_le_of_total_degree_le x = -m) (h_loc_7254 : P.valuation_pow_degree_le_of_total_degree_le y = -n) (e : ℕ × ℕ → k)
    (he : ∑ p ∈ rank_preserving_evaluation_bound m n, algebraMap k F (e p) * x ^ p.1 * y ^ p.2 = 0) :
    ∀ p ∈ rank_preserving_evaluation_bound m n, e p = 0 := by
  classical
  have hM := hL.intermediate_field_polynomial_condition_holds_6
  have hA := hL.to_add_valuation_1
  have hC := hL.field_algebra_condition
  have hinj : ∀ p ∈ rank_preserving_evaluation_bound m n, ∀ q ∈ rank_preserving_evaluation_bound m n,
      m * p.1 + n * p.2 = m * q.1 + n * q.2 → p = q := by
    intro p hp q hq h
    simp only [rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
    have co_mul_vec_eq_map_of_real_mul_vec : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hmn
    have h' : (m : ℤ) * p.1 + n * p.2 = m * q.1 + n * q.2 := by exact_mod_cast h
    have hd : (m : ℤ) ∣ (n : ℤ) * ((q.2 : ℤ) - p.2) := ⟨(p.1 : ℤ) - q.1, by linear_combination -h'⟩
    have hd' : (m : ℤ) ∣ (q.2 : ℤ) - p.2 := co_mul_vec_eq_map_of_real_mul_vec.dvd_of_dvd_mul_left hd
    obtain ⟨t, ht⟩ := hd'
    have hp2 : p.2 < m := hp.1.2
    have rat_norm_inv_two_le_one : q.2 < m := hq.1.2
    have exc_101 : t = 0 := by
      by_contra exc_101
      rcases lt_or_gt_of_ne exc_101 with hlt | hgt
      · have : (m : ℤ) * t ≤ -(m : ℤ) := by nlinarith
        omega
      · have : (m : ℤ) ≤ (m : ℤ) * t := by nlinarith
        omega
    subst exc_101
    have h2 : q.2 = p.2 := by omega
    have hm : 0 < m := by omega
    have h1 : p.1 = q.1 := by
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_left hm (by omega)
    exact Prod.ext h1 h2.symm
  have h_loc_11950 : ∀ p ∈ rank_preserving_evaluation_bound m n, e p ≠ 0 →
      P.valuation_pow_degree_le_of_total_degree_le (algebraMap k F (e p) * x ^ p.1 * y ^ p.2) = -((m * p.1 + n * p.2 : ℕ) : ℤ) := by
    intro p _ hp
    rw [mul_assoc, P.valuation_mul_constant hM hC hp, hM k F P _ _ (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      P.valuation_exponent_pow hM hx, P.valuation_exponent_pow hM hy, hxm, h_loc_7254]
    push_cast
    ring
  intro p hp
  by_contra eva_108
  have h_loc_22759 : ((rank_preserving_evaluation_bound m n).filter (fun q => e q ≠ 0)).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hp, eva_108⟩⟩
  obtain ⟨p0, h_loc_5100, hmax⟩ :=
    ((rank_preserving_evaluation_bound m n).filter (fun q => e q ≠ 0)).exists_max_image (fun q => m * q.1 + n * q.2) h_loc_22759
  obtain ⟨hp0, h_ne_zero_207⟩ := Finset.mem_filter.mp h_loc_5100
  have h_mem_588 : P.finrank_le_sum_local_contributions (-((m * p0.1 + n * p0.2 : ℕ) : ℤ) + 1)
      (∑ q ∈ (rank_preserving_evaluation_bound m n).erase p0, algebraMap k F (e q) * x ^ q.1 * y ^ q.2) := by
    apply P.local_bound_sum hA
    intro q hq
    obtain ⟨h_arg_2578, hq⟩ := Finset.mem_erase.mp hq
    by_cases tan_101 : e q = 0
    · left
      simp [tan_101]
    · right
      rw [h_loc_11950 q hq tan_101]
      have hle := hmax q (Finset.mem_filter.mpr ⟨hq, tan_101⟩)
      have hne' : m * q.1 + n * q.2 ≠ m * p0.1 + n * p0.2 := fun h => h_arg_2578 (hinj q hq p0 hp0 h)
      have hlt : m * q.1 + n * q.2 < m * p0.1 + n * p0.2 := lt_of_le_of_ne hle hne'
      push_cast at hlt ⊢
      omega
  rw [← Finset.add_sum_erase (rank_preserving_evaluation_bound m n) _ hp0] at he
  have h_loc_3471 := eq_neg_of_add_eq_zero_left he
  have has_independent_restrictions := P.local_bound_neg hM h_mem_588
  rw [← h_loc_3471] at has_independent_restrictions
  have eq_zero_of_rat_mul_integral : algebraMap k F (e p0) * x ^ p0.1 * y ^ p0.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr h_ne_zero_207) (pow_ne_zero _ hx)) (pow_ne_zero _ hy)
  rcases has_independent_restrictions with h | h
  · exact eq_zero_of_rat_mul_integral h
  · rw [h_loc_11950 p0 hp0 h_ne_zero_207] at h
    omega

omit [IsCurveFunctionField k F] in
theorem differentiated_monomial_relation {d : Derivation ℤ k k} {a : Derivation ℤ F F} (hl : CompatibleReductionLift d a) {m n : ℕ}
    {c : ℕ × ℕ → k} {x y : F} (heq : MvPolynomial.aeval ![x, y] (energy_gap_le_perturbed_norm_sq m n c) = 0)
    (hax : a x = 0) (hay : a y = 0) :
    ∑ p ∈ rank_preserving_evaluation_bound m n, algebraMap k F (d (c p)) * x ^ p.1 * y ^ p.2 = 0 := by
  have ten_101 : ∀ z : F, a z = 0 → ∀ r : ℕ, a (z ^ r) = 0 := by
    intro z hz r
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  have h0 : a (MvPolynomial.aeval ![x, y] (energy_gap_le_perturbed_norm_sq m n c)) = 0 := by rw [heq, map_zero]
  simp only [energy_gap_le_perturbed_norm_sq, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C] at h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0
  rw [ten_101 y hay, zero_add] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz, ten_101 x hax, ten_101 y hay, hl]
  simp only [smul_eq_mul]
  ring

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.SubfieldAlgebra
