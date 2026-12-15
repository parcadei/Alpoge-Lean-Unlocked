module
public import P.IsDedekindBound_M41487

public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open MvPolynomial w_arith.V.EffectiveForm_1

private def scaled_rational_integer (n : ℕ) (q : ℚ) : ℤ := q.num * (n / q.den : ℕ)

private theorem cast_clear_denominator {n : ℕ} {q : ℚ} (h : q.den ∣ n) :
    (scaled_rational_integer n q : ℚ) = q * n := by
  obtain ⟨k, rfl⟩ := h
  rw [scaled_rational_integer, Nat.mul_div_cancel_left _ q.den_pos]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

private def relation_polynomial_transform (n : ℕ) (Q : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ Q.support, monomial m (scaled_rational_integer n (Q.coeff m))

private theorem coeff_polynomial_transform (n : ℕ) (Q : MvPolynomial (Fin 2) ℚ) (m : Fin 2 →₀ ℕ) :
    (relation_polynomial_transform n Q).coeff m = scaled_rational_integer n (Q.coeff m) := by
  rw [relation_polynomial_transform, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.1 hm]
    simp [scaled_rational_integer]

private theorem map_clear_denominators {n : ℕ} {Q : MvPolynomial (Fin 2) ℚ}
    (h : ∀ m, (Q.coeff m).den ∣ n) :
    map (Int.castRingHom ℚ) (relation_polynomial_transform n Q) = C (n : ℚ) * Q := by
  ext m
  rw [coeff_map, coeff_C_mul, coeff_polynomial_transform, eq_intCast, cast_clear_denominator (h m),
    mul_comm]

private theorem card_support_le_of_homogeneous {g : ℕ} {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q.totalDegree ≤ g) :
    Q.support.card ≤ (g + 1) ^ 2 := by
  have hle {m : Fin 2 →₀ ℕ} (hm : m ∈ Q.support) (i : Fin 2) : m i ≤ g :=
    ((Finsupp.le_degree i m).trans (le_totalDegree hm)).trans hQ
  calc Q.support.card ≤ (Finset.range (g + 1) ×ˢ Finset.range (g + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) ?_
        · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.lt_succ_of_le (hle hm 0), Nat.lt_succ_of_le (hle hm 1)⟩
        · intro m _ m' _ hmm'
          simp only [Prod.mk.injEq] at hmm'
          ext i
          fin_cases i
          exacts [hmm'.1, hmm'.2]
    _ = (g + 1) ^ 2 := by simp [sq]

theorem dedekind_binary_form_condition : dedekind_growth_condition_11 := by
  intro G G' hG g Q hQ exists_weighted_homogeneous_monic_relation hcoeff t ht
  have hden (m : Fin 2 →₀ ℕ) : (Q.coeff m).den ∣ g.factorial :=
    Nat.dvd_factorial (Q.coeff m).den_pos (hcoeff m).2
  have is_unit_of_matrix_base_change := map_clear_denominators hden
  set H := relation_polynomial_transform g.factorial Q
  have hsupp : H.support ⊆ Q.support := fun m hm ↦ by
    rw [mem_support_iff, coeff_polynomial_transform] at hm
    rw [mem_support_iff]
    rintro h0
    simp [h0, scaled_rational_integer] at hm
  have h_loc_18617 (m : Fin 2 →₀ ℕ) : (H.coeff m).natAbs ≤ g * g.factorial := by
    rw [coeff_polynomial_transform, scaled_rational_integer, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hcoeff m).1 (Nat.div_le_self _ _)
  have hsum : ∑ m ∈ H.support, (H.coeff m).natAbs ≤ (g + 1) ^ 2 * (g * g.factorial) :=
    calc ∑ m ∈ H.support, (H.coeff m).natAbs ≤ ∑ m ∈ Q.support, (H.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ ≤ Q.support.card * (g * g.factorial) := Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ h_loc_18617 m
      _ ≤ (g + 1) ^ 2 * (g * g.factorial) := Nat.mul_le_mul_right _ (card_support_le_of_homogeneous exists_weighted_homogeneous_monic_relation)
  have hg₀ : g ≤ G^[0] g := le_rfl
  have hg₁ : g + 1 ≤ G^[1] g := by simpa using hG.1.weight_lt_of_boundary_bound g
  have htwo : 2 ≤ G^[1] g := by
    have := hG.1.add_two_le_majorant_1 g
    rw [Function.iterate_one]
    omega
  have hsq : (g + 1) ^ 2 ≤ G^[2] g := hG.1.pow_le_span_bounded_monomials hg₁ htwo
  have height_bound_prod : g * g.factorial ≤ G^[2] g :=
    hG.1.mat_101 (hG.1.up hg₀ (by norm_num)) (hG.1.factorial_mul_exp_pow_le hg₀)
  have hN : (g + 1) ^ 2 * (g * g.factorial) ≤ G' g := hG.le (hG.1.mat_101 hsq height_bound_prod) (by norm_num)
  refine ⟨H, fun h0 ↦ ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [h0, map_zero, eq_comm, mul_eq_zero, C_eq_zero, Nat.cast_eq_zero] at is_unit_of_matrix_base_change
    exact is_unit_of_matrix_base_change.elim g.factorial_ne_zero hQ
  · refine (mem_restrictTotalDegree (Fin 2) _ H).mp fun m hm ↦ ?_
    exact ((le_totalDegree (hsupp hm)).trans exists_weighted_homogeneous_monic_relation).trans (hG.le hg₀ (by norm_num))
  · exact (hsum.trans hN).trans Nat.lt_two_pow_self.le
  · rw [aeval_def, algebraMap_int_eq, ← eval_map, is_unit_of_matrix_base_change, eval_mul, ht, mul_zero]

end Corollaries_1.NumberFieldPolynomials_4
