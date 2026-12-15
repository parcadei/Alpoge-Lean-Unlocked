module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
namespace PolynomialCoordinates_3
open MvPolynomial

def exists_diagonal_ad_basis (a : ℝ) : BinaryPolynomial_1 :=
  X 0 ^ 2 + C ((minpoly ℚ a).coeff 1) * X 0 * X 1 + C ((minpoly ℚ a).coeff 0) * X 1 ^ 2

theorem degree_fin_pair (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem binary_exponent_ext_of_sum_eq (m n : Fin 2 →₀ ℕ) (h : m 0 + m 1 = n 0 + n 1) (h0 : m 0 = n 0) :
    m = n := by
  ext i
  fin_cases i
  · exact h0
  · simp only [Fin.mk_one, Fin.isValue]
    omega

theorem sum_exponents_of_unit_weight (m : Fin 2 →₀ ℕ) (k : ℕ) (h : wt 1 m = 2 * k) : m 0 + m 1 = 2 * k := by
  simp only [wt, mul_one] at h
  exact_mod_cast h

theorem sum_exponents_le_of_weight_one (m : Fin 2 →₀ ℕ) (k : ℕ) (h : wt 1 m ≤ 2 * k) : m 0 + m 1 ≤ 2 * k := by
  simp only [wt, mul_one] at h
  exact_mod_cast h

def exists_nonzero_integer_specialization : BinaryPolynomial_1 →ₐ[ℚ] Polynomial ℚ := aeval ![Polynomial.X, 1]

theorem restrict_ternary_monomial (m : Fin 2 →₀ ℕ) (r : ℚ) :
    exists_nonzero_integer_specialization (monomial m r) = Polynomial.monomial (m 0) r := by
  rw [exists_nonzero_integer_specialization, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem coeff_sum_binary_monomials (S : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → ℚ) (d : ℕ)
    (hS : ∀ n ∈ S, n 0 + n 1 = d) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = d) :
    (∑ n ∈ S, Polynomial.monomial (n 0) (g n)).coeff (m 0) = if m ∈ S then g m else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h_loc_8925
  · rw [Finset.sum_eq_single_of_mem m h_loc_8925]
    · simp
    · intro n hn eva_108
      split_ifs with h0
      · exact absurd (binary_exponent_ext_of_sum_eq n m (by rw [hS n hn, hm]) h0) eva_108
      · rfl
  · refine Finset.sum_eq_zero fun n hn => ?_
    split_ifs with h0
    · exact absurd (binary_exponent_ext_of_sum_eq n m (by rw [hS n hn, hm]) h0 ▸ hn) h_loc_8925
    · rfl

theorem coeff_eq_sum_option_coeff (G : BinaryPolynomial_1) (d : ℕ) (hG : G.IsHomogeneous d) (m : Fin 2 →₀ ℕ)
    (hm : m 0 + m 1 = d) : (exists_nonzero_integer_specialization G).coeff (m 0) = G.coeff m := by
  conv_lhs => rw [G.as_sum, map_sum]
  simp only [restrict_ternary_monomial]
  rw [coeff_sum_binary_monomials G.support (fun n => G.coeff n) d _ m hm]
  · split_ifs with h
    · rfl
    · exact (notMem_support_iff.mp h).symm
  · intro n hn
    have := hG.degree_eq_sum_deg_support hn
    rw [← Finsupp.degree_apply, degree_fin_pair] at this
    omega

theorem coeff_of_even_total_degree (f : BinaryPolynomial_1) (k : ℕ) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = 2 * k) :
    (divided_difference_bound f 1 (2 * k)).coeff (m 0) = f.coeff m := by
  unfold divided_difference_bound
  rw [coeff_sum_binary_monomials _ _ (2 * k) (fun n hn => sum_exponents_of_unit_weight n k (Finset.mem_filter.mp hn).2)
    m hm]
  split_ifs with h
  · rfl
  · by_contra eva_108
    apply h
    refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr (Ne.symm eva_108), ?_⟩
    simp only [wt, mul_one]
    exact_mod_cast hm

theorem nat_degree_divided_difference_le_twice (f : BinaryPolynomial_1) (k : ℕ) : (divided_difference_bound f 1 (2 * k)).natDegree ≤ 2 * k := by
  unfold divided_difference_bound
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  have := sum_exponents_of_unit_weight n k (Finset.mem_filter.mp hn).2
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem minpoly_pow_dvd_of_le_root_multiplicity (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) (i : ℕ) :
    ∀ Q : Polynomial ℚ, Q ≠ 0 → i ≤ (Q.map (algebraMap ℚ ℝ)).rootMultiplicity a →
      minpoly ℚ a ^ i ∣ Q := by
  have hint : IsIntegral ℚ a := minpoly.ne_zero_iff.mp (by intro h; simp [h] at ha)
  induction i with
  | zero => intro Q _ _; simp
  | succ i ih =>
    intro Q hQ hi
    have scaled_root_bound : Polynomial.aeval a Q = 0 := by
      have hpos : 0 < (Q.map (algebraMap ℚ ℝ)).rootMultiplicity a := by omega
      rw [Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hQ)] at hpos
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hpos
    obtain ⟨Q', rfl⟩ := minpoly.dvd ℚ a scaled_root_bound
    have hQ' : Q' ≠ 0 := right_ne_zero_of_mul hQ
    have hsep : ((minpoly ℚ a).map (algebraMap ℚ ℝ)).Separable :=
      (minpoly.irreducible hint).separable.map
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable hsep a
    rw [Polynomial.map_mul, Polynomial.rootMultiplicity_mul
      (by rw [← Polynomial.map_mul]; exact Polynomial.map_ne_zero hQ)] at hi
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih Q' hQ' (by omega))

theorem eq_const_mul_minpoly_pow (E : Polynomial ℚ) (a : ℝ) (k : ℕ)
    (ha : (minpoly ℚ a).natDegree = 2) (hE : E ≠ 0) (exists_weighted_homogeneous_monic_relation : E.natDegree ≤ 2 * k)
    (hm : (E.map (algebraMap ℚ ℝ)).rootMultiplicity a = k) :
    ∃ c : ℚ, c ≠ 0 ∧ E = Polynomial.C c * minpoly ℚ a ^ k := by
  obtain ⟨Q, rfl⟩ := minpoly_pow_dvd_of_le_root_multiplicity a ha k E hE hm.ge
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hE
  have hp : minpoly ℚ a ^ k ≠ 0 := left_ne_zero_of_mul hE
  rw [Polynomial.natDegree_mul hp hQ, Polynomial.natDegree_pow, ha] at exists_weighted_homogeneous_monic_relation
  have h0 : Q.natDegree = 0 := by omega
  refine ⟨Q.coeff 0, ?_, ?_⟩
  · intro h
    apply hQ
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero]
  · rw [mul_comm, ← Polynomial.eq_C_of_natDegree_eq_zero h0]

theorem specialize_quadratic_minpoly (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) :
    exists_nonzero_integer_specialization (exists_diagonal_ad_basis a) = minpoly ℚ a := by
  have hint : IsIntegral ℚ a := minpoly.ne_zero_iff.mp (by intro h; simp [h] at ha)
  have h_monic_17 : (minpoly ℚ a).Monic := minpoly.monic hint
  conv_rhs => rw [h_monic_17.as_sum, ha]
  simp [exists_diagonal_ad_basis, exists_nonzero_integer_specialization, Finset.sum_range_succ]
  ring

theorem homogeneous_quadratic_minpoly (a : ℝ) : (exists_diagonal_ad_basis a).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow _ _).add ((isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X _ _))).add
    (isHomogeneous_C_mul_X_pow _ _ _)

theorem exists_lower_degree_remainder (f : BinaryPolynomial_1) (k : ℕ) (a : ℝ) (hk : 1 ≤ k) (htop : NonvanishingThetaIndex f 1 (2 * k))
    (ha : (minpoly ℚ a).natDegree = 2) (hm : encard_ge_of_short_vector f 1 (2 * k) a = k) :
    ∃ (c : ℚ) (R : BinaryPolynomial_1), c ≠ 0 ∧ R.totalDegree < 2 * k ∧ f = C c * exists_diagonal_ad_basis a ^ k + R := by
  have h_loc_1940 : divided_difference_bound f 1 (2 * k) ≠ 0 := by
    obtain ⟨m, hm, hw⟩ := htop.2
    intro h
    have := coeff_of_even_total_degree f k m (sum_exponents_of_unit_weight m k hw)
    rw [h, Polynomial.coeff_zero] at this
    exact (mem_support_iff.mp hm) this.symm
  obtain ⟨c, hc, hlo_107⟩ := eq_const_mul_minpoly_pow _ a k ha h_loc_1940 (nat_degree_divided_difference_le_twice f k) hm
  refine ⟨c, f - C c * exists_diagonal_ad_basis a ^ k, hc, ?_, by ring⟩
  have hF : (C c * exists_diagonal_ad_basis a ^ k : BinaryPolynomial_1).IsHomogeneous (2 * k) :=
    ((homogeneous_quadratic_minpoly a).pow k).C_mul c
  have h_loc_10630 : exists_nonzero_integer_specialization (C c * exists_diagonal_ad_basis a ^ k) = divided_difference_bound f 1 (2 * k) := by
    rw [map_mul, map_pow, specialize_quadratic_minpoly a ha, hlo_107]
    simp [exists_nonzero_integer_specialization]
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, (f - C c * exists_diagonal_ad_basis a ^ k).coeff m ≠ 0 → m 0 + m 1 < 2 * k := by
    intro m hm'
    rw [coeff_sub] at hm'
    by_contra hlt
    rcases (not_lt.mp hlt).lt_or_eq with hgt | heq
    · apply hm'
      have h1 : f.coeff m = 0 := by
        by_contra h
        have := sum_exponents_le_of_weight_one m k (htop.1 m (mem_support_iff.mpr h))
        omega
      have h2 : (C c * exists_diagonal_ad_basis a ^ k : BinaryPolynomial_1).coeff m = 0 :=
        hF.coeff_eq_zero (by rw [degree_fin_pair]; omega)
      rw [h1, h2, sub_zero]
    · apply hm'
      rw [← coeff_eq_sum_option_coeff _ (2 * k) hF m heq.symm, h_loc_10630, coeff_of_even_total_degree f k m heq.symm, sub_self]
  rw [totalDegree, Finset.sup_lt_iff (by rw [bot_eq_zero]; omega)]
  intro m hm'
  have := hcoeff m (mem_support_iff.mp hm')
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

end PolynomialCoordinates_3
end w_arith.Deduction_1.BinaryValues_1
