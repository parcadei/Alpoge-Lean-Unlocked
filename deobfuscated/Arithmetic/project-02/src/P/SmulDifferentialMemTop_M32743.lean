import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.ElementaryMatrixProduct

open w_arith.PolynomialLinearAlgebra_1.Genus_1

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_mul_at_order_sum (y z : R⸨X⸩) (a b : ℤ) (hy : ∀ m < a, y.coeff m = 0)
    (hz : ∀ m < b, z.coeff m = 0) :
    (∀ m < a + b, (y * z).coeff m = 0) ∧ (y * z).coeff (a + b) = y.coeff a * z.coeff b := by
  have hya : ∀ m, y.coeff m ≠ 0 → a ≤ m := fun m hm => by
    by_contra h; exact hm (hy m (lt_of_not_ge h))
  have hzb : ∀ m, z.coeff m ≠ 0 → b ≤ m := fun m hm => by
    by_contra h; exact hm (hz m (lt_of_not_ge h))
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
    have h1 := hya _ hij.1
    have h2 := hzb _ hij.2.1
    omega
  · rw [HahnSeries.coeff_mul]
    by_cases hab : y.coeff a * z.coeff b = 0
    · rw [hab]
      refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
      have h1 := hya _ hij.1
      have h2 := hzb _ hij.2.1
      have e1 : weighted_polynomial_degree.1 = a := by omega
      have e2 : weighted_polynomial_degree.2 = b := by omega
      rw [e1, e2, hab]
    · rw [Finset.sum_eq_single (a, b)]
      · intro weighted_polynomial_degree hij eva_108
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
        have h1 := hya _ hij.1
        have h2 := hzb _ hij.2.1
        exact absurd (Prod.ext (by omega) (by omega)) eva_108
      · intro hn
        exfalso; apply hn
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support]
        exact ⟨left_ne_zero_of_mul hab, right_ne_zero_of_mul hab, trivial⟩

private theorem laurent_derivative_coeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]


private theorem coeff_eq_zero_below_order {C : FixedPairDecomposition R g} (hE : C.BlockNormalForm) (l : ℕ) {m : ℤ} (hm : m < -(l : ℤ)) :
    (C.f l).coeff m = 0 := by
  have := hE l (m + l) (by omega)
  simpa [FixedPairDecomposition.c] using this

private theorem smul_differential_mem_top {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hg : 0 < g) : C.top ∈ C.card_mul_error_le := by
  have eva_108 : C.card_mul_error_le.Nonempty := Finset.card_pos.mp (by rw [hC.card]; exact hg)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup C.card_mul_error_le eva_108 id
  rw [FixedPairDecomposition.top, he]
  exact hi

private theorem valuation_exponent_le_top {C : FixedPairDecomposition R g} {i : ℕ} (hi : i ∈ C.card_mul_error_le) : i ≤ C.top :=
  Finset.le_sup (f := id) hi

private theorem laurent_derivative_pair_coeff {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hE : C.BlockNormalForm) {h h' : ℕ} (hh : h < 2 * g) :
    (∀ m < (h : ℤ) - h' - C.top, (single (2 * g + 1 : ℤ) 1 * C.f h' *
      LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff m = 0) ∧
    (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
      ((h : ℤ) - h' - C.top) = -(((C.top + 2 * g - h : ℕ) : ℤ) : R) * (C.f h').coeff (-(h' : ℤ)) := by
  set J := C.top + 2 * g - h with blo_104
  have h_loc_7022 : (J : ℤ) = C.top + 2 * g - h := by rw [blo_104]; push_cast [show h ≤ C.top + 2 * g by omega]; ring
  have h_loc_24800 : J ∉ C.card_mul_error_le := fun hmem => by have := valuation_exponent_le_top hmem; omega
  have hs : ∀ m < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
    simp [ne_of_lt hm]
  have hf : ∀ m < -(h' : ℤ), (C.f h').coeff m = 0 := fun m hm => coeff_eq_zero_below_order hE h' hm
  have hd : ∀ m < -(J : ℤ) - 1, (LaurentSeries.derivative R (C.f J)).coeff m = 0 := fun m hm => by
    rw [laurent_derivative_coeff, coeff_eq_zero_below_order hE J (by omega), mul_zero]
  have has_matrix_derivative_at_ratio : (LaurentSeries.derivative R (C.f J)).coeff (-(J : ℤ) - 1) = -((J : ℤ) : R) := by
    rw [laurent_derivative_coeff, show -(J : ℤ) - 1 + 1 = -(J : ℤ) by ring, hC.exists_optimal_coeff_minor J h_loc_24800 J h_loc_24800]
    simp
  obtain ⟨h1, h_loc_21736⟩ := coeff_mul_at_order_sum _ _ _ _ hs hf
  obtain ⟨h2, h2'⟩ := coeff_mul_at_order_sum _ _ _ _ h1 hd
  have he : (2 * g + 1 : ℤ) + -(h' : ℤ) + (-(J : ℤ) - 1) = (h : ℤ) - h' - C.top := by omega
  rw [he] at h2 h2'
  refine ⟨h2, ?_⟩
  rw [h2', h_loc_21736, has_matrix_derivative_at_ratio]
  simp
  ring

private theorem laurent_derivative_pairing {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hE : C.BlockNormalForm) (hg : 0 < g) {h h' : ℕ}
    (hh : h < 2 * g) (hle : h' ≤ h) :
    C.conjugate_dual_list_criterion C.top (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) =
      (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
        (-(C.top : ℤ)) := by
  rw [FixedPairDecomposition.conjugate_dual_list_criterion, sub_eq_self]
  refine (finsum_congr fun l => ?_).trans finsum_zero
  rcases lt_trichotomy l C.top with hl | hl | hl
  · rw [coeff_eq_zero_below_order hE l (by omega), mul_zero]
  · rw [hl, hC.zero _ (smul_differential_mem_top hC hg)]
    simp
  · rw [(laurent_derivative_pair_coeff hC hE hh).1 _ (by omega), zero_mul]

theorem is_unit_section_derivative_matrix {C : FixedPairDecomposition R g} (hg : 0 < g) (h_loc_18716 : IsUnit (small g : R)) (hC : C.theta_value_entry_nonvanishing) (hE : C.BlockNormalForm) :
    IsUnit C.exists_section_derivative_matrix := by
  rw [FixedPairDecomposition.exists_section_derivative_matrix, Matrix.det_of_isUpperTriangular]
  · rw [IsUnit.prod_univ_iff]
    intro i
    rw [Matrix.of_apply, laurent_derivative_pairing hC hE hg i.1.2 le_rfl]
    have h2 := (laurent_derivative_pair_coeff (C := C) (h' := i.1.1) hC hE i.1.2).2
    rw [show (i.1.1 : ℤ) - i.1.1 - C.top = -(C.top : ℤ) by ring] at h2
    rw [h2, hC.exists_optimal_coeff_minor _ i.2 _ i.2]
    simp only [↓reduceIte, mul_one, Int.cast_natCast]
    refine IsUnit.neg (isUnit_of_dvd_unit ?_ h_loc_18716)
    exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
      have := valuation_exponent_le_top (smul_differential_mem_top hC hg); have := hC.range _ (smul_differential_mem_top hC hg)
      calc C.top + 2 * g - i.1.1 ≤ 4 * g + 2 := by omega
        _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))
  · intro i j hij
    change j < i at hij
    rw [Matrix.of_apply, laurent_derivative_pairing hC hE hg i.1.2 (le_of_lt hij)]
    exact (laurent_derivative_pair_coeff hC hE i.1.2).1 _ (by have : (j.1.1 : ℤ) < i.1.1 := (by exact_mod_cast hij); omega)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.ElementaryMatrixProduct
