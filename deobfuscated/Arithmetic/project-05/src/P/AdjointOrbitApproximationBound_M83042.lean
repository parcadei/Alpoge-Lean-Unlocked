module
public import P.FractionalLinearDifference_M62941
public import P.FinitePlaceConditionHolds_M24841
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.NumberTheory.Height.MvPolynomial

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1

variable {K : Type} [Field K]

private theorem reflect_bezout_identity {A B u v : K[X]} {m n : ℕ} (hA : A.natDegree ≤ n)
    (hB : B.natDegree ≤ n) (hu : u.natDegree ≤ m) (wed_100 : v.natDegree ≤ m)
    (h : u * A + v * B = 1) :
    u.reflect m * A.reflect n + v.reflect m * B.reflect n = X ^ (m + n) := by
  rw [← reflect_mul _ _ hu hA, ← reflect_mul _ _ wed_100 hB, ← reflect_add, h, reflect_one]

private theorem coprime_of_bezout_x_pow {a b c d : K[X]} {m : ℕ}
    (h : c * a + d * b = X ^ m) (h0 : a.coeff 0 ≠ 0 ∨ b.coeff 0 ≠ 0) : IsCoprime a b := by
  rcases h0 with ha | hb
  · obtain ⟨s, t, hst⟩ := irreducible_X.coprime_pow_of_not_dvd (a := a) m (by rwa [X_dvd_iff])
    exact ⟨s + t * c, t * d, by linear_combination hst + t * h⟩
  · obtain ⟨s, t, hst⟩ := irreducible_X.coprime_pow_of_not_dvd (a := b) m (by rwa [X_dvd_iff])
    exact ⟨t * c, s + t * d, by linear_combination hst + t * h⟩

private theorem exists_bounded_bezout_coeffs {A B : K[X]} {n : ℕ} (hAB : IsCoprime A B) (hn : 1 ≤ n)
    (hmax : max A.natDegree B.natDegree = n) :
    (∃ r s : K[X], r.natDegree ≤ n - 1 ∧ s.natDegree ≤ n - 1 ∧
      r * A + s * B = X ^ (n - 1 + n)) ∧
      ∃ u v : K[X], u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1 ∧ u * A + v * B = 1 := by
  have h_loc_12193 := Corollaries_1.IntegralPolynomialModules.finite_place_condition_holds_1
  have hA : A.natDegree ≤ n := hmax ▸ le_max_left _ _
  have hB : B.natDegree ≤ n := hmax ▸ le_max_right _ _
  obtain ⟨u, v, huv, hu, wed_100⟩ := h_loc_12193 K A B n hAB hn hmax
  have hlead : A.coeff n ≠ 0 ∨ B.coeff n ≠ 0 := by
    rcases le_total A.natDegree B.natDegree with h | h
    · right
      rw [← show B.natDegree = n by omega, Ne, ← leadingCoeff, leadingCoeff_eq_zero]
      rintro rfl
      simp only [natDegree_zero] at *
      omega
    · left
      rw [← show A.natDegree = n by omega, Ne, ← leadingCoeff, leadingCoeff_eq_zero]
      rintro rfl
      simp only [natDegree_zero] at *
      omega
  have house_zero_2 : A.coeff 0 ≠ 0 ∨ B.coeff 0 ≠ 0 := by
    by_contra! h
    exact not_isUnit_X (hAB.isUnit_of_dvd' (X_dvd_iff.2 h.1) (X_dvd_iff.2 h.2))
  have hcop : IsCoprime (A.reflect n) (B.reflect n) :=
    coprime_of_bezout_x_pow (reflect_bezout_identity hA hB hu wed_100 huv)
      (by simpa [coeff_reflect] using hlead)
  have h_loc_2442 : max (A.reflect n).natDegree (B.reflect n).natDegree = n := by
    refine le_antisymm (max_le ?_ ?_) ?_
    · exact natDegree_reflect_le.trans (by omega)
    · exact natDegree_reflect_le.trans (by omega)
    · rcases house_zero_2 with h | h
      · exact le_max_of_le_left (le_natDegree_of_ne_zero (by simpa [coeff_reflect] using h))
      · exact le_max_of_le_right (le_natDegree_of_ne_zero (by simpa [coeff_reflect] using h))
  obtain ⟨u', v', huv', hu', hv'⟩ := h_loc_12193 K _ _ n hcop hn h_loc_2442
  refine ⟨⟨u'.reflect (n - 1), v'.reflect (n - 1), natDegree_reflect_le.trans (by omega),
    natDegree_reflect_le.trans (by omega), ?_⟩, u, v, hu, wed_100, huv⟩
  simpa using reflect_bezout_identity ((le_max_left _ _).trans h_loc_2442.le)
    ((le_max_right _ _).trans h_loc_2442.le) hu' hv' huv'

section NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem polynomial_index_one (g : ℕ) : polynomial_growth_in_rational_combinations g (1 : F[X]) :=
  ⟨by simp, fun k ↦ by rw [coeff_one]; split_ifs <;> simp⟩

private theorem polynomial_index_x_pow {g m : ℕ} (hm : m ≤ g) : polynomial_growth_in_rational_combinations g (X ^ m : F[X]) :=
  ⟨by simpa using hm, fun k ↦ by rw [coeff_X_pow]; split_ifs <;> simp⟩

open Height in
private theorem adjoint_orbit_approximation_bound_1 (hF : number_field_uniformity_hypothesis) {A B r s u v : F[X]} {n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hrs : r * A + s * B = X ^ (n - 1 + n)) (huv : u * A + v * B = 1)
    (hr : r.natDegree ≤ n - 1) (hs : s.natDegree ≤ n - 1) (hu : u.natDegree ≤ n - 1)
    (wed_100 : v.natDegree ≤ n - 1) (computability_principle_3 : ∀ k, ht (r.coeff k) ≤ b) (qua_113 : ∀ k, ht (s.coeff k) ≤ b)
    (valuation_polynomial_data : ∀ k, ht (u.coeff k) ≤ b) (hvb : ∀ k, ht (v.coeff k) ≤ b) (w : F) :
    n * logHeight ![w, 1] ≤ logHeight ![A.eval w, B.eval w] +
      finrank ℚ F * (Real.log 2 + ((n : ℝ) + 1) ^ 2 * (1 + 4 * b)) := by
  let q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) F := fun a ↦
    ![![r.homogenize (n - 1), s.homogenize (n - 1)],
      ![u.homogenize (n - 1), v.homogenize (n - 1)]] a.1 a.2
  have hq : ∀ a, (q a).IsHomogeneous (n - 1) := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> exact isHomogeneous_homogenize _
  have hhom (P : F[X]) (hP : ∀ k, ht (P.coeff k) ≤ b) (m : Fin 2 →₀ ℕ) :
      ht ((P.homogenize (n - 1)).coeff m) ≤ b := by
    rw [coeff_homogenize]
    split_ifs <;> simp [hb, hP]
  have hcoeff : ∀ a m, ht ((q a).coeff m) ≤ b := by
    rintro ⟨i, j⟩ m
    fin_cases i <;> fin_cases j
    exacts [hhom r computability_principle_3 m, hhom s qua_113 m, hhom u valuation_polynomial_data m, hhom v hvb m]
  have hM := hF F (Fin 2 × Fin 2) q n b hb
    (fun a ↦ (hq a).totalDegree_le.trans (Nat.sub_le n 1)) hcoeff
  have key := logHeight_eval_ge (N := n) hq (fun j ↦ MvPolynomial.C (![A.eval w, B.eval w] j))
    (x := ![w, 1]) fun k ↦ by
      fin_cases k
      · simpa [q, Fin.sum_univ_two, eval_homogenize hr, eval_homogenize hs] using
          congrArg (eval w) hrs
      · simpa [q, Fin.sum_univ_two, eval_homogenize hu, eval_homogenize wed_100] using
          congrArg (eval w) huv
  simp only [MvPolynomial.eval_C] at key
  have exh_100 : Real.log (Nat.card (Fin 2) ^ totalWeight F * max (mulHeightBound q) 1) =
      finrank ℚ F * Real.log 2 + Real.log (max (mulHeightBound q) 1) := by
    rw [Real.log_mul (by simp) (one_pos.trans_le (le_max_right _ _)).ne', Real.log_pow,
      totalWeight_eq_finrank]
    simp
  simp only [Fintype.card_prod, Fintype.card_fin] at hM
  push_cast at hM
  nlinarith

end NumberField

theorem homogenized_height_condition : dedekind_growth_of_lift_and_prime_weight := by
  intro G G' hL hF hC g F _ _ A B hA hB hAB w hw
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hng : max A.natDegree B.natDegree ≤ g := max_le hA.1 hB.1
  obtain ⟨n, hn⟩ : ∃ n, max A.natDegree B.natDegree = n := ⟨_, rfl⟩
  rw [hn] at hng ⊢
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using add_nonneg (ht_nonneg_of_number_field (B.eval w / A.eval w)) (Nat.cast_nonneg (G' g))
  obtain ⟨⟨r₀, s₀, hr₀, hs₀, h_loc_17003⟩, u₀, v₀, h_mem_1062, hv₀, h_arg_3632⟩ := exists_bounded_bezout_coeffs hAB hpos hn
  have hA' := hA.mono (show g ≤ 2 * g + 1 by omega)
  have hB' := hB.mono (show g ≤ 2 * g + 1 by omega)
  obtain ⟨r, s, hr, hs, computability_principle_3, qua_113, hrs⟩ := hC (2 * g + 1) (n - 1) F A B _ (by omega) hA' hB'
    (polynomial_index_x_pow (by omega)) ⟨r₀, s₀, hr₀, hs₀, h_loc_17003⟩
  obtain ⟨u, v, hu, wed_100, valuation_polynomial_data, hvb, huv⟩ := hC (2 * g + 1) (n - 1) F A B 1 (by omega) hA' hB'
    (polynomial_index_one _) ⟨u₀, v₀, h_mem_1062, hv₀, h_arg_3632⟩
  have key := adjoint_orbit_approximation_bound_1 hF (Nat.cast_nonneg (G (2 * g + 1))) hrs huv hr hs hu wed_100
    computability_principle_3.2 qua_113.2 valuation_polynomial_data.2 hvb.2 w
  have log_height_nat_cast_le_finrank_mul : 1 + (g + 1) ^ 2 * (1 + 4 * G (2 * g + 1)) ≤ G' g := by
    have h := hL.1
    have hc {k : ℕ} (hk : 2 ≤ k) : 1000 ≤ G^[k] g := h.up (h.thousand_le_majorant g) hk
    have hg2 : g ≤ G^[2] g := h.le_iterate_of_growth 2 g
    have h2g : 2 * g + 1 ≤ G^[4] g :=
      h.lev_100 (h.mat_101 (by linarith [hc le_rfl]) hg2) (by linarith [hc (k := 3) (by norm_num)])
    have hG : 1 + 4 * G (2 * g + 1) ≤ G^[7] g :=
      h.lev_100 (by linarith [hc (k := 6) (by norm_num)])
        (h.mat_101 (by linarith [hc (k := 5) (by norm_num)]) (h.apply_le_iterate_succ h2g))
    have hsq : (g + 1) ^ 2 ≤ G^[7] g :=
      h.up (h.pow_le_span_bounded_monomials (h.lev_100 hg2 (by linarith [hc le_rfl]))
        (by linarith [hc (k := 3) (by norm_num)])) (by norm_num)
    exact hL.le (h.lev_100 (by linarith [hc (k := 8) (by norm_num)]) (h.mat_101 hsq hG)) (by norm_num)
  have hK : Real.log 2 + ((n : ℝ) + 1) ^ 2 * (1 + 4 * (G (2 * g + 1) : ℝ)) ≤ G' g := by
    have h_loc_5194 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hn' : ((n : ℝ) + 1) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by gcongr
    have : (1 + ((g : ℝ) + 1) ^ 2 * (1 + 4 * (G (2 * g + 1) : ℝ))) ≤ G' g := by
      exact_mod_cast log_height_nat_cast_le_finrank_mul
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (2 * g + 1))]
  rw [ht, ht, Height.logHeight₁_div_eq_logHeight, Height.logHeight_swap,
    Height.logHeight₁_eq_logHeight]
  rw [mul_div_assoc', div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

end Corollaries_1.NumberFieldPolynomials_4
