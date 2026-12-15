import P.Core_M46214

open MvPolynomial
open scoped BigOperators

namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open w_arith

private lemma radical_mul_of_coprime {x y : ℕ} (h : x.Coprime y) :
    AbcStatement_1.naturalRadical_1 (x * y) = AbcStatement_1.naturalRadical_1 x * AbcStatement_1.naturalRadical_1 y := by
  unfold AbcStatement_1.naturalRadical_1
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

private lemma natural_radical_pos_1 (x : ℕ) : 0 < AbcStatement_1.naturalRadical_1 x :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma log_int_cast_nat {x : ℕ} (hx : 0 < x) : w_arith.derivation_finset_prod (x : ℤ) = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast hx
  simp [w_arith.derivation_finset_prod, max_eq_right this]

private lemma log_nat_nonneg_and_le {x c : ℕ} (hx : 0 < x) (hxc : x ≤ c) :
    0 ≤ Real.log x ∧ Real.log x ≤ Real.log c := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) (by exact_mod_cast hxc)⟩

private lemma sum_log_block_bounds_le {r x w : ℕ} {u : Fin r → ℕ} (hx : 0 < x)
    (h : x = w * ∏ e, u e ^ ((e : ℕ) + 1)) :
    ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (u e) ≤ Real.log x := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h; omega
  have hu : ∀ e, 0 < u e := fun e => Nat.pos_of_ne_zero fun h0 => by
    have : ∏ e, u e ^ ((e : ℕ) + 1) = 0 := Finset.prod_eq_zero (Finset.mem_univ e) (by simp [h0])
    rw [this, mul_zero] at h; omega
  have hx' : (x : ℝ) = w * ∏ e, (u e : ℝ) ^ ((e : ℕ) + 1) := by exact_mod_cast h
  have hu' : ∀ e, (u e : ℝ) ^ ((e : ℕ) + 1) ≠ 0 := fun e => pow_ne_zero _
      (by exact_mod_cast (hu e).ne')
  rw [hx', Real.log_mul (by exact_mod_cast hw.ne') (Finset.prod_ne_zero_iff.mpr fun e _ => hu' e),
    Real.log_prod fun e _ => hu' e]
  simp only [Real.log_pow]
  push_cast
  have : 0 ≤ Real.log w := Real.log_nonneg (by exact_mod_cast hw)
  linarith

theorem polynomial_extension_reduction_holds : polynomial_extension_reduction := by
  intro hS j r m D N κ k a b c hj hr hDN weight_difference_bound hk ha hab hcop habc hc h_loc_1568
  let x : Fin 3 → ℕ := ![a, b, c]
  have hx0 : x 0 = a := rfl
  have hx1 : x 1 = b := rfl
  have hx2 : x 2 = c := rfl
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hxpos : ∀ v, 0 < x v := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hxc : ∀ v, x v ≤ c := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have h_loc_3123 : Pairwise fun v v' => (x v).Coprime (x v') := by
    intro v v' hvv'
    fin_cases v <;> fin_cases v' <;> simp [x] at hvv' ⊢ <;>
      first | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  choose W U hWU h_arg_11754 h_mem_317 using fun v => hS (x v) r (hxpos v) hr
  have h_mem_2430 : ∀ v e, U v e ∣ x v := fun v e => by
    rw [hWU v]
    exact Dvd.dvd.mul_left ((dvd_pow_self (U v e) (Nat.succ_ne_zero _)).trans
      (Finset.dvd_prod_of_mem (fun e : Fin r => U v e ^ ((e : ℕ) + 1)) (Finset.mem_univ e))) _
  have h_loc_24163 : ∀ v, W v ∣ x v := fun v => by rw [hWU v]; exact dvd_mul_right _ _
  let complex_linear_combination_1 : bid_100 r → ℕ := Sum.elim ![a, b] (Sum.elim W fun p => U p.1 p.2)
  have h_le_7404 : ∀ l, 0 < complex_linear_combination_1 l ∧ complex_linear_combination_1 l ≤ c := by
    rintro (i | v | ⟨v, e⟩)
    · fin_cases i
      · exact ⟨ha, show a ≤ c by omega⟩
      · exact ⟨hb, show b ≤ c by omega⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (h_loc_24163 v) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (h_loc_24163 v)).trans (hxc v)⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (h_mem_2430 v e) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (h_mem_2430 v e)).trans (hxc v)⟩
  have mul_map_div_of_fixed : ∀ l, w_arith.derivation_finset_prod (complex_linear_combination_1 l : ℤ) = Real.log (complex_linear_combination_1 l) := fun l => log_int_cast_nat (h_le_7404 l).1
  have exh_100 : ∀ l, 0 ≤ Real.log (complex_linear_combination_1 l) ∧ Real.log (complex_linear_combination_1 l) ≤ Real.log c :=
    fun l => log_nat_nonneg_and_le (h_le_7404 l).1 (h_le_7404 l).2
  have h_loc_7893 : ∀ v e, 0 < U v e := fun v e => (h_le_7404 (.inr (.inr (v, e)))).1
  have h_le_8668 : ∀ v e, 0 ≤ Real.log (U v e) ∧ Real.log (U v e) ≤ Real.log c :=
    fun v e => exh_100 (.inr (.inr (v, e)))
  have h_lt_325 : 0 < Real.log c := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  have h_lt_1043 : 0 < 4 * Real.log c := by linarith
  have h_loc_9582 : 8 ≤ (r + 2) ^ 3 * (N + 1) := calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ (r + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have h_le_8537 : (4 : ℝ) ≤ k := by unfold cubic_place_bound at hk; exact_mod_cast (by omega : 4 ≤ k)
  let τ : bid_100 r → ℝ := Sum.elim (fun i => Real.log (complex_linear_combination_1 (.inl i)) / (4 * Real.log c))
      fun _ => 1 / 4
  have hτ : ∀ l, 0 ≤ τ l ∧ w_arith.derivation_finset_prod (complex_linear_combination_1 l : ℤ) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4 := by
    intro l
    rw [mul_map_div_of_fixed]
    rcases l with i | l
    · simp only [τ, Sum.elim_inl]
      refine ⟨div_nonneg (exh_100 _).1 h_lt_1043.le, (div_mul_cancel₀ _ h_lt_1043.ne').ge, ?_⟩
      rw [div_le_iff₀ h_lt_1043]; linarith [(exh_100 (.inl i)).2]
    · simp only [τ, Sum.elim_inr]
      exact ⟨by norm_num, by linarith [(exh_100 (.inr l)).2], le_rfl⟩
  have complex_function_pairing : ∀ v, eval (fun l => (complex_linear_combination_1 l : ℤ)) (gram_form_eq_quadratic_of_sum r v) = x v := by
    intro v; fin_cases v <;> simp [gram_form_eq_quadratic_of_sum, complex_linear_combination_1, x, ← habc]
  refine ⟨fun l => (complex_linear_combination_1 l : ℤ), τ, rfl, rfl, hτ, ?_, ?_⟩
  · intro v
    rw [rational_shadow_estimate, map_sub, complex_function_pairing v, hWU v]
    simp [complex_linear_combination_1]
  intro s hs
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  ·
    have hp0 : ∀ (v : Fin 3) (e : Fin r),
        eval (fun l => (complex_linear_combination_1 l : ℤ)) (exists_alg_closed_valuation_extension r 0 (.inl (v, e))) = (U v e : ℤ) := by
      intro v e; simp [exists_alg_closed_valuation_extension, complex_linear_combination_1]
    have h_le_5329 : ∀ i : Fin 2, eval (fun l => (complex_linear_combination_1 l : ℤ)) (exists_alg_closed_valuation_extension r 0 (.inr i)) = 1 := by
      intro i; rw [show exists_alg_closed_valuation_extension r 0 (.inr i) = 1 from rfl]; simp
    have h_ne_zero_1026 : ∀ i : Fin 2, place_degree_bound r m D κ 0 (.inr i) = 0 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨v, e⟩ | i)
      · rw [hp0, log_int_cast_nat (h_loc_7893 v e)]
        refine ⟨?_, by exact_mod_cast h_loc_7893 v e, (h_le_8668 v e).2⟩
        show (e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ k
        have h1 : (e : ℕ) * D ≤ r * (N + 1) := Nat.mul_le_mul e.2.le (by omega)
        have h2 : r ≤ (r + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
        have h3 := Nat.mul_le_mul_right (N + 1) h2
        unfold cubic_place_bound at hk
        omega
      · rw [h_le_5329, h_ne_zero_1026]
        exact ⟨Nat.zero_le _, one_pos, by simpa [w_arith.derivation_finset_prod] using h_lt_325.le⟩
    · rintro (⟨v, e⟩ | i) (⟨v', e'⟩ | i') hff'
      · rw [hp0, hp0, Nat.isCoprime_iff_coprime]
        by_cases wed_100 : v = v'
        · subst wed_100
          exact h_arg_11754 v fun h => hff' (by rw [h])
        · exact Nat.Coprime.coprime_dvd_right (h_mem_2430 v' e')
            (Nat.Coprime.coprime_dvd_left (h_mem_2430 v e) (h_loc_3123 wed_100))
      · rw [h_le_5329]; exact isCoprime_one_right
      · rw [h_le_5329]; exact isCoprime_one_left
      · rw [h_le_5329]; exact isCoprime_one_left
    · show 0 ≤ (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
      have h_loc_5087 : (2 * D : ℝ) ≤ N := by exact_mod_cast hDN
      exact add_nonneg (mul_nonneg (add_nonneg (hτ _).1 (hτ _).1) (Nat.cast_nonneg _))
        (div_nonneg (by linarith) (by norm_num))
    · show (Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [h_ne_zero_1026, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have h_loc_5629 : ∀ (v : Fin 3) (e : Fin r),
          (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)) * Real.log (U v e) /
              (4 * Real.log c)
            ≤ (place_degree_bound r m D κ 0 (.inl (v, e)) : ℝ) *
              (w_arith.derivation_finset_prod (eval (fun l => (complex_linear_combination_1 l : ℤ)) (exists_alg_closed_valuation_extension r 0 (.inl (v, e)))) /
                  (4 * Real.log c)) := by
        intro v e
        rw [hp0, log_int_cast_nat (h_loc_7893 v e)]
        have h' : (e : ℕ) * D ≤ ((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1)) + 4 * (m + 1) ^ 2 *
            ((e : ℕ) + 1) :=
          le_tsub_add
        have h'' : ((e : ℕ) : ℝ) * D ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
            + 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1) := by exact_mod_cast h'
        have hE : ((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)
            ≤ (place_degree_bound r m D κ 0 (.inl (v, e)) : ℝ) := by
          show _ ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
          linarith
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hE (div_nonneg (h_le_8668 v e).1 h_lt_1043.le)
      refine le_trans ?_ (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => h_loc_5629 v e)
      have hident : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 *
          (((e : ℕ) : ℝ) + 1))
            * Real.log (U v e) / (4 * Real.log c)
          = (D * ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e)
            - 4 * ((m : ℝ) + 1) ^ 2 * ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e))
            / (4 * Real.log c) := by
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
      rw [hident, le_div_iff₀ h_lt_1043]
      have h_loc_156 : Real.log (AbcStatement_1.naturalRadical_1 (a * b * c)) = Real.log (AbcStatement_1.naturalRadical_1 a) + Real.log
          (AbcStatement_1.naturalRadical_1 b)
          + Real.log (AbcStatement_1.naturalRadical_1 c) := by
        have h := fun y => (Nat.cast_pos.mpr (natural_radical_pos_1 y) : (0 : ℝ) < AbcStatement_1.naturalRadical_1 y)
        rw [radical_mul_of_coprime (Nat.Coprime.mul_right hac.symm hbc.symm).symm,
            radical_mul_of_coprime hcop]
        push_cast
        rw [Real.log_mul (mul_pos (h a) (h b)).ne' (h c).ne', Real.log_mul (h a).ne' (h b).ne']
      have hS1 : (1 - 2 / (r : ℝ)) * (Real.log a + Real.log b + Real.log c) - Real.log
          (AbcStatement_1.naturalRadical_1 (a * b * c))
          ≤ ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e) := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h_mem_317 v
        rw [h_loc_156]
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hS2 : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e)
          ≤ Real.log a + Real.log b + Real.log c := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => sum_log_block_bounds_le (hxpos v) (hWU v)
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hla := log_nat_nonneg_and_le ha (by omega : a ≤ c)
      have hlb := log_nat_nonneg_and_le hb (by omega : b ≤ c)
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have h_loc_13012 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) *
          (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r) := by
        exact_mod_cast weight_difference_bound
      have e1 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r) * (j * r)
          = ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) * (j * r) + 6 * j * D := by
        field_simp
      have e2 : ((D : ℝ) / j + 2 * D) * (j * r) = r * D + 2 * D * (j * r) := by
        field_simp
      have hG : (N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r ≤ D / j + 2 * D :=
        le_of_mul_le_mul_right (by rw [e1, e2]; exact h_loc_13012) (mul_pos hj0 hr0)
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have form_nonneg_of_mem : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
      have p1 := mul_le_mul_of_nonneg_left hS1 hD0
      have p2 := mul_le_mul_of_nonneg_left h_loc_1568 hD0
      have projection_eq_of_bracket_eq_zero := mul_le_mul_of_nonneg_left hS2 form_nonneg_of_mem
      have transpose_mul_form_eq_form_mul := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) form_nonneg_of_mem
      have closed_pair_orbit_bound := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) (div_nonneg hD0 hr0.le)
      have mul_vec_mem := mul_le_mul_of_nonneg_left hG h_lt_325.le
      have meromorphic_data : 4 * (Real.log c * (k : ℝ)⁻¹) ≤ Real.log c := calc
        4 * (Real.log c * (k : ℝ)⁻¹) ≤ k * (Real.log c * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h_le_8537 (mul_nonneg h_lt_325.le (inv_nonneg.mpr (Nat.cast_nonneg _)))
        _ = Real.log c := by field_simp
      have eL : ((Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k) * (4 * Real.log c)
          = (Real.log a + Real.log b) * D + ((N : ℝ) - 2 * D) * Real.log c + 4 *
              (Real.log c * (k : ℝ)⁻¹) := by
        field_simp
      rw [eL]
      simp only [div_eq_mul_inv] at p1 p2 closed_pair_orbit_bound mul_vec_mem
      linarith [p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem, meromorphic_data]
  ·
    have hp1 : ∀ i : Fin 2, eval (fun l => (complex_linear_combination_1 l : ℤ)) (exists_alg_closed_valuation_extension r 1 (.inr i)) = (x i.succ : ℤ) := by
      intro i; exact complex_function_pairing _
    have h_loc_15960 : ∀ p : Fin 3 × Fin r, eval (fun l => (complex_linear_combination_1 l : ℤ)) (exists_alg_closed_valuation_extension r 1 (.inl p)) = 1 := by
      intro p; rw [show exists_alg_closed_valuation_extension r 1 (.inl p) = 1 from rfl]; simp
    have number_field_polynomial_4 : ∀ p : Fin 3 × Fin r, place_degree_bound r m D κ 1 (.inl p) = 0 := fun _ => rfl
    have h_loc_3845 : ∀ i : Fin 2, place_degree_bound r m D κ 1 (.inr i) = 3 * κ + 2 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (p | i)
      · rw [h_loc_15960, number_field_polynomial_4]
        exact ⟨Nat.zero_le _, one_pos, by simpa [w_arith.derivation_finset_prod] using h_lt_325.le⟩
      · rw [hp1, h_loc_3845, log_int_cast_nat (hxpos _)]
        refine ⟨?_, by exact_mod_cast hxpos _, (log_nat_nonneg_and_le (hxpos _) (hxc _)).2⟩
        unfold cubic_place_bound at hk; omega
    · rintro (p | i) (p' | i') hff'
      · rw [h_loc_15960]; exact isCoprime_one_left
      · rw [h_loc_15960]; exact isCoprime_one_left
      · rw [h_loc_15960]; exact isCoprime_one_right
      · rw [hp1, hp1, Nat.isCoprime_iff_coprime]
        exact h_loc_3123 fun h => hff' (by rw [Fin.succ_injective _ h])
    · show (0 : ℝ) ≤ (2 * κ + 1) / 2
      positivity
    · show ((2 : ℝ) * κ + 1) / 2 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [number_field_polynomial_4, h_loc_3845, hp1, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [log_int_cast_nat (hxpos _), log_int_cast_nat (hxpos _)]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hx1, hx2]
      have h_ne_zero_1195 : c ≤ b * b := by nlinarith
      have h_le_974 : Real.log c ≤ 2 * Real.log b := by
        have : Real.log c ≤ Real.log ((b : ℝ) * b) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) (by exact_mod_cast h_ne_zero_1195)
        rw [Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hb.ne')] at this
        linarith
      have spe_100 : ((3 * κ + 2 : ℕ) : ℝ) * (Real.log b / (4 * Real.log c))
          + ((3 * κ + 2 : ℕ) : ℝ) * (Real.log c / (4 * Real.log c))
          = ((3 : ℝ) * κ + 2) * (Real.log b + Real.log c) / (4 * Real.log c) := by
        push_cast; ring
      rw [spe_100, le_div_iff₀ h_lt_1043]
      have bracket_quadratic_form_le : 0 ≤ ((3 : ℝ) * κ + 2) * (2 * Real.log b - Real.log c) := mul_nonneg
          (by positivity) (by linarith)
      have definable_formula_exists_arrays : Real.log c * (1 / k) ≤ Real.log c * (1 / 4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) h_le_8537) h_lt_325.le
      have eva_104 : 0 ≤ (κ : ℝ) * Real.log c := mul_nonneg (Nat.cast_nonneg _) h_lt_325.le
      nlinarith [bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104]

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
