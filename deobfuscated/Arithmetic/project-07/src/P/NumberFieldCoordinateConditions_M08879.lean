module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
namespace DirichletCharacterPrime
open Finset ArithmeticFunction

variable {q : ℕ} (χ : DirichletCharacter ℤ q)

theorem quadratic_character_values (a : ZMod q) : χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  by_cases ha : IsUnit a
  · right
    exact Int.isUnit_iff.mp (ha.map χ)
  · left
    exact χ.map_nonunit ha

theorem abs_character_le_one (a : ZMod q) : |((χ a : ℤ) : ℝ)| ≤ 1 := by
  rcases quadratic_character_values χ a with h | h | h <;> simp [h]

theorem nontrivial_character_sum_eq_zero (hq : 0 < q) (hχ : χ ≠ 1) :
    ∑ i ∈ range q, ((χ (i : ZMod q) : ℤ) : ℝ) = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have h : ∑ a : ZMod q, ((χ a : ℤ) : ℝ) = 0 := by
    exact_mod_cast MulChar.sum_eq_zero_of_ne_one hχ
  rw [← h]
  refine Finset.sum_nbij (fun i => (i : ZMod q)) (by simp) ?_ ?_ (by simp)
  · intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    have := congrArg ZMod.val hij
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  · intro a _
    exact ⟨a.val, by simp [ZMod.val_lt], by simp⟩

theorem abs_partial_character_sum_le (hq : 0 < q) (hχ : χ ≠ 1) (n : ℕ) :
    |∑ i ∈ range n, ((χ (i : ZMod q) : ℤ) : ℝ)| ≤ q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < q
    · calc _ ≤ ∑ i ∈ range n, |((χ (i : ZMod q) : ℤ) : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ range n, (1 : ℝ) := sum_le_sum fun i _ => abs_character_le_one χ _
        _ = n := by simp
        _ ≤ q := by exact_mod_cast hn.le
    · obtain ⟨m, rfl⟩ : ∃ m, n = q + m := ⟨n - q, by omega⟩
      rw [sum_range_add, nontrivial_character_sum_eq_zero χ hq hχ, zero_add]
      have e : ∀ i : ℕ, ((q + i : ℕ) : ZMod q) = (i : ZMod q) := by intro i; simp
      simp only [e]
      exact ih m (by omega)

theorem exists_lipschitz_remainder (hq : 0 < q) (hχ : χ ≠ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
    |∑ b ∈ Ioc 0 N, ((χ (b : ZMod q) : ℤ) : ℝ) / b| ≤ K := by
  set z : ℕ → ℝ := fun i => ((χ ((i + 1 : ℕ) : ZMod q) : ℤ) : ℝ) with h_arg_1171
  have hz : ∀ n, ‖∑ i ∈ range n, z i‖ ≤ q + 1 := by
    intro n
    have e : ∑ i ∈ range n, z i = ∑ i ∈ range (n + 1), ((χ (i : ZMod q) : ℤ) : ℝ) -
        ((χ ((0 : ℕ) : ZMod q) : ℤ) : ℝ) := by
      rw [sum_range_succ']
      simp [z]
    rw [Real.norm_eq_abs, e]
    calc _ ≤ |∑ i ∈ range (n + 1), ((χ (i : ZMod q) : ℤ) : ℝ)| +
          |((χ ((0 : ℕ) : ZMod q) : ℤ) : ℝ)| := abs_sub _ _
      _ ≤ q + 1 := add_le_add (abs_partial_character_sum_le χ hq hχ _) (abs_character_le_one χ _)
  have hf : Antitone fun i : ℕ => (1 : ℝ) / (i + 1) := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    change 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1)
    gcongr
  have eq_zero_of_rat_mul_integral : Filter.Tendsto (fun i : ℕ => (1 : ℝ) / (i + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨R, hR, h⟩ := cauchySeq_bdd (hf.cauchySeq_series_mul_of_tendsto_zero_of_bounded eq_zero_of_rat_mul_integral hz)
  refine ⟨R, hR.le, fun N => ?_⟩
  have e : ∑ b ∈ Ioc 0 N, ((χ (b : ZMod q) : ℤ) : ℝ) / b =
      ∑ i ∈ range N, ((1 : ℝ) / (i + 1)) • z i := by
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun i _ => ?_
    simp only [z, smul_eq_mul]
    push_cast
    ring_nf
  have := h N 0
  simp only [range_zero, sum_empty, dist_zero_right, Real.norm_eq_abs] at this
  rw [e]
  exact this.le

def ideal_character_value : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ((χ (n : ZMod q) : ℤ) : ℝ), by simp⟩

theorem ideal_character_value_eq_cast {n : ℕ} (hn : n ≠ 0) : ideal_character_value χ n = ((χ (n : ZMod q) : ℤ) : ℝ) := by
  simp [ideal_character_value, hn]

theorem ideal_character_value_multiplicative : (ideal_character_value χ).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [ideal_character_value], fun {m n} hm hn _ => ?_⟩
  rw [ideal_character_value_eq_cast χ hm, ideal_character_value_eq_cast χ hn, ideal_character_value_eq_cast χ (mul_ne_zero hm hn)]
  push_cast
  simp

theorem character_divisor_sum_nonneg (n : ℕ) : 0 ≤ ∑ d ∈ n.divisors, ideal_character_value χ d := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← coe_zeta_mul_apply, IsMultiplicative.multiplicative_factorization _
    (isMultiplicative_zeta.natCast.mul (ideal_character_value_multiplicative χ)) hn]
  refine Finset.prod_nonneg fun p hp => ?_
  dsimp only
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp']
  have e : ∀ i, ideal_character_value χ (p ^ i) = (ideal_character_value χ p) ^ i := by
    intro i
    rw [ideal_character_value_eq_cast χ (pow_ne_zero _ hp'.ne_zero), ideal_character_value_eq_cast χ hp'.ne_zero]
    push_cast
    simp
  simp only [e]
  by_contra hneg
  rw [not_le, geom_sum_neg_iff (by omega)] at hneg
  have := abs_character_le_one χ (p : ZMod q)
  rw [ideal_character_value_eq_cast χ hp'.ne_zero] at hneg
  linarith [(abs_le.mp this).1, hneg.2]

def Num_100 (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, χ (p : ZMod q) = 1

instance (n : ℕ) : Decidable (Num_100 χ n) := by
  unfold Num_100
  infer_instance

theorem prime_power_window_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hga : Num_100 χ a) (hgb : Num_100 χ b) :
    Num_100 χ (a * b) := by
  intro p hp
  rw [Nat.primeFactors_mul ha hb, mem_union] at hp
  rcases hp with hp | hp
  exacts [hga p hp, hgb p hp]

theorem prime_window_of_divisor {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) (hg : Num_100 χ n) : Num_100 χ d :=
  fun p hp => hg p (Nat.primeFactors_mono hd hn hp)

theorem character_eq_one_of_prime_power_window {n : ℕ} : n ≠ 0 → Num_100 χ n → χ (n : ZMod q) = 1 := by
  induction n using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; simp
  | prime p hp => intro _ hg; exact hg p (by simp [hp])
  | mul a b iha ihb =>
    intro hab hg
    have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    push_cast
    rw [map_mul, iha ha (prime_window_of_divisor χ (dvd_mul_right a b) hab hg),
      ihb hb (prime_window_of_divisor χ (dvd_mul_left b a) hab hg), mul_one]


theorem prime_dvd_modulus_of_character_zero {p : ℕ} (hp : p.Prime) (h : χ (p : ZMod q) = 0) : p ∣ q := by
  by_contra hpq
  have hu : IsUnit (p : ZMod q) :=
    (ZMod.isUnit_iff_coprime p q).mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq)
  have := hu.map χ
  rw [h] at this
  exact not_isUnit_zero this

theorem weighted_character_divisor_sum_le (hq : 0 < q) (hχ : χ ≠ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
    ∑ n ∈ Ioc 0 N, (∑ d ∈ n.divisors, ideal_character_value χ d) / n ≤ K * (1 + Real.log N) := by
  obtain ⟨K, hK, hb⟩ := exists_lipschitz_remainder χ hq hχ
  refine ⟨K, hK, fun N => ?_⟩
  let F : ArithmeticFunction ℝ := ⟨fun n => ideal_character_value χ n / n, by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun n => 1 / (n : ℝ), by simp⟩
  have hG : ∀ n, G n = 1 / (n : ℝ) := fun n => rfl
  have hF : ∀ n, F n = ideal_character_value χ n / n := fun n => rfl
  have h_loc_5629 : ∀ n ∈ Ioc 0 N, (∑ d ∈ n.divisors, ideal_character_value χ d) / n = (G * F) n := by
    intro n hn
    rw [mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => G a * F b), sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have has_matrix_derivative_at_ratio : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    have form_nonneg_of_mem : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hn).1.ne'
    rw [hG, hF, Nat.cast_div hdn has_matrix_derivative_at_ratio]
    field_simp
  rw [sum_congr rfl h_loc_5629, sum_Ioc_mul_eq_sum_sum]
  calc ∑ a ∈ Ioc 0 N, G a * ∑ b ∈ Ioc 0 (N / a), F b ≤ ∑ a ∈ Ioc 0 N, G a * K := by
        refine sum_le_sum fun a _ => ?_
        have hne_106 : 0 ≤ G a := by rw [hG]; positivity
        refine mul_le_mul_of_nonneg_left ?_ hne_106
        calc _ ≤ |∑ b ∈ Ioc 0 (N / a), F b| := le_abs_self _
          _ = |∑ b ∈ Ioc 0 (N / a), ((χ (b : ZMod q) : ℤ) : ℝ) / b| := by
            congr 1
            refine sum_congr rfl fun b hb => ?_
            rw [hF, ideal_character_value_eq_cast χ (mem_Ioc.mp hb).1.ne']
          _ ≤ K := hb _
    _ = K * ∑ a ∈ Ioc 0 N, (1 : ℝ) / a := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [hG, mul_comm]
    _ ≤ K * (1 + Real.log N) := by
        gcongr
        have := harmonic_le_one_add_log N
        rw [harmonic_eq_sum_Icc] at this
        push_cast at this
        rw [← Icc_add_one_left_eq_Ioc]
        simpa using this

theorem reciprocal_sum_sq_log_bound (hq : 0 < q) (hχ : χ ≠ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
    (∑ a ∈ (Ioc 0 N).filter (Num_100 χ), (1 : ℝ) / a) ^ 2 ≤ K * (1 + 2 * Real.log N) := by
  classical
  obtain ⟨K, hK, h⟩ := weighted_character_divisor_sum_le χ hq hχ
  refine ⟨K, hK, fun N hN => ?_⟩
  set A := (Ioc 0 N).filter (Num_100 χ) with hA
  have exh_100 : Real.log ((N * N : ℕ) : ℝ) = 2 * Real.log N := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    rw [Real.log_mul this this]
    ring
  calc (∑ a ∈ A, (1 : ℝ) / a) ^ 2 = ∑ x ∈ A ×ˢ A, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) := by
        rw [sq, sum_mul_sum, sum_product]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        push_cast
        rw [one_div_mul_one_div]
    _ = ∑ n ∈ Ioc 0 (N * N), ∑ x ∈ (A ×ˢ A).filter (fun x => x.1 * x.2 = n),
          (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) := by
        rw [sum_fiberwise_of_maps_to]
        intro x hx
        obtain ⟨h1, h2⟩ := mem_product.mp hx
        rw [hA, mem_filter, mem_Ioc] at h1 h2
        rw [mem_Ioc]
        exact ⟨Nat.mul_pos h1.1.1 h2.1.1, Nat.mul_le_mul h1.1.2 h2.1.2⟩
    _ ≤ ∑ n ∈ Ioc 0 (N * N), (∑ d ∈ n.divisors, ideal_character_value χ d) / n := by
        refine sum_le_sum fun n hn => ?_
        rcases ((A ×ˢ A).filter (fun x => x.1 * x.2 = n)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
        · rw [he, sum_empty]
          exact div_nonneg (character_divisor_sum_nonneg χ n) (Nat.cast_nonneg _)
        · obtain ⟨h_arg_12470, h_loc_21220⟩ := mem_filter.mp hx0
          obtain ⟨h_ne_zero_926, h_arg_11838⟩ := mem_product.mp h_arg_12470
          rw [hA, mem_filter, mem_Ioc] at h_ne_zero_926 h_arg_11838
          obtain ⟨⟨ha0, -⟩, hga⟩ := h_ne_zero_926
          obtain ⟨⟨analytic_polynomial_condition_of_special_linear, -⟩, hgb⟩ := h_arg_11838
          have form_nonneg_of_mem : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
          have hgn : Num_100 χ n := h_loc_21220 ▸ prime_power_window_mul χ ha0.ne' analytic_polynomial_condition_of_special_linear.ne' hga hgb
          have height_ratio_le : ∑ d ∈ n.divisors, ideal_character_value χ d = n.divisors.card := by
            rw [card_eq_sum_ones, Nat.cast_sum]
            refine sum_congr rfl fun d hd => ?_
            have has_matrix_derivative_at_ratio : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
            rw [ideal_character_value_eq_cast χ has_matrix_derivative_at_ratio,
              character_eq_one_of_prime_power_window χ has_matrix_derivative_at_ratio (prime_window_of_divisor χ (Nat.dvd_of_mem_divisors hd) form_nonneg_of_mem hgn)]
            simp
          rw [height_ratio_le]
          have hc : ∀ x ∈ (A ×ˢ A).filter (fun x => x.1 * x.2 = n),
              (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) = 1 / n := by
            intro x hx
            rw [(mem_filter.mp hx).2]
          rw [sum_congr rfl hc, sum_const, nsmul_eq_mul, mul_one_div]
          gcongr
          refine card_le_card_of_injOn Prod.fst ?_ ?_
          · intro x hx
            have hx' := mem_filter.mp (mem_coe.mp hx)
            rw [mem_coe, Nat.mem_divisors]
            exact ⟨⟨x.2, hx'.2.symm⟩, form_nonneg_of_mem⟩
          · intro x hx y hy hxy
            have hx' := mem_filter.mp (mem_coe.mp hx)
            have hy' := mem_filter.mp (mem_coe.mp hy)
            have hx1 : 0 < x.1 := by
              have := (mem_product.mp hx'.1).1
              rw [hA, mem_filter, mem_Ioc] at this
              exact this.1.1
            have h2 : x.2 = y.2 := by
              have e : x.1 * x.2 = x.1 * y.2 := by rw [hx'.2, hxy, hy'.2]
              exact Nat.eq_of_mul_eq_mul_left hx1 e
            exact Prod.ext hxy h2
    _ ≤ K * (1 + 2 * Real.log N) := by
        rw [← exh_100]
        exact h _

theorem exists_sum_variables_mul (m : ℕ) : m ≠ 0 →
    (∀ l : ℕ, l.Prime → χ (l : ZMod q) = -1 → Even (m.factorization l)) →
    ∃ a s t : ℕ, 0 < a ∧ Num_100 χ a ∧ 0 < s ∧ t ∣ q ∧ a * s ^ 2 * t = m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => intro h; exact absurd rfl h
  | prime_pow p k hp =>
    intro _ exi_115
    rcases quadratic_character_values χ (p : ZMod q) with h0 | h1 | hm
    · have hpq : p ∣ q := prime_dvd_modulus_of_character_zero χ hp h0
      refine ⟨1, p ^ (k / 2), p ^ (k % 2), one_pos, by simp [Num_100], pow_pos hp.pos _, ?_, ?_⟩
      · rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp [e, hpq]
      · rw [one_mul, ← pow_mul, ← pow_add]
        congr 1
        omega
    · refine ⟨p ^ k, 1, 1, pow_pos hp.pos _, ?_, one_pos, one_dvd _, by simp⟩
      intro l hl
      rw [Nat.mem_primeFactors] at hl
      have : l = p := (Nat.prime_dvd_prime_iff_eq hl.1 hp).mp (hl.1.dvd_of_dvd_pow hl.2.1)
      rw [this]
      exact h1
    · have hk := exi_115 p hp hm
      obtain ⟨j, hj⟩ : Even k := by simpa [Nat.factorization_pow, hp.factorization_self] using hk
      refine ⟨1, p ^ j, 1, one_pos, by simp [Num_100], pow_pos hp.pos _, one_dvd _, ?_⟩
      rw [hj, one_mul, mul_one, ← pow_mul]
      congr 1
      omega
  | coprime a b ha hb hab iha ihb =>
    intro _ exi_115
    have ha0 : a ≠ 0 := by omega
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by omega
    have hsplit : ∀ l, l.Prime → a.factorization l = 0 ∨ b.factorization l = 0 := by
      intro l hl
      by_contra hc
      push Not at hc
      have h1 : l ∣ a := Nat.dvd_of_factorization_pos hc.1
      have h2 : l ∣ b := Nat.dvd_of_factorization_pos hc.2
      have h3 := Nat.dvd_gcd h1 h2
      rw [hab.gcd_eq_one] at h3
      exact hl.one_lt.ne' (Nat.dvd_one.mp h3)
    have hfac : ∀ l, (a * b).factorization l = a.factorization l + b.factorization l := by
      intro l
      rw [Nat.factorization_mul ha0 analytic_polynomial_condition_of_special_linear, Finsupp.add_apply]
    obtain ⟨a₁, s₁, t₁, ha₁, hg₁, hs₁, ht₁, e₁⟩ := iha ha0 fun l hl h_arg_8333 => by
      rcases hsplit l hl with h | h
      · rw [h]; exact ⟨0, rfl⟩
      · have := exi_115 l hl h_arg_8333
        rwa [hfac, h, add_zero] at this
    obtain ⟨a₂, s₂, t₂, ha₂, hg₂, hs₂, ht₂, e₂⟩ := ihb analytic_polynomial_condition_of_special_linear fun l hl h_arg_8333 => by
      rcases hsplit l hl with h | h
      · have := exi_115 l hl h_arg_8333
        rwa [hfac, h, zero_add] at this
      · rw [h]; exact ⟨0, rfl⟩
    have global_bound_of_local_estimates : t₁ ∣ a := ⟨a₁ * s₁ ^ 2, by rw [← e₁]; ring⟩
    have denominator_mul_height_le_prod : t₂ ∣ b := ⟨a₂ * s₂ ^ 2, by rw [← e₂]; ring⟩
    have hcop : Nat.Coprime t₁ t₂ := (hab.coprime_dvd_left global_bound_of_local_estimates).coprime_dvd_right denominator_mul_height_le_prod
    refine ⟨a₁ * a₂, s₁ * s₂, t₁ * t₂, Nat.mul_pos ha₁ ha₂,
      prime_power_window_mul χ ha₁.ne' ha₂.ne' hg₁ hg₂, Nat.mul_pos hs₁ hs₂,
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ht₁ ht₂, ?_⟩
    rw [← e₁, ← e₂]
    ring

end DirichletCharacterPrime

open Finset DirichletCharacterPrime in
theorem polynomial_values_condition_holds : polynomial_values_condition_6 := by
  classical
  intro q χ hq hχ
  obtain ⟨K, hK, hlo_168⟩ := reciprocal_sum_sq_log_bound χ hq hχ
  refine ⟨Real.sqrt (4 * K) * 2 * (q.divisors.card : ℝ), fun Y hY T hT => ?_⟩
  set N := ⌊Y⌋₊ with h_loc_22791
  have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  set A := (Ioc 0 N).filter (Num_100 χ) with hA
  set S := A ×ˢ (Ioc 0 N ×ˢ q.divisors) with hS
  set F : ℕ × ℕ × ℕ → ℕ := fun x => x.1 * x.2.1 ^ 2 * x.2.2 with hF
  have hsurj : T ⊆ S.image F := by
    intro m hm
    obtain ⟨⟨hm0, exi_115⟩, h_loc_22842⟩ := hT m hm
    have hmN : m ≤ N := Nat.le_floor h_loc_22842
    obtain ⟨a, s, t, ha, hga, hs, ht, e⟩ := exists_sum_variables_mul χ m hm0.ne' exi_115
    have htp : 0 < t := Nat.pos_of_dvd_of_pos ht hq
    have h1 : a ≤ m := by
      rw [← e, mul_assoc]
      exact Nat.le_mul_of_pos_right a (Nat.mul_pos (pow_pos hs 2) htp)
    have h2 : s ≤ m := by
      rw [← e]
      calc s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
        _ ≤ a * s ^ 2 * t := by
          rw [mul_comm a, mul_assoc]
          exact Nat.le_mul_of_pos_right _ (Nat.mul_pos ha htp)
    rw [mem_image]
    refine ⟨(a, s, t), ?_, e⟩
    simp only [hS, hA, mem_product, mem_filter, mem_Ioc, Nat.mem_divisors]
    exact ⟨⟨⟨ha, h1.trans hmN⟩, hga⟩, ⟨hs, h2.trans hmN⟩, ht, hq.ne'⟩
  have h_le_5243 : Real.log N ≤ Real.log Y :=
    Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith))
  have h_loc_5194 : 1 ≤ 2 * Real.log Y := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) hY
    linarith
  have h_loc_16862 : ∑ a ∈ A, (1 : ℝ) / a ≤ Real.sqrt (4 * K) * Real.sqrt (Real.log Y) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    calc _ ≤ K * (1 + 2 * Real.log N) := hlo_168 N hN1
      _ ≤ K * (4 * Real.log Y) := by gcongr; linarith
      _ = 4 * K * Real.log Y := by ring
  have det_eq_weight_two_minor : ∑ s ∈ Ioc 0 N, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := by
    have := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
    rw [Ioo_add_one_right_eq_Ioc] at this
    simpa [one_div] using this
  have ht : ∑ t ∈ q.divisors, (1 : ℝ) / t ≤ q.divisors.card := by
    have := sum_le_card_nsmul q.divisors (fun t : ℕ => (1 : ℝ) / t) 1 fun t ht => by
      have : (1 : ℝ) ≤ t := by exact_mod_cast Nat.pos_of_mem_divisors ht
      rw [one_div]
      exact inv_le_one_of_one_le₀ this
    simpa using this
  calc ∑ m ∈ T, (1 / m : ℝ) ≤ ∑ m ∈ S.image F, (1 / m : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsurj fun _ _ _ => by positivity
    _ ≤ ∑ x ∈ S, (1 / (F x : ℕ) : ℝ) := by
        rw [Finset.sum_comp (fun m : ℕ => (1 / m : ℝ)) F]
        refine sum_le_sum fun m hm => ?_
        obtain ⟨x, hx, hxm⟩ := mem_image.mp hm
        have hc : (1 : ℝ) ≤ #{y ∈ S | F y = m} := by
          exact_mod_cast card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxm⟩⟩
        rw [nsmul_eq_mul]
        exact le_mul_of_one_le_left (by positivity) hc
    _ = (∑ a ∈ A, (1 : ℝ) / a) *
          ((∑ s ∈ Ioc 0 N, (1 : ℝ) / (s : ℝ) ^ 2) * ∑ t ∈ q.divisors, (1 : ℝ) / t) := by
        rw [hS, sum_product, sum_mul_sum, sum_mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_product]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        simp only [hF]
        push_cast
        field_simp
    _ ≤ (Real.sqrt (4 * K) * Real.sqrt (Real.log Y)) * (2 * q.divisors.card) := by
        exact mul_le_mul h_loc_16862
          (mul_le_mul det_eq_weight_two_minor ht (sum_nonneg fun _ _ => by positivity) (by norm_num))
          (mul_nonneg (sum_nonneg fun _ _ => by positivity) (sum_nonneg fun _ _ => by positivity))
          (by positivity)
    _ = Real.sqrt (4 * K) * 2 * (q.divisors.card : ℝ) * Real.sqrt (Real.log Y) := by ring

end w_arith.Deduction_1.BinaryValues_1
