module

public import P.IdealHeightCondition_M76318

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Finset

private lemma dvd_eval_sub_of_dvd_sub {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x y : Fin n → ℤ) (h : ∀ i, q ∣ x i - y i) :
    q ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have e : MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
        (MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
          MvPolynomial.eval y p * (x i - y i) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

private lemma dvd_eval_sub_single_shift {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply dvd_eval_sub_of_dvd_sub
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private lemma prod_prime_powers_le_four_pow (k z : ℕ) :
    ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k ≤ 4 ^ (k * z) := by
  rw [Finset.prod_pow, mul_comm k z, pow_mul]
  have h := primorial_le_four_pow z
  unfold primorial at h
  exact Nat.pow_le_pow_left h k

private lemma le_rpow_of_pow_le {M X : ℝ} (a : ℕ) (hM : 0 ≤ M) (hX : M ^ (a + 1) ≤ X) :
    M ≤ X ^ (1 / ((a : ℝ) + 1)) := by
  have h1 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    Real.rpow_le_rpow (pow_nonneg hM _) hX (by positivity)
  have h2 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) = M := by
    rw [one_div, show ((a : ℝ) + 1) = ((a + 1 : ℕ) : ℝ) by push_cast; ring]
    exact Real.pow_rpow_inv_natCast hM (Nat.succ_ne_zero a)
  rwa [h2] at h1

theorem dedekind_polynomial_estimate_4 : number_field_ideal_condition_19 := by
  intro h_loc_5310 h_loc_3734 h_loc_2886 h_loc_6431 C hC n F hF e H hFH k hk a b X hX lo hi h_le_5128
  set z := recursive_elimination_bound n e H a (3 * b + 2) with hz
  have h_lt_154 : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
  have h_le_3447 : 1 / ((a : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  set Q : ℕ := ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k with hQ
  have h_lt_421 : 0 < Q :=
    Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _
  have h_le_8379 : Q ≤ 4 ^ (k * z) := prod_prime_powers_le_four_pow k z
  set M : ℕ := 6 * n * (b + 1) * 4 ^ (k * z) + 1 with hM
  have h_loc_16810 : ((iterated_elimination_bound C n e H a (3 * b + 2) : ℕ) : ℝ) ≤ X := by
    refine le_trans ?_ hX
    exact_mod_cast Nat.le_add_right _ _
  have h_loc_13758 : (M : ℝ) ^ (a + 1) ≤ X := by
    refine le_trans ?_ hX
    have h : M ^ (a + 1) ≤ iterated_elimination_bound C n e H a (3 * b + 2) + M ^ (a + 1) :=
      Nat.le_add_left _ _
    exact_mod_cast h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.le_add_left 1 _
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hM1) h_loc_13758
  have h_lt_565 : 0 < X := by linarith
  have hL : (M : ℝ) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    le_rpow_of_pow_le a (by positivity) h_loc_13758
  have h_loc_11313 : 0 < X ^ (1 / ((a : ℝ) + 1)) := Real.rpow_pos_of_pos h_lt_565 _
  obtain ⟨Num_100, h_loc_21843⟩ : ∃ Num_100 : (Fin n → ℤ) → Prop, Num_100 = fun x =>
      ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F :=
    ⟨_, rfl⟩
  classical
  have h_loc_16942 : ∀ (x : Fin n → ℤ) (i : Fin n),
      Num_100 (x + Pi.single i (Q : ℤ)) ↔ Num_100 x := by
    intro x i
    subst h_loc_21843
    refine forall₂_congr fun p hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (dvd_eval_sub_single_shift F (Q : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | Num_100 x} : ℝ) =
      (Q : ℝ) ^ n * poly_growth_bound F k z := by
    subst h_loc_21843
    convert h_loc_5310 n F k z
  have h_loc_10099 : (0 : ℝ) < (Q : ℝ) ^ n := pow_pos (by exact_mod_cast h_lt_421) n
  have h_loc_11661 := h_loc_3734 n Num_100 Q h_lt_421 h_loc_16942 lo hi (X ^ (1 / ((a : ℝ) + 1))) h_loc_11313
    fun i => (h_le_5128 i).2.2
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ h_loc_10099.ne'] at h_loc_11661
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h3 : ((3 * b + 2 : ℕ) : ℝ) + 1 = 3 * ((b : ℝ) + 1) := by push_cast; ring
  have h_ge_1 : ∀ X' ≥ ((iterated_elimination_bound C n e H a (3 * b + 2) : ℕ) : ℝ), ∀ lo' hi' : Fin n → ℤ,
      integer_vector_approximation X' (1 / ((a : ℝ) + 1)) lo' hi' →
        (integer_pair_poly_bound F z lo' hi' : ℝ) ≤ 1 / (3 * ((b : ℝ) + 1)) * #(Icc lo' hi') := by
    intro X' hX' lo' hi' h_loc_24244
    refine (h_loc_6431 C hC n F hF e H hFH a (3 * b + 2) X' hX' lo' hi' h_loc_24244).trans (le_of_eq ?_)
    rw [h3]
    ring
  have hT := h_ge_1 X h_loc_16810.ge lo hi h_le_5128
  have hD := h_loc_2886 n F k z (1 / (3 * ((b : ℝ) + 1))) (1 / ((a : ℝ) + 1))
    ((iterated_elimination_bound C n e H a (3 * b + 2) : ℕ) : ℝ) hk h_lt_154 h_le_3447 h_ge_1
  have h_subset_71 : (substitution_size F k lo hi : ℝ) ≤ #{x ∈ Icc lo hi | Num_100 x} := by
    unfold substitution_size
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    subst h_loc_21843
    exact fun p hp => hx.2.2 p (mem_filter.1 hp).2
  have h_mem_251 : (#{x ∈ Icc lo hi | Num_100 x} : ℝ) ≤
      (substitution_size F k lo hi : ℝ) + integer_pair_poly_bound F z lo hi := by
    unfold substitution_size integer_pair_poly_bound
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, h_loc_22605⟩ := hx
    by_cases hpf : integer_degree_condition_1 k (MvPolynomial.eval x F)
    · exact Or.inl ⟨hxB, hpf⟩
    · refine Or.inr ⟨hxB, ?_⟩
      by_cases h0 : MvPolynomial.eval x F = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ MvPolynomial.eval x F := by
          by_contra eva_108
          push Not at eva_108
          exact hpf ⟨h0, eva_108⟩
        obtain ⟨p, hp, hd⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
        by_contra hpz
        push Not at hpz
        subst h_loc_21843
        exact h_loc_22605 p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩) hd
  have he : 2 * n * Q / X ^ (1 / ((a : ℝ) + 1)) ≤ 1 / (3 * ((b : ℝ) + 1)) := by
    rw [div_le_div_iff₀ h_loc_11313 (by positivity)]
    have h_loc_1596 : (Q : ℝ) ≤ 4 ^ (k * z) := by exact_mod_cast h_le_8379
    have hMr : (M : ℝ) = 6 * n * ((b : ℝ) + 1) * 4 ^ (k * z) + 1 := by
      rw [hM]
      push_cast
      ring
    have height_bound_prod : (n : ℝ) * ((b : ℝ) + 1) * Q ≤ n * ((b : ℝ) + 1) * 4 ^ (k * z) :=
      mul_le_mul_of_nonneg_left h_loc_1596 (by positivity)
    nlinarith
  have hN : (0 : ℝ) ≤ #(Icc lo hi) := Nat.cast_nonneg _
  have lie_bracket_eq_zero_of_ne := mul_le_mul_of_nonneg_right he hN
  have hD1 := mul_le_mul_of_nonneg_right hD.1 hN
  have analytic_norm_bound_eq := mul_le_mul_of_nonneg_right hD.2 hN
  have hB := abs_le.1 h_loc_11661
  have hw : (#(Icc lo hi) : ℝ) / ((b : ℝ) + 1) =
      3 * (1 / (3 * ((b : ℝ) + 1)) * #(Icc lo hi)) := by
    field_simp
  rw [abs_le, hw]
  constructor <;> nlinarith

end Corollaries_1.power_nonresonance
