module
public import P.LogParameterIntegrality_M95130

@[expose] public section

noncomputable section

namespace Corollaries_1

open Polynomial AbcStatement_1

private lemma natural_radical_pos_1 (a : ℕ) : 0 < naturalRadical_1 a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma radical_le_self {a : ℕ} (ha : 0 < a) : naturalRadical_1 a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma radical_mul_le_1 (a b : ℕ) : naturalRadical_1 (a * b) ≤ naturalRadical_1 a * naturalRadical_1 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (natural_radical_pos_1 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (natural_radical_pos_1 a)
  unfold naturalRadical_1
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma radical_mono_of_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : naturalRadical_1 a ≤ naturalRadical_1 b :=
  Nat.le_of_dvd (natural_radical_pos_1 b) (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hb))

private lemma radical_pow_le_base {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : naturalRadical_1 (a ^ k) ≤ a := by
  unfold naturalRadical_1
  rw [Nat.primeFactors_pow a hk]
  exact radical_le_self ha

private lemma radical_mul_pow_le {u v k : ℕ} (hu : 0 < u) (wed_100 : 0 < v) (hk : k ≠ 0) :
    naturalRadical_1 (u * v ^ k) ≤ u * v :=
  (radical_mul_le_1 _ _).trans (Nat.mul_le_mul (radical_le_self hu) (radical_pow_le_base wed_100 hk))

private lemma radical_pow_bound {K : ℕ} (hK : NaturalInequalityAt_1 (1 / 20) K) : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ K ^ 20 * (naturalRadical_1 A * B * naturalRadical_1 C) ^ 21 := by
  intro A B C hA hB hC
  have hg0 : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left B hA
  obtain ⟨a, hAa⟩ := Nat.gcd_dvd_left A B
  obtain ⟨b, h_loc_7283⟩ := Nat.gcd_dvd_right A B
  set g := Nat.gcd A B with hg
  have hcop : Nat.Coprime a b := by
    have := Nat.coprime_div_gcd_div_gcd (m := A) (n := B) hg0
    rwa [← hg, hAa, h_loc_7283, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  have ha : 0 < a := Nat.pos_of_mul_pos_left (hAa ▸ hA)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (h_loc_7283 ▸ hB)
  have h_loc_4856 : C = g * (a + b) := by rw [← hC, hAa, h_loc_7283, mul_add]
  have h := hK a b (a + b) ha hb hcop rfl
  set r : ℝ := (naturalRadical_1 (a * b * (a + b)) : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) < (a + b : ℕ) := by exact_mod_cast Nat.add_pos_left ha b
  have h_le_6587 : ((a + b : ℕ) : ℝ) ^ 20 ≤ (K : ℝ) ^ 20 * r ^ 21 := by
    calc ((a + b : ℕ) : ℝ) ^ 20 ≤ ((K : ℝ) * r ^ (1 + 1 / 20 : ℝ)) ^ 20 := pow_le_pow_left₀ hc0.le h 20
      _ = (K : ℝ) ^ 20 * r ^ 21 := by
        rw [mul_pow, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0]
        norm_num
  have hR : naturalRadical_1 (a * b * (a + b)) ≤ naturalRadical_1 A * b * naturalRadical_1 C := by
    calc naturalRadical_1 (a * b * (a + b)) ≤ naturalRadical_1 a * naturalRadical_1 b * naturalRadical_1 (a + b) :=
          (radical_mul_le_1 _ _).trans (Nat.mul_le_mul_right _ (radical_mul_le_1 _ _))
      _ ≤ naturalRadical_1 A * b * naturalRadical_1 C := by
          gcongr
          · exact radical_mono_of_dvd ⟨g, by rw [hAa, mul_comm]⟩ hA.ne'
          · exact radical_le_self hb
          · exact radical_mono_of_dvd ⟨g, by rw [h_loc_4856, mul_comm]⟩ (by omega)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have key : ((C ^ 20 : ℕ) : ℝ) ≤ ((K ^ 20 * (naturalRadical_1 A * B * naturalRadical_1 C) ^ 21 : ℕ) : ℝ) := by
    calc ((C ^ 20 : ℕ) : ℝ) = (g : ℝ) ^ 20 * ((a + b : ℕ) : ℝ) ^ 20 := by rw [h_loc_4856]; push_cast; ring
      _ ≤ (g : ℝ) ^ 20 * ((K : ℝ) ^ 20 * r ^ 21) := by gcongr
      _ ≤ (g : ℝ) ^ 20 * ((K : ℝ) ^ 20 * ((naturalRadical_1 A * b * naturalRadical_1 C : ℕ) : ℝ) ^ 21) := by
          gcongr
          rw [hr]; exact_mod_cast hR
      _ ≤ (g : ℝ) ^ 21 * ((K : ℝ) ^ 20 * ((naturalRadical_1 A * b * naturalRadical_1 C : ℕ) : ℝ) ^ 21) := by
          gcongr
          norm_num
      _ = ((K ^ 20 * (naturalRadical_1 A * B * naturalRadical_1 C) ^ 21 : ℕ) : ℝ) := by rw [h_loc_7283]; push_cast; ring
  exact_mod_cast key

private lemma pow_le_of_pow_add_le {b f k Q : ℕ} (hb : 1 ≤ b) (h : b ^ (f + k) ≤ Q * b ^ f) : b ^ k ≤ Q := by
  rw [pow_add, mul_comm] at h
  exact le_of_mul_le_mul_right h (by positivity)

private lemma lt_pow_of_two_le {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : k < b ^ k :=
  (Nat.lt_pow_self (by omega : 1 < 2)).trans_le (Nat.pow_le_pow_left hb k)

private lemma geom_sum_mul_add_one {x a : ℕ} (ha : x = a + 1) (k : ℕ) : (∑ i ∈ Finset.range k, x ^ i) * a + 1 = x ^ k := by
  subst ha; exact geom_sum_mul_add a k

private lemma pow_le_geometric_sum {x i k : ℕ} (hi : i < k) : x ^ i ≤ ∑ j ∈ Finset.range k, x ^ j :=
  Finset.single_le_sum (f := fun j => x ^ j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

def polynomial_prime_cutoff_1 (P : ℕ) : ℕ :=
  (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) + 2 ^ 22 * (P + 1) ^ (85 + P) + (85 + P)

private lemma polynomial_bound_mono_13 {P P' : ℕ} (h : P ≤ P') :
    polynomial_prime_cutoff_1 P ≤ polynomial_prime_cutoff_1 P' := by
  unfold polynomial_prime_cutoff_1
  gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma solution_bounds_of_radical_estimate {M : ℕ} (hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ M * (naturalRadical_1 A * B * naturalRadical_1 C) ^ 21) {x y m n : ℕ} (hs : dedekind_parameter_condition x y m n) (hn : 4 ≤ n) :
    x ≤ polynomial_prime_cutoff_1 (M * 2 ^ 42) ∧ y ≤ polynomial_prime_cutoff_1 (M * 2 ^ 42) ∧
      m ≤ polynomial_prime_cutoff_1 (M * 2 ^ 42) ∧
      n ≤ polynomial_prime_cutoff_1 (M * 2 ^ 42) := by
  unfold polynomial_prime_cutoff_1
  obtain ⟨hx2, hxy, -, hnm, hsum⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨d, hy⟩ : ∃ d, y = a + d + 1 := ⟨y - x, by omega⟩
  have harnack_imaginary_part : 1 ≤ a := by omega
  have exists_normalized_moment_derivative : 1 ≤ d := by omega
  set S := ∑ i ∈ Finset.range n, y ^ i with hS
  have hxS : S * a + 1 = x ^ m := by rw [← hsum]; exact geom_sum_mul_add_one ha m
  have hyS : S * (a + d) + 1 = y ^ n := geom_sum_mul_add_one (by rw [hy]) n
  have hAC : a * y ^ n + d = (a + d) * x ^ m := by rw [← hxS, ← hyS]; ring
  have habc := hM (a * y ^ n) d ((a + d) * x ^ m) (Nat.mul_pos (by omega) (pow_pos (by omega) n)) (by omega) hAC
  have hR : naturalRadical_1 (a * y ^ n) * d * naturalRadical_1 ((a + d) * x ^ m) ≤ (2 * a) ^ 2 * y ^ 3 := by
    calc naturalRadical_1 (a * y ^ n) * d * naturalRadical_1 ((a + d) * x ^ m) ≤ (a * y) * d * ((a + d) * x) := by
          gcongr
          · exact radical_mul_pow_le (by omega) (by omega) (by omega)
          · exact radical_mul_pow_le (by omega) (by omega) (by omega)
      _ ≤ (2 * a) * y * y * (y * (2 * a)) := by gcongr <;> omega
      _ = (2 * a) ^ 2 * y ^ 3 := by ring
  have hC : a * y ^ n ≤ (a + d) * x ^ m := by rw [← hAC]; exact Nat.le_add_right _ _
  have algebraic_of_unique_normalization : (a * y ^ n) ^ 20 ≤ M * ((2 * a) ^ 2 * y ^ 3) ^ 21 :=
    (Nat.pow_le_pow_left hC 20).trans (habc.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hR 21)))
  have exists_root_action_scalar : y ^ (20 * n) ≤ M * 2 ^ 42 * (a ^ 22 * y ^ 63) := by
    have : a ^ 20 * y ^ (20 * n) ≤ a ^ 20 * (M * 2 ^ 42 * (a ^ 22 * y ^ 63)) := by
      calc a ^ 20 * y ^ (20 * n) = (a * y ^ n) ^ 20 := by ring
        _ ≤ M * ((2 * a) ^ 2 * y ^ 3) ^ 21 := algebraic_of_unique_normalization
        _ = a ^ 20 * (M * 2 ^ 42 * (a ^ 22 * y ^ 63)) := by ring
    exact le_of_mul_le_mul_left this (pow_pos harnack_imaginary_part 20)
  generalize M * 2 ^ 42 = P at exists_root_action_scalar ⊢
  have h_le_6401 : y ^ (20 * n) ≤ P * y ^ 85 := by
    refine exists_root_action_scalar.trans ?_
    have : a ^ 22 ≤ y ^ 22 := Nat.pow_le_pow_left (by omega) 22
    calc P * (a ^ 22 * y ^ 63) ≤ P * (y ^ 22 * y ^ 63) := by gcongr
      _ = P * y ^ 85 := by ring
  have hnN : n ≤ 85 + P := by
    by_contra h
    have h1 : y ^ (85 + (P + 1)) ≤ P * y ^ 85 :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans h_le_6401
    have h2 : P + 1 ≤ y ^ (P + 1) := (lt_pow_of_two_le (by omega) _).le
    rw [pow_add] at h1
    have h3 : y ^ 85 * (P + 1) ≤ y ^ 85 * y ^ (P + 1) := Nat.mul_le_mul_left _ h2
    have h4 : 0 < y ^ 85 := pow_pos (by omega) _
    nlinarith
  have h_le_2726 : x ^ n ≤ S := by rw [← hsum]; exact pow_le_geometric_sum hnm
  have grading_compatibility_of_conjugation : x ^ n * y ≤ 2 * y ^ n := by
    have h1 : S * y ≤ 2 * (S * (a + d)) := by
      rw [hy]
      have := Nat.le_mul_of_pos_right S (by omega : 0 < a + d)
      nlinarith
    calc x ^ n * y ≤ S * y := Nat.mul_le_mul_right _ h_le_2726
      _ ≤ 2 * (S * (a + d)) := h1
      _ ≤ 2 * y ^ n := by omega
  have h_loc_22316 : y ≤ 2 ^ 22 * (P) ^ n := by
    have finite_prime_condition_of_max_valuation_diff : y ^ (85 * n) * y ≤ y ^ (20 * n * n + 22) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    have integral_polynomial_hypothesis_of_aux_conditions : y ^ (20 * n * n + 22) ≤ y ^ (85 * n) * (2 ^ 22 * (P) ^ n) := by
      calc y ^ (20 * n * n + 22) = (y ^ (20 * n)) ^ n * y ^ 22 := by ring
        _ ≤ (P * (a ^ 22 * y ^ 63)) ^ n * y ^ 22 := by gcongr
        _ = (P) ^ n * y ^ (63 * n) * ((a ^ n) ^ 22 * y ^ 22) := by ring
        _ ≤ (P) ^ n * y ^ (63 * n) * ((x ^ n) ^ 22 * y ^ 22) := by
            gcongr; omega
        _ = (P) ^ n * y ^ (63 * n) * (x ^ n * y) ^ 22 := by ring
        _ ≤ (P) ^ n * y ^ (63 * n) * (2 * y ^ n) ^ 22 := by gcongr
        _ = y ^ (85 * n) * (2 ^ 22 * (P) ^ n) := by ring
    exact le_of_mul_le_mul_left (finite_prime_condition_of_max_valuation_diff.trans integral_polynomial_hypothesis_of_aux_conditions) (pow_pos (by omega) _)
  have h_loc_7960 : y ≤ 2 ^ 22 * (P + 1) ^ (85 + P) := by
    refine h_loc_22316.trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.pow_le_pow_left (Nat.le_succ _) n).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hnN)
  have h_loc_8925 : x ^ (m - 1) ≤ S := by rw [← hsum]; exact pow_le_geometric_sum (by omega)
  have h_loc_1176 : S ≤ y ^ n := by
    have := Nat.le_mul_of_pos_right S (by omega : 0 < a + d)
    omega
  have h_loc_7254 : y ^ n ≤ (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) :=
    (Nat.pow_le_pow_left h_loc_7960 n).trans (Nat.pow_le_pow_right (by omega) hnN)
  have hm : m - 1 < x ^ (m - 1) := lt_pow_of_two_le hx2 _
  refine ⟨by omega, by omega, by omega, by omega⟩

private lemma exists_combined_coordinate_family (y : ℕ) : ∑ i ∈ Finset.range 3, y ^ i = 1 + y + y ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

def polynomial_cardinality_bound (M : ℕ) : ℕ :=
  4 * (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) + (M ^ 2 * 1024 ^ 21 + 105)

private lemma shifted_solution_bound_mono {M M' : ℕ} (h : M ≤ M') :
    polynomial_cardinality_bound (M + 1) ≤ polynomial_cardinality_bound (M' + 1) := by
  unfold polynomial_cardinality_bound
  gcongr
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma solution_bounds_of_uniform_estimate {M : ℕ} (hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ M * (naturalRadical_1 A * B * naturalRadical_1 C) ^ 21) {x y m n : ℕ} (hs : dedekind_parameter_condition x y m n) (hn : n = 3)
    (hm : 6 ≤ m) :
    x ≤ polynomial_cardinality_bound M ∧ y ≤ polynomial_cardinality_bound M ∧ m ≤ polynomial_cardinality_bound M ∧
      n ≤ polynomial_cardinality_bound M := by
  unfold polynomial_cardinality_bound
  subst hn
  obtain ⟨hx2, hxy, -, -, hsum⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  have harnack_imaginary_part : 1 ≤ a := by omega
  have hxS : (1 + y + y ^ 2) * a + 1 = x ^ m := by rw [← exists_combined_coordinate_family, ← hsum]; exact geom_sum_mul_add_one ha m
  have local_valuation_transfer_of_variable_family : a * (2 * y + 1) ^ 2 + (3 * x + 1) = 4 * x ^ m := by rw [← hxS, ha]; ring
  have habc := hM (a * (2 * y + 1) ^ 2) (3 * x + 1) (4 * x ^ m) (by positivity) (by omega) local_valuation_transfer_of_variable_family
  have hR : naturalRadical_1 (a * (2 * y + 1) ^ 2) * (3 * x + 1) * naturalRadical_1 (4 * x ^ m) ≤
      a * (2 * y + 1) * (3 * x + 1) * (4 * x) := by
    have h1 := radical_mul_pow_le (u := a) (v := 2 * y + 1) (k := 2) (by omega) (by omega) (by omega)
    have h2 := radical_mul_pow_le (u := 4) (v := x) (k := m) (by omega) (by omega) (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
  have hsq : (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2 ≤ 1024 * x ^ (m + 5) := by
    have int_109 : a * (2 * y + 1) ^ 2 ≤ 4 * x ^ m := by omega
    calc (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2 =
        a * (a * (2 * y + 1) ^ 2) * (3 * x + 1) ^ 2 * (16 * x ^ 2) := by ring
      _ ≤ x * (4 * x ^ m) * (4 * x) ^ 2 * (16 * x ^ 2) := by gcongr <;> omega
      _ = 1024 * x ^ (m + 5) := by ring
  have key : x ^ (21 * m + 105 + (19 * m - 105)) ≤ M ^ 2 * 1024 ^ 21 * x ^ (21 * m + 105) := by
    have e : 21 * m + 105 + (19 * m - 105) = 40 * m := by omega
    rw [e]
    calc x ^ (40 * m) ≤ 4 ^ 40 * x ^ (40 * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = ((4 * x ^ m) ^ 20) ^ 2 := by ring
      _ ≤ (M * (naturalRadical_1 (a * (2 * y + 1) ^ 2) * (3 * x + 1) * naturalRadical_1 (4 * x ^ m)) ^ 21) ^ 2 := by gcongr
      _ ≤ (M * (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 21) ^ 2 := by gcongr
      _ = M ^ 2 * ((a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2) ^ 21 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ M ^ 2 * (1024 * x ^ (m + 5)) ^ 21 := by gcongr
      _ = M ^ 2 * 1024 ^ 21 * x ^ (21 * m + 105) := by ring
  have hk := pow_le_of_pow_add_le (by omega) key
  have hxQ : x ≤ M ^ 2 * 1024 ^ 21 := (le_self_pow (by omega) (by omega)).trans hk
  have h_loc_17958 : 19 * m - 105 < M ^ 2 * 1024 ^ 21 := (lt_pow_of_two_le hx2 _).trans_le hk
  have hxm : x ^ m ≤ (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) :=
    (Nat.pow_le_pow_left hxQ m).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hy : y ≤ 4 * x ^ m := by
    have : 2 * y + 1 ≤ (2 * y + 1) ^ 2 := le_self_pow (by omega) (by omega)
    have : (2 * y + 1) ^ 2 ≤ a * (2 * y + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨by omega, by omega, by omega, by omega⟩

def polynomial_uniform_bound (K : ℕ → ℕ) : ℕ :=
  max (polynomial_prime_cutoff_1 ((K 19 ^ 20 + 1) * 2 ^ 42)) (polynomial_cardinality_bound (K 19 ^ 20 + 1))

theorem exists_uniform_parameter_bound {K : ℕ → ℕ} (hK : ∀ t : ℕ, NaturalInequalityAt_1 (1 / ((t : ℝ) + 1)) (K t)) {x y m n : ℕ}
    (hs : dedekind_parameter_condition x y m n) (hn : 4 ≤ n ∨ (n = 3 ∧ 6 ≤ m)) :
    x ≤ polynomial_uniform_bound K ∧ y ≤ polynomial_uniform_bound K ∧ m ≤ polynomial_uniform_bound K ∧
      n ≤ polynomial_uniform_bound K := by
  have e : (1 : ℝ) / (((19 : ℕ) : ℝ) + 1) = 1 / 20 := by norm_num
  have h_le_6587 := hK 19
  rw [e] at h_le_6587
  have hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
      C ^ 20 ≤ (K 19 ^ 20 + 1) * (naturalRadical_1 A * B * naturalRadical_1 C) ^ 21 :=
    fun A B C hA hB hC => (radical_pow_bound h_le_6587 A B C hA hB hC).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  unfold polynomial_uniform_bound
  rcases hn with hn | ⟨hn, hm⟩
  · obtain ⟨h1, h2, h3, h4⟩ := solution_bounds_of_radical_estimate hM hs hn
    exact ⟨le_max_of_le_left h1, le_max_of_le_left h2, le_max_of_le_left h3, le_max_of_le_left h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := solution_bounds_of_uniform_estimate hM hs hn hm
    exact ⟨le_max_of_le_right h1, le_max_of_le_right h2, le_max_of_le_right h3, le_max_of_le_right h4⟩

theorem polynomial_finset_bound_mono {K K' : ℕ → ℕ} (h : ∀ t, K t ≤ K' t) :
    polynomial_uniform_bound K ≤ polynomial_uniform_bound K' := by
  have h_loc_4145 : K 19 ^ 20 ≤ K' 19 ^ 20 := Nat.pow_le_pow_left (h 19) 20
  exact max_le_max (polynomial_bound_mono_13 (Nat.mul_le_mul_right _ (Nat.succ_le_succ h_loc_4145)))
    (shifted_solution_bound_mono h_loc_4145)

end Corollaries_1
