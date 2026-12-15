module
public import P.PrimeFactorCondition_M77324

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset AbcStatement_1

private theorem radical_pos_1 (n : ℕ) : 0 < naturalRadical_1 n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem prime_mul_radical_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ^ 2 ∣ n) :
    p * naturalRadical_1 n ∣ n := by
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p two_ne_zero).trans h, hn⟩
  unfold naturalRadical_1
  rw [← mul_prod_erase _ _ hmem, ← mul_assoc, ← pow_two]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro q hq
    have hq' := mem_erase.1 hq
    exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq'.2)).2 (Ne.symm hq'.1)
  · exact h
  · exact (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

private theorem radical_mul_le_1 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    naturalRadical_1 (a * b) ≤ naturalRadical_1 a * naturalRadical_1 b := by
  have hpos := Nat.mul_pos (radical_pos_1 a) (radical_pos_1 b)
  unfold naturalRadical_1 at hpos ⊢
  rw [Nat.primeFactors_mul ha hb]
  apply Nat.le_of_dvd hpos
  rw [← prod_union_inter]
  exact dvd_mul_right _ _

private theorem radical_prod_le (N : ℕ → ℕ) (J : ℕ) (h : ∀ i < J, N i ≠ 0) :
    naturalRadical_1 (∏ i ∈ range J, N i) ≤ ∏ i ∈ range J, naturalRadical_1 (N i) := by
  induction J with
  | zero => simp [naturalRadical_1]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    have h1 : ∏ i ∈ range J, N i ≠ 0 :=
      prod_ne_zero_iff.2 fun i hi => h i (by rw [mem_range] at hi; omega)
    calc _ ≤ naturalRadical_1 (∏ i ∈ range J, N i) * naturalRadical_1 (N J) := radical_mul_le_1 h1 (h J (by omega))
      _ ≤ _ := Nat.mul_le_mul_right _ (ih fun i hi => h i (by omega))

open scoped Classical in
private theorem radical_prod_large_square_bound (N : ℕ → ℕ) (J : ℕ) (hN : ∀ i < J, N i ≠ 0) (P : ℝ)
    (hP : 1 ≤ P) :
    P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} *
        (naturalRadical_1 (∏ i ∈ range J, N i) : ℝ) ≤ ∏ i ∈ range J, (N i : ℝ) := by
  set B := {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  have tangent_size_one_of_height_axioms : ∀ i ∈ range J, 1 ≤ (N i : ℝ) / naturalRadical_1 (N i) := by
    intro i hi
    have hpos := radical_pos_1 (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos), one_mul]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hN i (mem_range.1 hi)))
      (Nat.prod_primeFactors_dvd _)
  have h_loc_18040 : ∀ i ∈ B, P ≤ (N i : ℝ) / naturalRadical_1 (N i) := by
    intro i hi
    obtain ⟨hi, p, hp, hPp, hdvd⟩ := mem_filter.1 hi
    have h_loc_11437 := hN i (mem_range.1 hi)
    have hpos := radical_pos_1 (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    have hle : p * naturalRadical_1 (N i) ≤ N i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h_loc_11437) (prime_mul_radical_dvd h_loc_11437 hp hdvd)
    calc P * naturalRadical_1 (N i) ≤ p * naturalRadical_1 (N i) :=
          mul_le_mul_of_nonneg_right hPp.le (Nat.cast_nonneg _)
      _ ≤ N i := by exact_mod_cast hle
  have hsplit := prod_filter_mul_prod_filter_not (range J)
    (fun i => ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i) (fun i => (N i : ℝ) / naturalRadical_1 (N i))
  have h_mem_588 : 1 ≤ ∏ i ∈ range J with ¬ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i,
      (N i : ℝ) / naturalRadical_1 (N i) :=
    one_le_prod₀ fun i hi => tangent_size_one_of_height_axioms i (mem_filter.1 hi).1
  have h1 : P ^ #B ≤ ∏ i ∈ range J, (N i : ℝ) / naturalRadical_1 (N i) := by
    rw [← hsplit]
    calc P ^ #B = ∏ i ∈ B, P := (prod_const P).symm
      _ ≤ ∏ i ∈ B, (N i : ℝ) / naturalRadical_1 (N i) := prod_le_prod₀ (fun _ _ => by linarith) h_loc_18040
      _ ≤ _ := le_mul_of_one_le_right
          (prod_nonneg fun i hi => le_trans zero_le_one (tangent_size_one_of_height_axioms i (mem_filter.1 hi).1)) h_mem_588
  have hR : (0 : ℝ) < ∏ i ∈ range J, (naturalRadical_1 (N i) : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast radical_pos_1 _
  have h2 : (∏ i ∈ range J, (N i : ℝ) / naturalRadical_1 (N i)) * (naturalRadical_1 (∏ i ∈ range J, N i) : ℝ) ≤
      ∏ i ∈ range J, (N i : ℝ) := by
    rw [prod_div_distrib, div_mul_eq_mul_div, div_le_iff₀ hR]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => Nat.cast_nonneg _)
    exact_mod_cast radical_prod_le N J hN
  exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h2

private theorem abs_eval_le_of_coeff_bound_1 (g : ℤ[X]) (x : ℤ) :
    |((g.eval x : ℤ) : ℝ)| ≤
      (∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)|) * (|(x : ℝ)| + 1) ^ g.natDegree := by
  rw [eval_eq_sum_range, sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h0 := abs_nonneg (x : ℝ)
  calc |(x : ℝ)| ^ i ≤ (|(x : ℝ)| + 1) ^ i := pow_le_pow_left₀ h0 (by linarith) i
    _ ≤ (|(x : ℝ)| + 1) ^ g.natDegree :=
      pow_le_pow_right₀ (by linarith) (by rw [mem_range] at hi; omega)

private theorem abs_coeff_le_of_sum_le (g : ℤ[X]) (S : ℕ)
    (hS : ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| ≤ S) (i : ℕ) :
    |g.coeff i| ≤ (S : ℤ) := by
  by_cases hi : i ≤ g.natDegree
  · have h1 : |(g.coeff i : ℝ)| ≤ ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| :=
      single_le_sum (f := fun i => |(g.coeff i : ℝ)|) (fun _ _ => abs_nonneg _)
        (mem_range.2 (Nat.lt_succ_of_le hi))
    have h2 : ((|g.coeff i| : ℤ) : ℝ) ≤ ((S : ℤ) : ℝ) := by
      push_cast; exact h1.trans hS
    exact_mod_cast h2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    exact Int.natCast_nonneg S

theorem polynomial_prime_factor_estimate : prime_polynomial_bound_9 := by
  intro hbounds h_arg_13430 K h_loc_1568 f hf H hH J m P hP hnz
  classical
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  set l := polynomial_size_bound_6 H with h_arg_1600
  set g : ℤ[X] := integer_polynomial_transform f J l with h_arg_10410
  have hg : (g.map (Int.castRingHom ℚ)).Separable := h_arg_13430 f H J hf hH
  obtain ⟨exists_weighted_homogeneous_monic_relation, hsum⟩ := hbounds f H J l eq_zero_of_rat_mul_integral hH
  set Adj_101 : ℕ := polynomial_family_bound f.natDegree H J l with h_arg_2911
  set D := g.natDegree with h_arg_7868
  set S := ∑ i ∈ range (D + 1), |(g.coeff i : ℝ)| with h_arg_6805
  have h_le_7875 : S ≤ Adj_101 := by
    have e : g.natDegree = J * f.natDegree := exists_weighted_homogeneous_monic_relation
    change ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| ≤ Adj_101
    rw [e]
    exact hsum
  have hcoeff : ∀ i, |g.coeff i| ≤ (Adj_101 : ℤ) := abs_coeff_le_of_sum_le g Adj_101 h_le_7875
  set c : ℕ := K (J * f.natDegree) Adj_101 0 with h_arg_3144
  have hconst :
      (polynomial_family_iteration_bound K f.natDegree H J : ℝ) = Adj_101 * 2 ^ (J * f.natDegree) * c + Adj_101 := by
    simp only [polynomial_family_iteration_bound, h_arg_3144, h_arg_2911, h_arg_1600]; push_cast; ring
  rw [hconst, ← exists_weighted_homogeneous_monic_relation]
  set N : ℕ → ℕ := fun i => (f.eval (m + ((i * l : ℕ) : ℤ))).natAbs with h_arg_2983
  have hN : ∀ i < J, N i ≠ 0 := fun i hi => Int.natAbs_ne_zero.2 (hnz i hi)
  have hgm : g.eval m = ∏ i ∈ range J, f.eval (m + ((i * l : ℕ) : ℤ)) := by
    simp [g, integer_polynomial_transform, eval_prod, eval_comp]
  have h_loc_11898 : (g.eval m).natAbs = ∏ i ∈ range J, N i := by
    rw [hgm]; exact map_prod Int.natAbsHom _ _
  have h_loc_17502 : |((g.eval m : ℤ) : ℝ)| = ∏ i ∈ range J, (N i : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, h_loc_11898]; push_cast; rfl
  have h_loc_18314 : {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
      (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} =
      {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} := by
    apply filter_congr
    intro i _
    simp only [N, ← Int.natCast_dvd, Nat.cast_pow]
  have hlo_102 := radical_prod_large_square_bound N J hN P hP
  rw [← h_loc_17502, ← h_loc_11898] at hlo_102
  rw [h_loc_18314]
  set j := #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  set R := (naturalRadical_1 (g.eval m).natAbs : ℝ) with h_arg_11316
  have hR1 : 1 ≤ R := Nat.one_le_cast.2 (radical_pos_1 _)
  have h_loc_21592 : 0 ≤ P ^ j := pow_nonneg (by linarith) _
  have height_linear_forms_le : |((g.eval m : ℤ) : ℝ)| ≤ S * (|(m : ℝ)| + 1) ^ D := abs_eval_le_of_coeff_bound_1 g m
  have hS0 : (0 : ℝ) ≤ Adj_101 := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  by_cases hm : m = 0
  · subst hm
    have h0 : P ^ j ≤ Adj_101 :=
      calc P ^ j ≤ P ^ j * R := le_mul_of_one_le_right h_loc_21592 hR1
        _ ≤ |((g.eval 0 : ℤ) : ℝ)| := hlo_102
        _ ≤ S * (|((0 : ℤ) : ℝ)| + 1) ^ D := height_linear_forms_le
        _ = S := by simp
        _ ≤ Adj_101 := h_le_7875
    have h1 : (0 : ℝ) ≤ Adj_101 * 2 ^ D * c := by positivity
    simp only [Int.cast_zero, abs_zero, zero_add, one_pow, mul_one]
    linarith
  · set t := |(m : ℝ)| with h_arg_6956
    have ht : 1 ≤ t := by
      rw [h_arg_6956, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have hgne : g.eval m ≠ 0 := by
      rw [hgm]; exact prod_ne_zero_iff.2 fun i hi => hnz i (mem_range.1 hi)
    have hc' : t ^ ((D : ℝ) - 1 - 1 / ((0 : ℕ) + 1 : ℝ)) ≤ (c : ℝ) * R := by
      have := h_loc_1568 g hg Adj_101 0 hcoeff m hm hgne
      have e : g.natDegree = J * f.natDegree := exists_weighted_homogeneous_monic_relation
      rw [e] at this
      rw [exists_weighted_homogeneous_monic_relation]
      exact this
    set u := t ^ ((D : ℝ) - 1 - 1) with h_arg_6372
    have hu' : t ^ ((D : ℝ) - 1 - 1 / ((0 : ℕ) + 1 : ℝ)) = u := by
      rw [h_arg_6372]; norm_num
    rw [hu'] at hc'
    have hu : 0 < u := Real.rpow_pos_of_pos (by linarith) _
    have h_loc_6324 : t ^ D = u * t ^ 2 := by
      rw [h_arg_6372, ← Real.rpow_natCast, ← Real.rpow_natCast t 2, ← Real.rpow_add (by linarith)]
      congr 1; ring
    have h2t : (t + 1) ^ D ≤ 2 ^ D * t ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) D
    have hA : 0 ≤ (Adj_101 : ℝ) * 2 ^ D * t ^ 2 := by positivity
    have main : P ^ j * R ≤ Adj_101 * 2 ^ D * c * t ^ 2 * R :=
      calc P ^ j * R ≤ |((g.eval m : ℤ) : ℝ)| := hlo_102
        _ ≤ S * (t + 1) ^ D := height_linear_forms_le
        _ ≤ Adj_101 * (t + 1) ^ D := mul_le_mul_of_nonneg_right h_le_7875 (by positivity)
        _ ≤ Adj_101 * (2 ^ D * t ^ D) := mul_le_mul_of_nonneg_left h2t hS0
        _ = Adj_101 * 2 ^ D * t ^ 2 * u := by rw [h_loc_6324]; ring
        _ ≤ Adj_101 * 2 ^ D * t ^ 2 * (c * R) := mul_le_mul_of_nonneg_left hc' hA
        _ = Adj_101 * 2 ^ D * c * t ^ 2 * R := by ring
    have differential_valuation_estimate_1 : P ^ j ≤ Adj_101 * 2 ^ D * c * t ^ 2 :=
      le_of_mul_le_mul_right main (by linarith)
    have height_pair_one : t ^ 2 ≤ (t + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hB : (0 : ℝ) ≤ Adj_101 * 2 ^ D * c := by positivity
    calc P ^ j ≤ Adj_101 * 2 ^ D * c * t ^ 2 := differential_valuation_estimate_1
      _ ≤ Adj_101 * 2 ^ D * c * (t + 1) ^ 2 := mul_le_mul_of_nonneg_left height_pair_one hB
      _ ≤ (Adj_101 * 2 ^ D * c + Adj_101) * (t + 1) ^ 2 := by nlinarith

end Corollaries_1.power_nonresonance
