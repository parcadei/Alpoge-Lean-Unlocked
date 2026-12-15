module

public import P.NumberFieldExtensionProperty_M49231

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private lemma lattice_pair_sum_const {m : ℕ} (hm : m ≠ 0) (c : ℝ) :
    lattice_pair_sum m (fun _ _ => c) = c := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [lattice_pair_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

private lemma lattice_pair_sum_mono {m : ℕ} {φ ψ : ℤ → ℤ → ℝ} (h : ∀ A B, φ A B ≤ ψ A B) :
    lattice_pair_sum m φ ≤ lattice_pair_sum m ψ := by
  unfold lattice_pair_sum
  gcongr with a _ b _
  exact h _ _

private lemma lattice_pair_sum_nonneg {m : ℕ} {φ : ℤ → ℤ → ℝ} (h : ∀ A B, 0 ≤ φ A B) :
    0 ≤ lattice_pair_sum m φ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _) (by positivity)

private lemma lattice_pair_sum_const_mul (m : ℕ) (c : ℝ) (φ : ℤ → ℤ → ℝ) :
    lattice_pair_sum m (fun A B => c * φ A B) = c * lattice_pair_sum m φ := by
  simp only [lattice_pair_sum, ← Finset.mul_sum, mul_div_assoc]

private lemma prop_indicator_nonneg (P : Prop) : 0 ≤ prop_indicator P := by
  unfold prop_indicator
  split_ifs <;> norm_num

private lemma prime_power_weight_sum (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    arithmetic_count_weight f (p ^ e) = lattice_pair_sum (p ^ (6 * e)) fun A B =>
      (prime_power_residue p e A B : ℝ) * prime_power_weight f p e A B ^ ((5 : ℝ) / 6) := by
  have h_loc_25190 (A B : ℤ) : integer_pair_expression (p ^ e) A B = prime_power_residue p e A B := by
    rw [integer_pair_expression, hp.factorization_pow, Finsupp.prod_single_index]
    simp [prime_power_residue]
  have eval_weighted_homogeneous_smul_1 (A B : ℤ) : counting_estimate f (p ^ e) A B = prime_power_weight f p e A B := by
    rw [counting_estimate, hp.factorization_pow, Finsupp.prod_single_index]
    simp [prime_power_weight]
  simp only [arithmetic_count_weight, h_loc_25190, eval_weighted_homogeneous_smul_1]
  rw [show (p ^ e) ^ 6 = p ^ (6 * e) by ring]

private lemma small_prime_weighted_residue_eq_indicator_mul (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (five_le_prime_1 : p < 5)
    (k : ℕ) (A B : ℤ) :
    (prime_power_residue p (k + 2) A B : ℝ) * prime_power_weight f p (k + 2) A B ^ ((5 : ℝ) / 6) =
      prop_indicator (weierstrass_invariant A B ≠ 0 ∧ prime_pair_condition p A B ∧ modular_pair_count p A B = k) *
        ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) := by
  have hs : prime_pair_condition_2 p A B := Or.inl five_le_prime_1
  have ht : local_prime_count p A B = 0 := by simp [local_prime_count, five_le_prime_1]
  have eval_weighted_homogeneous_smul_1 : prime_power_weight f p (k + 2) A B = (p : ℝ) ^ k / (p : ℝ) ^ f p A B := by
    simp [prime_power_weight, five_le_prime_1]
  rw [eval_weighted_homogeneous_smul_1, prime_power_residue, prop_indicator, local_prime_bound_1, ht, Nat.sub_zero]
  split_ifs <;> first | omega | simp_all

theorem small_prime_lattice_sum_formula : small_prime_lattice_sum_condition := by
  intro hd f p hp
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have five_le_prime_1 : p < 5 := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnn (k : ℕ) (A B : ℤ) : 0 ≤ prop_indicator (weierstrass_invariant A B ≠ 0 ∧ prime_pair_condition p A B ∧
      modular_pair_count p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) :=
    mul_nonneg (prop_indicator_nonneg _) (by positivity)
  refine ⟨?_, fun k => ?_, fun k => ⟨lattice_pair_sum_nonneg (hnn k), ?_⟩, ?_⟩
  · conv_lhs => rw [← pow_one p]
    rw [prime_power_weight_sum f hprime]
    have h (A B : ℤ) : (prime_power_residue p 1 A B : ℝ) * prime_power_weight f p 1 A B ^ ((5 : ℝ) / 6) = -1 := by
      simp [prime_power_residue, prime_power_weight, prime_pair_condition_2, five_le_prime_1]
    simp only [h]
    exact lattice_pair_sum_const (pow_ne_zero _ hprime.ne_zero) _
  · rw [prime_power_weight_sum f hprime, prime_local_weight]
    congr 1
    funext A B
    exact small_prime_weighted_residue_eq_indicator_mul f five_le_prime_1 k A B
  · have exists_ad_nilpotent_eigenvector_of_row_pairings (A B : ℤ) : prop_indicator (weierstrass_invariant A B ≠ 0 ∧ prime_pair_condition p A B ∧
          modular_pair_count p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) ≤
        ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) *
          prop_indicator (prime_pair_condition p A B ∧ (p : ℤ) ^ k ∣ weierstrass_invariant A B) := by
      unfold prop_indicator
      split_ifs with h1 h2
      · rw [mul_one, one_mul]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_self (by positivity) (one_le_pow₀ hp1.le)) (by norm_num)
      · exact absurd ⟨h1.2.1, h1.2.2 ▸ padicValInt_dvd _⟩ h2
      · rw [zero_mul, mul_one]
        positivity
      · simp
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (p : ℝ) ^ k * (p : ℝ) ^ (-(k : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      ring_nf
    calc prime_local_weight f p k
        ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * lattice_pair_sum (p ^ (6 * (k + 2))) fun A B =>
            prop_indicator (prime_pair_condition p A B ∧ (p : ℤ) ^ k ∣ weierstrass_invariant A B) := by
          rw [← lattice_pair_sum_const_mul]
          exact lattice_pair_sum_mono exists_ad_nilpotent_eigenvector_of_row_pairings
      _ ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * ((p : ℝ) ^ 12 / (p : ℝ) ^ k) := by
          gcongr
          exact hd p hp k _ (by omega)
      _ = (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6) := by
          rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
          field_simp
  · have hm : 1 < p ^ (6 * (0 + 2)) := Nat.one_lt_pow (by norm_num) hprime.one_lt
    have h31 : weierstrass_invariant 1 1 = 31 := by norm_num [weierstrass_invariant]
    have h_loc_10644 : prime_pair_condition p 1 1 := by
      rcases hp with rfl | rfl <;> norm_num [prime_pair_condition]
    have h_loc_11950 : modular_pair_count p 1 1 = 0 := by
      rw [modular_pair_count, h31]
      exact padicValInt.eq_zero_of_not_dvd (by rcases hp with rfl | rfl <;> norm_num)
    refine div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _)
      ⟨1, Finset.mem_range.2 hm, Finset.sum_pos' (fun _ _ => hnn _ _ _)
        ⟨1, Finset.mem_range.2 hm, ?_⟩⟩) (by positivity)
    have hD : weierstrass_invariant 1 1 ≠ 0 := by rw [h31]; norm_num
    simp only [Nat.cast_one, prop_indicator, hD, h_loc_10644, h_loc_11950, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, one_mul]
    positivity

end Corollaries_1.ConductorCount_1
