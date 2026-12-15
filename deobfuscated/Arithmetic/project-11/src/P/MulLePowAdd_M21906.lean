import P.HomCongruenceOfTraceNondegenerate_M06896
import P.SetLintegralLeMulOfSubset_M06157
import P.UniformParameterBoundsMono_M67618

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith

section valuation_extension_condition_2
variable {X x z a b : ℕ}

private theorem mul_le_pow_add_1 (h : x ≤ X ^ a) (h' : z ≤ X ^ b) : x * z ≤ X ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add X a b).symm

private theorem pow_le_pow_mul (h : x ≤ X ^ a) (k : ℕ) : x ^ k ≤ X ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul X a k).symm

private theorem le_pow_of_le_pow_of_le_1 (hX : 2 ≤ X) (h : x ≤ X ^ a) (hab : a ≤ b) : x ≤ X ^ b :=
  h.trans (Nat.pow_le_pow_right (by omega) hab)

private theorem add_le_pow_succ (hX : 2 ≤ X) (h : x ≤ X ^ a) (h' : z ≤ X ^ b) (hab : b ≤ a) :
    x + z ≤ X ^ (a + 1) := by
  have h₁ := le_pow_of_le_pow_of_le_1 hX h' hab
  have h₂ : 2 * X ^ a ≤ X ^ (a + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hX
  omega

private theorem add_one_le_pow_succ (hX : 2 ≤ X) (h : x ≤ X ^ a) : x + 1 ≤ X ^ (a + 1) :=
  add_le_pow_succ hX h (b := 0) (by simp) (Nat.zero_le a)

private theorem le_pow_of_two_le_base (hX : 2 ≤ X) (h : x ≤ 2 ^ a) : x ≤ X ^ a :=
  h.trans (Nat.pow_le_pow_left hX a)

end valuation_extension_condition_2

private theorem pairing_degree_le_pow_1 (k : ℕ) : ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k ≤ (k + 2) ^ 23 := by
  have hX : 2 ≤ k + 2 := by omega
  have h₁ : k + 1 ≤ (k + 2) ^ 1 := by simp
  have h₂ : k + 2 ≤ (k + 2) ^ 1 := by simp
  have hR : ArithmeticCoefficients.homogeneous_extension_degree_bound k k ≤ (k + 2) ^ 14 := by
    unfold ArithmeticCoefficients.homogeneous_extension_degree_bound
    exact le_pow_of_le_pow_of_le_1 hX (mul_le_pow_add_1 (mul_le_pow_add_1
      (le_pow_of_two_le_base hX (show 128 ≤ 2 ^ 7 by norm_num)) (pow_le_pow_mul h₂ 2))
      (pow_le_pow_mul h₂ 5))
      (by norm_num)
  have hN : ArithmeticCoefficients.fueter_polya_degree_bound_2 k ≤ (k + 2) ^ 9 := by
    unfold ArithmeticCoefficients.fueter_polya_degree_bound_2
    exact le_pow_of_le_pow_of_le_1 hX (mul_le_pow_add_1 (le_pow_of_two_le_base hX (show 16 ≤ 2 ^ 4 by norm_num))
      (pow_le_pow_mul h₂ 5)) (by norm_num)
  have hT : ArithmeticCoefficients.pairing_degree_bound k ≤ (k + 2) ^ 7 := by
    unfold ArithmeticCoefficients.pairing_degree_bound
    exact le_pow_of_le_pow_of_le_1 hX (mul_le_pow_add_1 (le_pow_of_two_le_base hX (show 16 ≤ 2 ^ 4 by norm_num))
      (pow_le_pow_mul h₁ 3)) (by norm_num)
  have hS : ArithmeticCoefficients.homogeneous_extension_degree_bound k k + ArithmeticCoefficients.fueter_polya_degree_bound_2 k +
      ArithmeticCoefficients.pairing_degree_bound k ≤ (k + 2) ^ 16 :=
    add_le_pow_succ hX (add_le_pow_succ hX hR hN (by norm_num)) hT (by norm_num)
  unfold ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds
  exact le_pow_of_le_pow_of_le_1 hX (mul_le_pow_add_1 (mul_le_pow_add_1
    (le_pow_of_two_le_base hX (show 32 ≤ 2 ^ 5 by norm_num)) (pow_le_pow_mul h₁ 2)) hS) (by norm_num)

private theorem prime_level_square_le {b v : ℕ} (wed_100 : 2 ≤ v) (hb : b ≤ 30 * v ^ 5) :
    PrimeSumEstimates.local_log_prime_level_bound b ^ 2 ≤ 85 * v := by
  have h₁ : v ^ 5 ≤ 2 ^ (v * 5) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5).trans_eq (pow_mul 2 v 5).symm
  have h₂ : 6 * b ≤ 2 ^ (8 + v * 5) := by
    rw [pow_add]
    have : 6 * b ≤ 256 * v ^ 5 := by omega
    exact this.trans (Nat.mul_le_mul_left _ h₁)
  have := PrimeSumEstimates.prime_level_sq_le h₂
  omega

private theorem prime_power_bound_le_pow {X v c n E : ℕ} (wed_100 : 2 ≤ v) (h_le_8802 : v ≤ X)
    (hc : c ≤ 30 * v ^ 4) (hn : n ≤ v) (hE : E ≤ X ^ (3136 * v)) :
    PrimeSumEstimates.prime_power_bound_1 c n E ≤ X ^ (400000 * v ^ 8) := by
  have hX : 2 ≤ X := wed_100.trans h_le_8802
  have uniform_point_valuation_bound : c * n ≤ 30 * v ^ 5 :=
    (Nat.mul_le_mul hc hn).trans_eq (by ring)
  have hd := prime_level_square_le wed_100 uniform_point_valuation_bound
  have hl : Nat.log 2 n + 2 ≤ 2 * v := by have := Nat.log_le_self 2 n; omega
  have e₁ : c * (Nat.log 2 n + 2) * n ^ 2 * PrimeSumEstimates.local_log_prime_level_bound (c * n) ^ 2 ≤ 5100 * v ^ 8 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hl) (Nat.pow_le_pow_left hn 2)) hd).trans_eq
      (by ring)
  have h_le_6138 : v ≤ X ^ 1 := by simpa using h_le_8802
  have h_le_6745 : n ≤ X ^ 1 := by simpa using hn.trans h_le_8802
  have h₁ : 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * PrimeSumEstimates.local_log_prime_level_bound (c * n) ^ 2) ≤
      X ^ (2 + 5100 * v ^ 8) :=
    mul_le_pow_add_1 (le_pow_of_two_le_base hX (show 4 ≤ 2 ^ 2 by norm_num))
      (le_pow_of_two_le_base hX (Nat.pow_le_pow_right two_pos e₁))
  have hd' : PrimeSumEstimates.local_log_prime_level_bound (c * n) ^ 2 ≤ X ^ (7 + 1) :=
    hd.trans (mul_le_pow_add_1 (le_pow_of_two_le_base hX (show 85 ≤ 2 ^ 7 by norm_num)) h_le_6138)
  have h_le_4431 : v ^ 5 ≤ X ^ (1 * 5) := pow_le_pow_mul h_le_6138 5
  have h_le_2991 : c * n ≤ X ^ (5 + 1 * 5) :=
    uniform_point_valuation_bound.trans (mul_le_pow_add_1 (le_pow_of_two_le_base hX (show 30 ≤ 2 ^ 5 by norm_num)) h_le_4431)
  have h₂ : 128 * n ^ 3 * PrimeSumEstimates.local_log_prime_level_bound (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
      X ^ (12600 * v) :=
    le_pow_of_le_pow_of_le_1 hX (mul_le_pow_add_1 (mul_le_pow_add_1 (mul_le_pow_add_1 (mul_le_pow_add_1
      (le_pow_of_two_le_base hX (show 128 ≤ 2 ^ 7 by norm_num)) (pow_le_pow_mul h_le_6745 3)) hd')
      (pow_le_pow_mul h_le_2991 4)) (pow_le_pow_mul hE 4)) (by omega)
  have e₂ : 12600 * v * (c * n) ≤ 378000 * v ^ 6 :=
    (Nat.mul_le_mul_left _ uniform_point_valuation_bound).trans_eq (by ring)
  have h₃ := le_pow_of_le_pow_of_le_1 hX (pow_le_pow_mul h₂ (c * n)) e₂
  have h_le_8071 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_4486 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold PrimeSumEstimates.prime_power_bound_1
  exact le_pow_of_le_pow_of_le_1 hX (mul_le_pow_add_1 h₁ h₃) (by omega)

private theorem log_count_le_pow {X v n m : ℕ} (wed_100 : 2 ≤ v) (h_le_8802 : v ≤ X) (hn : n ≤ v)
    (hm : m ≤ X ^ (1000000 * v ^ 8)) :
    PrimeSumEstimates.log_count_bound n m ≤ X ^ (816200000000000 * v ^ 9) := by
  have hX : 2 ≤ X := wed_100.trans h_le_8802
  have h_le_5492 : v ^ 2 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_4486 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hn2 : n ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hn 2
  have h₁ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2) ≤ X ^ (700000000 * v ^ 8) :=
    le_pow_of_le_pow_of_le_1 hX (mul_le_pow_add_1 (pow_le_pow_mul (mul_le_pow_add_1
      (le_pow_of_two_le_base hX (show 100 ≤ 2 ^ 7 by norm_num)) (pow_le_pow_mul hm 3)) 200)
      (pow_le_pow_mul (le_pow_of_two_le_base hX (show 3 ≤ 2 ^ 2 by norm_num)) _)) (by omega)
  have ho : E.PrimeResidueEstimates.residue_index n * 530 ≤ 1166000 * v := by
    unfold E.PrimeResidueEstimates.residue_index max_with_floor_ten
    omega
  have e : 700000000 * v ^ 8 * (E.PrimeResidueEstimates.residue_index n * 530) ≤ 816200000000000 * v ^ 9 :=
    (Nat.mul_le_mul_left _ ho).trans_eq (by ring)
  unfold PrimeSumEstimates.log_count_bound
  exact le_pow_of_le_pow_of_le_1 hX (pow_le_pow_mul h₁ _) e

private theorem pairing_degree_product_le_pow {y s n k : ℕ} (hs : s ≤ y) (hn : n ≤ y) (hyk : y ≤ k) :
    (PrimeSumEstimates.prime_residue_bound_of_binary_bound PrimeSumEstimates.log_count_bound (y ^ 2 + 1) s n (ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds
        k) + 1) * ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k ≤
      (k + 2) ^ (y + 2) ^ 100 := by
  set X := k + 2 with h_loc_21112
  set v := y + 2 with h_arg_12360
  have hX : 2 ≤ X := by omega
  have wed_100 : 2 ≤ v := by omega
  have h_le_8802 : v ≤ X := by omega
  have hK := pairing_degree_le_pow_1 k
  rw [← h_loc_21112] at hK
  have h_le_5589 : v ≤ v ^ 6 := Nat.le_self_pow (by norm_num) v
  have h_le_2769 : v ^ 6 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_8071 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_4486 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have h_le_2143 : v ^ 8 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_1403 : 1 ≤ v ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hA : (4 * s + 2) * (y ^ 2 + 1) ≤ 6 * v ^ 3 :=
    (Nat.mul_le_mul (show 4 * s + 2 ≤ 6 * v by omega)
      (show y ^ 2 + 1 ≤ v ^ 2 by nlinarith)).trans_eq
      (by ring)
  have hc : (2 * s + 3) * ((4 * s + 2) * (y ^ 2 + 1)) ≤ 30 * v ^ 4 :=
    (Nat.mul_le_mul (show 2 * s + 3 ≤ 5 * v by omega) hA).trans_eq (by ring)
  have hk₁ : 1000 * ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k ^ 8 ≤ X ^ (10 + 23 * 8) :=
    mul_le_pow_add_1 (le_pow_of_two_le_base hX (show 1000 ≤ 2 ^ 10 by norm_num)) (pow_le_pow_mul hK 8)
  have hY : 2 * (1000 * ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k ^ 8) + 2 ≤ X ^ 196 :=
    le_pow_of_le_pow_of_le_1 hX (add_le_pow_succ hX (mul_le_pow_add_1 (show 2 ≤ X ^ 1 by simpa using hX) hk₁)
      (show 2 ≤ X ^ 1 by simpa using hX) (by norm_num)) (by norm_num)
  set k₁ := 1000 * ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k ^ 8 with h_arg_4418
  set a₁ := (4 * s + 2) * (y ^ 2 + 1) with h_arg_10469
  have eT : 196 * ((4 * s + 14) * ((2 * s + 3) * a₁ * n) + 10 * (s + 2)) ≤ 109760 * v ^ 6 := by
    have : (4 * s + 14) * ((2 * s + 3) * a₁ * n) ≤ 540 * v ^ 6 :=
      (Nat.mul_le_mul (show 4 * s + 14 ≤ 18 * v by omega) (Nat.mul_le_mul (Nat.mul_le_mul
        (show 2 * s + 3 ≤ 5 * v by omega) hA) (show n ≤ v by omega))).trans_eq (by ring)
    omega
  have hT : weighted_order_bound.log_card_bound a₁ s n k₁ ≤ X ^ (109760 * v ^
      6) := by
    unfold weighted_order_bound.log_card_bound
    exact le_pow_of_le_pow_of_le_1 hX (pow_le_pow_mul hY _) eT
  have hE : PrimeSumEstimates.residue_level_bound s k₁ ≤ X ^ (3136 * v) := by
    unfold PrimeSumEstimates.residue_level_bound
    exact le_pow_of_le_pow_of_le_1 hX (pow_le_pow_mul hY _) (by omega)
  have hD := prime_power_bound_le_pow (n := n) wed_100 h_le_8802 hc (by omega) hE
  have hm : (weighted_order_bound.log_card_bound a₁ s n k₁ + 1) *
      PrimeSumEstimates.prime_power_bound_1 ((2 * s + 3) * a₁) n (PrimeSumEstimates.residue_level_bound s k₁) ^ 2 ≤
      X ^ (1000000 * v ^ 8) :=
    le_pow_of_le_pow_of_le_1 hX (mul_le_pow_add_1 (add_one_le_pow_succ hX hT) (pow_le_pow_mul hD 2)) (by omega)
  have hL := log_count_le_pow (n := n) wed_100 h_le_8802 (by omega) hm
  have hloc : PrimeSumEstimates.prime_level_bound_of_quaternary_bound (PrimeSumEstimates.prime_power_level_bound PrimeSumEstimates.log_count_bound) a₁ s n k₁ ≤
      X ^ (817000000000000 * v ^ 9) := by
    unfold PrimeSumEstimates.prime_level_bound_of_quaternary_bound PrimeSumEstimates.prime_power_level_bound
    exact le_pow_of_le_pow_of_le_1 hX (mul_le_pow_add_1 (add_one_le_pow_succ hX hL) hT) (by omega)
  have hB : PrimeSumEstimates.prime_residue_bound_of_binary_bound PrimeSumEstimates.log_count_bound (y ^ 2 + 1) s n
      (ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k) ≤
      X ^ (1636000000000000 * v ^ 9) := by
    change (10 ^ 4 * ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k ^ 8 *
      (PrimeSumEstimates.prime_level_bound_of_quaternary_bound (PrimeSumEstimates.prime_power_level_bound PrimeSumEstimates.log_count_bound) a₁ s n k₁ + 1)) ^ 2 ≤ _
    exact le_pow_of_le_pow_of_le_1 hX (pow_le_pow_mul (mul_le_pow_add_1 (mul_le_pow_add_1
      (le_pow_of_two_le_base hX (show 10 ^ 4 ≤ 2 ^ 14 by norm_num)) (pow_le_pow_mul hK 8))
      (add_one_le_pow_succ hX hloc)) 2) (by omega)
  have hfin : 2 ^ 51 * v ^ 9 ≤ v ^ 100 :=
    calc 2 ^ 51 * v ^ 9 ≤ v ^ 91 * v ^ 9 := Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left wed_100 51).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = v ^ 100 := by ring
  norm_num at hfin
  exact le_pow_of_le_pow_of_le_1 hX (mul_le_pow_add_1 (add_one_le_pow_succ hX hB) hK) (by omega)

private theorem le_monotone_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : b ≤ G b := by
  have h : b ≤ power_growth_bound a b := by
    unfold power_growth_bound
    exact (show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)
  exact h.trans (hG.2 b)

private theorem le_iterate_of_le_1 {G : ℕ → ℕ} (h : ∀ b, b ≤ G b) : ∀ m b, b ≤ G^[m] b
  | 0, _ => le_rfl
  | m + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (le_iterate_of_le_1 h m b).trans (h _)

private theorem pow_le_generator_step {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (y : ℕ) :
    (y + 2) ^ 100 ≤ G' y := by
  have h₁ : (y + 2) ^ 100 ≤ power_growth_bound a y := by
    unfold power_growth_bound
    exact (Nat.pow_le_pow_left (show y + 2 ≤ a + y + 2 by omega) 100).trans
      (Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)))
  have h₂ : G y ≤ G^[9] y := by
    rw [Function.iterate_succ_apply]
    exact le_iterate_of_le_1 (le_monotone_majorant h.1) 8 _
  exact h₁.trans ((h.1.2 y).trans (h₂.trans (h.2 y)))

private theorem square_add_one_le_pairing_degree {y k : ℕ} (hyk : y ≤ k) : y ^ 2 + 1 ≤
    ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k := by
  have hS : 1 ≤ ArithmeticCoefficients.homogeneous_extension_degree_bound k k + ArithmeticCoefficients.fueter_polya_degree_bound_2 k +
      ArithmeticCoefficients.pairing_degree_bound k := by
    have : 0 < ArithmeticCoefficients.pairing_degree_bound k :=
        by unfold ArithmeticCoefficients.pairing_degree_bound; positivity
    omega
  have h : (k + 1) ^ 2 ≤ ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k := by
    unfold ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds
    calc (k + 1) ^ 2 = 1 * (k + 1) ^ 2 * 1 := by ring
      _ ≤ 32 * (k + 1) ^ 2 * (ArithmeticCoefficients.homogeneous_extension_degree_bound     k k +
          ArithmeticCoefficients.fueter_polya_degree_bound_2 k + ArithmeticCoefficients.pairing_degree_bound     k) := by
            gcongr; omega
  exact le_trans (by nlinarith) h

theorem natural_number_bound : nat_growth_condition := by
  unfold nat_growth_condition IntegralMatrixWitness uniform_parameter_bounds_by_powers
  intro pullback_snd_point_property pass a G G' step d ι κ _ _ n s y k hy hyk hn
  have hι : Fintype.card ι ≤ y := by omega
  have hκ : Fintype.card κ ≤ y := by omega
  have hd : d ≤ y := by omega
  have hny : n ≤ y := by omega
  have hs : s ≤ y := by omega
  have h_le_8571 : k ≤ ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k := (Nat.le_self_pow
      (by norm_num) k).trans (ArithmeticCoefficients.square_le_pairing_degree_bound k)
  have hA := square_add_one_le_pairing_degree hyk
  have height_bound_prod : ∀ {α : Type} [Fintype α], Fintype.card α ≤ y →
      Fintype.card (α × Fin d) ≤ y ^ 2 + 1 := fun {α} _ h => by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul h hd]
  have hC := pullback_snd_point_property (ι × Fin d) (κ × Fin d) Unit n s (y ^ 2 + 1)
      (ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k) (height_bound_prod hι) (height_bound_prod hκ)
    (by rw [Fintype.card_unit]; omega) (by omega) hA hn (hny.trans (hyk.trans h_le_8571))
    (hs.trans (hyk.trans h_le_8571))
  have hO := pass.2 d ι κ n s k _ _ (hι.trans hyk) (hκ.trans hyk) (hd.trans hyk) hn (hny.trans hyk)
    (hs.trans hyk) hC
  have hB := (pairing_degree_product_le_pow hs hny hyk).trans
    (Nat.pow_le_pow_right (by omega) (pow_le_generator_step step y))
  have pos : 0 < ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k := by
    unfold ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds ArithmeticCoefficients.fueter_polya_degree_bound_2
    positivity
  exact EffectiveSubspace_1.uniform_parameter_bounds_mono_1 hO
    ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pos).trans hB)) hB

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
