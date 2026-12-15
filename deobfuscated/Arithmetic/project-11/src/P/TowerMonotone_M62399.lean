import P.ModelLiftingPrinciples_M62208
import P.PrimeRootCountLe_M68020

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V Polynomial _root_.AbcStatement_1 w_arith.V.EffectiveForm_1 MonicRootMultiset

namespace MvPolynomialIntegrality_2

theorem self_le_tower (h y : ℕ) : y ≤ tower_1 h y := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem four_dimensional_moment_bound {x a : ℕ} (h : 2 ^ (x + 3) ≤ a) :
    (tower_1 2 x * tower_1 2 x).factorial * tower_1 2 x ^ tower_1 2 x + 1 ≤ tower_1 2 a := by
  have hB : tower_1 2 x ^ 5 ≤ 2 ^ a := by
    change (2 ^ 2 ^ x) ^ 5 ≤ _
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by rw [pow_add] at h; omega)
  have h₂ : 2 ≤ tower_1 2 x := Nat.le_self_pow (Nat.two_pow_pos x).ne' 2
  change _ ≤ 2 ^ 2 ^ a
  generalize tower_1 2 x = B at hB h₂
  have h₃ : B * (2 * (B * B) + B) < B ^ 5 := by
    have h₄ : 4 ≤ B * B := by nlinarith
    rw [show B ^ 5 = B * (B * B * (B * B)) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
  calc (B * B).factorial * B ^ B ≤ (B * B) ^ (B * B) * B ^ B :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    _ = B ^ (2 * (B * B) + B) := by rw [pow_add, pow_mul B 2, sq]
    _ ≤ (2 ^ B) ^ (2 * (B * B) + B) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ < 2 ^ 2 ^ a := by rw [← pow_mul]; exact Nat.pow_lt_pow_right one_lt_two (h₃.trans_le hB)

theorem height_parameter_estimate_1 {g k a : ℕ} {J : ℝ} (h4 : 4 * (g + 1) ≤ a) (hk : k * (2 * (g + 1)) ≤ a)
    (blo_104 : (a : ℝ) ≤ J) :
    (k : ℝ) * Real.exp (2 * J / a) ≤ Real.exp (J / (g + 1)) := by
  have h_loc_16021 : 0 ≤ J := (Nat.cast_nonneg a).trans blo_104
  have h_loc_2751 : (4 * (g + 1) : ℝ) ≤ a := by exact_mod_cast h4
  have hk' : (k * (2 * (g + 1)) : ℝ) ≤ a := by exact_mod_cast hk
  have ha : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) h_loc_2751
  rw [show J / (g + 1) = J / (2 * (g + 1)) + J / (2 * (g + 1)) by field_simp; ring, Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
  · have h : (k : ℝ) ≤ J / (2 * (g + 1)) := by rw [le_div_iff₀ (by positivity)]; exact hk'.trans blo_104
    linarith [Real.add_one_le_exp (J / (2 * (g + 1)))]
  · rw [div_le_div_iff₀ ha (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h_loc_2751 h_loc_16021]

theorem tower_monotone (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : tower_1 h x ≤ tower_1 h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem packing_bound_le_pow_two (x : ℕ) : tower_1 4 (10 ^ 7 * (2 ^ x) ^ 6) ≤ tower_1 5 (6 * x + 24) := by
  have h : ∀ y, tower_1 5 y = tower_1 4 (2 ^ y) := fun _ => rfl
  rw [h, pow_add, mul_comm 6 x, pow_mul, mul_comm]
  exact tower_monotone 4 (Nat.mul_le_mul_left _ (by norm_num))

end MvPolynomialIntegrality_2

open MvPolynomialIntegrality_2 in
theorem number_field_absolute_value_estimate_2 : absolute_value_comparison_19 := by
  intro h_le_66 h_le_8086 h_loc_3178 projective_scalar_extension g n m π J T hn blo_104 hm h_loc_10918 hT
  classical
  replace blo_104 := (Nat.cast_le.2 (packing_bound_le_pow_two ((g + 4) ^ 4))).trans blo_104
  have family : ∀ d ≤ n + 1, ∃ (Φ : Type) (_ : Fintype Φ) (ξ : Φ → MvPolynomial (Fin d) ℤ),
      d + Fintype.card Φ ≤ 2 ^ (g + 4) ^ 4 ∧ (∀ i, Bounded_1 (2 ^ 2 ^ (g + 4) ^ 4) (ξ i)) ∧
        variables_and_bounded_linear_forms (tower_1 2 ((g + 4) ^ 2)) (n + 1) ξ := fun d hd => by
    obtain ⟨Φ, _, ξ, h₁, h₂, h₃⟩ := h_le_8086 (g + 1) d (by omega)
    exact ⟨Φ, _, ξ, h₁, h₂, h₃.1, fun lam hl => h₃.2 lam fun a => (hl a).trans (by omega)⟩
  have hy : 4 ^ 2 ≤ (g + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hny : (n + 1) * (n + 2) ≤ (g + 4) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hS : (2 : ℝ) ^ (g + 4) ^ 2 = ((2 ^ (g + 4) ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hS] at hT ⊢
  rw [show (g + 4) ^ 4 = (g + 4) ^ 2 * (g + 4) ^ 2 by ring] at blo_104 family
  clear hS
  generalize (g + 4) ^ 2 = y at blo_104 family hT hy hny ⊢
  have hnB : n < tower_1 2 y := lt_of_lt_of_le (by nlinarith) (self_le_tower _ _)
  have hκ := four_dimensional_moment_bound (Nat.pow_le_pow_right two_pos (show y + 3 ≤ y * y by nlinarith))
  have h_loc_15676 : 2 ^ (y + (y + 1)) ≤ 2 ^ (y * y) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have hc₀ : 0 < 2 ^ y := Nat.two_pow_pos y
  have hyc : y < 2 ^ y := Nat.lt_two_pow_self
  rw [pow_add, pow_succ] at h_loc_15676
  generalize 2 ^ (y * y) = a at blo_104 family hκ h_loc_15676
  generalize tower_1 2 y = B at hκ hnB family
  generalize 2 ^ y = c at hT h_loc_15676 hc₀ hyc ⊢
  have hk : (n + 1) * (n + 2) * (2 * c) ≤ a := le_trans (Nat.mul_le_mul (by omega) (by omega)) h_loc_15676
  have h4 : 4 * c ≤ a := le_trans (Nat.mul_le_mul (by omega) (by omega)) h_loc_15676
  have hc : (n + 1) * (c + 1) ≤ a := le_trans (Nat.mul_le_mul (by nlinarith) (by omega)) hk
  have h_loc_18771 : ((tower_1 2 a : ℕ) : ℝ) ≤ J := by
    have h₁ : a ≤ 10 ^ 7 * a ^ 6 := (Nat.le_self_pow (by norm_num) a).trans
        (Nat.le_mul_of_pos_left _ (by norm_num))
    have h₂ : tower_1 2 a ≤ tower_1 4 (10 ^ 7 * a ^ 6) := tower_monotone 2 (h₁.trans (self_le_tower 2 _))
    exact le_trans (Nat.cast_le.2 h₂) blo_104
  have haJ : (a : ℝ) ≤ J := le_trans (Nat.cast_le.2 (self_le_tower 2 a)) h_loc_18771
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by exact_mod_cast (show 1 ≤ a by omega)) haJ
  have h_loc_16021 : (0 : ℝ) ≤ J := zero_le_one.trans hJ1
  have h_loc_10617 : ((m * (B * B).factorial : ℕ) : ℝ) ≤ Real.exp (2 * J) := by
    have h₁ : (B * B).factorial ≤ (B * B).factorial * B ^ B :=
        Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have h₂ : (((B * B).factorial : ℕ) : ℝ) ≤ J := le_trans (Nat.cast_le.2 (by omega)) h_loc_18771
    rw [two_mul, Real.exp_add, Nat.cast_mul]
    exact mul_le_mul h_loc_10918 (by linarith [Real.add_one_le_exp J]) (Nat.cast_nonneg _)
        (Real.exp_pos _).le
  set P : Finset ℚ[X] := T.image fun t => minpoly ℚ t with hP
  have key : ∀ p ∈ P, p.Monic ∧ p.natDegree ≤ n + 1 ∧
      (∀ i, ((p.coeff i).num : ℚ) = p.coeff i ∧ |((p.coeff i).num : ℝ)| ≤
          Real.exp ((n + 1) * (c * J + 1))) ∧
      ∃ z, NumberFieldIdeals_1.IntegralConjugateFamily m π z ∧ minpoly ℚ (z 0) = p := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨z, hz, hme_111, rfl⟩ := hT t ht
    obtain ⟨exists_weighted_homogeneous_monic_relation, hcoeff⟩ := h_le_66 n m π (c * J) z (mul_nonneg (Nat.cast_nonneg _) h_loc_16021) hz hme_111
    refine ⟨minpoly.monic hz.integral.tower_top, exists_weighted_homogeneous_monic_relation, fun i => ?_, z, hz, rfl⟩
    obtain ⟨b, hb, hab⟩ := hcoeff i
    rw [hb, Rat.num_intCast]
    exact ⟨rfl, hab⟩
  have h_loc_18314 : ∀ d ≤ n + 1, (((P.filter fun p => p.natDegree = d).card : ℕ) : ℝ) ≤
      Real.exp (2 * J / a) := by
    intro d hd
    obtain ⟨Φ, _, ξ, hcard, hsize, dif_105⟩ := family d hd
    have hinj : Set.InjOn (fun p : ℚ[X] => fun i : Fin d => (p.coeff i).num)
        (P.filter fun p => p.natDegree = d) := by
      intro p hp q hq hpq
      obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
      obtain ⟨h_loc_17231, h_loc_3709⟩ := Finset.mem_filter.mp hq
      obtain ⟨projection_intertwines_matrix, -, hpc, -⟩ := key p hpP
      obtain ⟨hqm, -, hqc, -⟩ := key q h_loc_17231
      refine monic_ext_of_coeff_eq_below_degree projection_intertwines_matrix hqm (hpd.trans h_loc_3709.symm) fun i hi => ?_
      have := congrFun hpq ⟨i, by omega⟩
      dsimp only at this
      rw [← (hpc i).1, ← (hqc i).1, this]
    rw [← Finset.card_image_of_injOn hinj]
    refine projective_scalar_extension a _ (m * (B * B).factorial) (Fin d) Φ ξ (2 * J) _ (by rw [Fintype.card_fin]; omega)
      hsize hκ
      (Nat.mul_pos hm (Nat.factorial_pos _)) h_loc_10617 (blo_104.trans (by linarith)) fun e he => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, -, hpc, z, hz, rfl⟩ := key p hpP
    refine ⟨fun l => (hpc l).2.trans (Real.exp_le_exp.mpr ?_), ?_⟩
    · have hc' : ((n : ℝ) + 1) * (c + 1) ≤ a := by exact_mod_cast hc
      calc ((n : ℝ) + 1) * (c * J + 1) ≤ (n + 1) * ((c + 1) * J) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = ((n + 1) * (c + 1)) * J := by ring
        _ ≤ a * (2 * J) := mul_le_mul hc' (by linarith) h_loc_16021 (Nat.cast_nonneg a)
    · convert h_loc_3178 B _ d n m Φ π z ξ hnB (Nat.lt_succ_self _) dif_105 hz hpd using 1
      funext l
      exact (hpc l).1
  have hsub : T ⊆ P.biUnion fun p => (p.aroots ℂ).toFinset := by
    intro t ht
    obtain ⟨z, hz, -, h_loc_8439⟩ := hT t ht
    have hint : IsIntegral ℚ t := by rw [← h_loc_8439]; exact hz.integral.tower_top
    refine Finset.mem_biUnion.mpr ⟨minpoly ℚ t, Finset.mem_image_of_mem _ ht, ?_⟩
    exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨minpoly.ne_zero hint, minpoly.aeval ℚ t⟩)
  have pol_110 : T.card ≤ P.card * (n + 1) :=
    calc T.card ≤ (P.biUnion fun p => (p.aroots ℂ).toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, (p.aroots ℂ).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, (n + 1) := Finset.sum_le_sum fun p hp => (prime_root_count_le p).trans (key p hp).2.1
      _ = P.card * (n + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hP1 : P.card = ∑ d ∈ Finset.range (n + 2), (P.filter fun p => p.natDegree = d).card :=
    Finset.card_eq_sum_card_fiberwise fun p hp =>
        Finset.mem_range.mpr (by have := (key p hp).2.1; omega)
  have hle_118 : (P.card : ℝ) ≤ (n + 2 : ℕ) * Real.exp (2 * J / a) := by
    rw [hP1, Nat.cast_sum]
    calc ∑ d ∈ Finset.range (n + 2), (((P.filter fun p => p.natDegree = d).card : ℕ) : ℝ)
        ≤ ∑ _d ∈ Finset.range (n + 2), Real.exp (2 * J / a) :=
          Finset.sum_le_sum fun d hd => h_loc_18314 d (by have := Finset.mem_range.mp hd; omega)
      _ = (n + 2 : ℕ) * Real.exp (2 * J / a) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (T.card : ℝ) ≤ ((P.card * (n + 1) : ℕ) : ℝ) := by exact_mod_cast pol_110
    _ = ((n + 1 : ℕ) : ℝ) * P.card := by push_cast; ring
    _ ≤ ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) * Real.exp (2 * J / a)) :=
        mul_le_mul_of_nonneg_left hle_118 (Nat.cast_nonneg _)
    _ = (((n + 1) * (n + 2) : ℕ) : ℝ) * Real.exp (2 * J / a) := by push_cast; ring
    _ ≤ Real.exp (J / c) := by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc₀.ne'
        exact_mod_cast height_parameter_estimate_1 h4 hk haJ

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
