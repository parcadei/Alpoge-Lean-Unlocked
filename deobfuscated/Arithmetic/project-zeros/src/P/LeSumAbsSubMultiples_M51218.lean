module
public import P.ExistsScaledComparisonMaps_M34018
public import P.NormKroneckerEqMul_M21198

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2 Polynomial

theorem min_reflection_eq_sub_abs (a b : ℤ) : min a (2 * b - a) = b - |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (by linarith)]; ring

theorem le_sum_abs_sub_multiples (a : ℤ) {q : ℤ} (hq : 0 ≤ q) {m n : ℕ} (h : m ≠ n) :
    q ≤ |a - q * m| + |a - q * n| := by
  have h1 := le_abs_self (a - q * m)
  have h2 := neg_le_abs (a - q * m)
  have h3 := le_abs_self (a - q * n)
  have h4 := neg_le_abs (a - q * n)
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have hmn : (m : ℤ) + 1 ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith
  · have hmn : (n : ℤ) + 1 ≤ m := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith

theorem nearest_odd_le {x : ℝ} (hx : 0 ≤ x) {o : ℕ} (ho : Odd o) :
    |x - ((2 * ⌊x / 2⌋₊ + 1 : ℕ) : ℝ)| ≤ |x - o| := by
  obtain ⟨m, rfl⟩ := ho
  have h1 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have h2 : x / 2 < ⌊x / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  generalize ⌊x / 2⌋₊ = k at h1 h2 ⊢
  have he : |x - ((2 * k + 1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  rcases lt_trichotomy m k with h | rfl | h
  · have uniform_intermediate_valuation_condition_1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ x - ((2 * m + 1 : ℕ) : ℝ) :=    by push_cast; linarith
      _ ≤ _ := le_abs_self _
  · exact le_refl _
  · have uniform_intermediate_valuation_condition_1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ -(x - ((2 * m + 1 : ℕ) : ℝ))    := by push_cast; linarith
      _ ≤ _ := neg_le_abs _

variable {p : ℕ} [Fact p.Prime]

theorem weighted_order_sum_dichotomy_1 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) :
    ∃ i : ℕ, weighted_order_sum (fun _ => a) N f g ≤ (p : ℤ) ^ i ∧
      (weighted_order_sum (fun _ => a) N f g ≤ 0 ∨ ∃ o : ℕ, Odd o ∧
        weighted_order_sum (fun _ => a) N f g ≤ (p : ℤ) ^ i - 3 * |(a : ℤ) - (p : ℤ) ^ i * o|) := by
  classical
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := siegel_family_monic_estimate h hD
  have h_loc_8654 : polynomial_pair_index f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [polynomial_pair_index_pow, h0, mul_zero]
  refine ⟨i, ?_⟩
  rw [projective_combination_index_bound a N h hD]
  simp_rw [finite_place_order_frobenius hc h_loc_8654 i, polynomial_pair_index_pow]
  have h_loc_1282 := sum_projective_orders_bound hW N
  rw [h3] at h_loc_1282
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton] at h_loc_1282 ⊢
  push_cast
  simp only [min_reflection_eq_sub_abs]
  have tan_101 : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize finite_place_order x (polynomial_pair_index f₀ g₀) (projective_polynomial_combination x f₀ g₀) = o₁ at h_loc_1282 ⊢
  generalize finite_place_order y (polynomial_pair_index f₀ g₀) (projective_polynomial_combination y f₀ g₀) = o₂ at h_loc_1282 ⊢
  generalize finite_place_order z (polynomial_pair_index f₀ g₀) (projective_polynomial_combination z f₀ g₀) = residue_measure_scale at h_loc_1282 ⊢
  generalize polynomial_pair_index f₀ g₀ = D at h_loc_1282 ⊢
  generalize (p : ℤ) ^ i = q at tan_101 ⊢
  have hsN : o₁ + o₂ + residue_measure_scale ≤ 2 * D + 1 := by omega
  have hs : (o₁ : ℤ) + o₂ + residue_measure_scale ≤ 2 * D + 1 := by exact_mod_cast hsN
  have hA₁ := abs_nonneg ((a : ℤ) - q * o₁)
  have hA₂ := abs_nonneg ((a : ℤ) - q * o₂)
  have h_loc_3071 := abs_nonneg ((a : ℤ) - q * residue_measure_scale)
  have hqs := mul_le_mul_of_nonneg_left hs tan_101
  refine ⟨by nlinarith, ?_⟩
  by_cases hle : o₁ + o₂ + residue_measure_scale ≤ 2 * D
  · left
    have hs' : (o₁ : ℤ) + o₂ + residue_measure_scale ≤ 2 * D := by exact_mod_cast hle
    have := mul_le_mul_of_nonneg_left hs' tan_101
    nlinarith
  · have h_ne_zero_1119 : (o₁ : ℤ) + o₂ + residue_measure_scale = 2 * D + 1 := by
      exact_mod_cast (by omega : o₁ + o₂ + residue_measure_scale = 2 * D + 1)
    have h_loc_5649 : q * ((o₁ : ℤ) + o₂ + residue_measure_scale) = q * (2 * D + 1) := by rw [h_ne_zero_1119]
    by_cases heq : o₁ = o₂ ∧ o₂ = residue_measure_scale
    · obtain ⟨h12, h23⟩ := heq
      right
      refine ⟨o₁, Nat.odd_iff.mpr (by omega), ?_⟩
      rw [← h23, ← h12] at h_loc_5649 ⊢
      nlinarith
    · left
      rcases not_and_or.mp heq with eva_108 | eva_108
      · have := le_sum_abs_sub_multiples (a : ℤ) tan_101 eva_108
        nlinarith
      · have := le_sum_abs_sub_multiples (a : ℤ) tan_101 eva_108
        nlinarith

theorem exists_odd_projective_weight_bound (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : ℝ≥0}
    (hω : 3 * (ω : ℝ) ≤ 2 * p) :
    ∃ e : ℕ, Odd e ∧ (projective_set_weight N ω : ℝ) ≤ max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) := by
  refine ⟨2 * ⌊(ω : ℝ) / 2⌋₊ + 1, ⟨_, rfl⟩, ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := by linarith
  set e : ℕ := 2 * ⌊(ω : ℝ) / 2⌋₊ + 1 with he
  set b : ℝ := max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) with hb
  have hb1 : 1 / (p : ℝ) ≤ b := le_max_left _ _
  have hb2 : 1 - 3 * |(ω : ℝ) - e| ≤ b := le_max_right _ _
  have h_lt_1018 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  refine projective_weight_le_of_uniform_bound N ω (c := 6) ?_
  intro E f g hfg
  have h_loc_19534 : (0 : ℝ) < (p : ℝ) ^ E := by positivity
  have h_loc_16184 : 0 ≤ b * (p : ℝ) ^ E := mul_nonneg h_lt_1018.le h_loc_19534.le
  have harnack_imaginary_part : (norm_kronecker_eq_mul p ω E : ℝ) ≤ (p : ℝ) ^ E * ω := generated_le_of_subset p ω E
  have polynomial_differentiation : (p : ℝ) ^ E * ω < norm_kronecker_eq_mul p ω E + 2 := scaled_weight_lt_approximation_plus_two p ω E
  generalize norm_kronecker_eq_mul p ω E = a at harnack_imaginary_part polynomial_differentiation ⊢
  by_cases hD : polynomial_pair_index f g = 0
  · have h0 := weighted_order_sum_le_of_index_zero a N hfg hD
    rw [hN] at h0
    push_cast at h0
    have h_loc_23187 : weighted_order_sum (fun _ => a) N f g ≤ 0 := by
      have : (0 : ℤ) ≤ a := Int.natCast_nonneg a
      linarith
    have : (weighted_order_sum (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast h_loc_23187
    linarith
  obtain ⟨i, continuous_matrix_eq, differential_eq⟩ := weighted_order_sum_dichotomy_1 a hN hfg hD
  have hR1 : (weighted_order_sum (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast continuous_matrix_eq
  rcases differential_eq with h0 | ⟨o, ho, hlt⟩
  · have : (weighted_order_sum (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast h0
    linarith
  have hR : (weighted_order_sum (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i - 3 * |(a : ℝ) - (p : ℝ) ^ i * o| := by
    exact_mod_cast hlt
  rcases lt_trichotomy i E with hi | hi | hi
  · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ E := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h1 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ E := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
    have := mul_le_mul_of_nonneg_right hb1 h_loc_19534.le
    linarith
  · rw [hi] at hR
    have h_loc_19040 := nearest_odd_le ω.coe_nonneg ho
    have h1 : (p : ℝ) ^ E * |(ω : ℝ) - o| = |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| := by
      rw [← mul_sub, abs_mul, abs_of_pos h_loc_19534]
    have h2 : |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| ≤
        |(p : ℝ) ^ E * ω - a| + |(a : ℝ) - (p : ℝ) ^ E * o| := abs_sub_le _ _ _
    have h3 : |(p : ℝ) ^ E * ω - a| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have h4 := mul_le_mul_of_nonneg_left h_loc_19040 h_loc_19534.le
    have h5 := mul_le_mul_of_nonneg_right hb2 h_loc_19534.le
    nlinarith
  · have h_le_1058 : (1 : ℝ) ≤ o := Nat.one_le_cast.mpr ho.pos
    have hpi : (p : ℝ) ^ E * p ≤ (p : ℝ) ^ i := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h3 := mul_le_mul_of_nonneg_left hω h_loc_19534.le
    have habs : (p : ℝ) ^ i * o - a ≤ |(a : ℝ) - (p : ℝ) ^ i * o| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hpo : (p : ℝ) ^ i ≤ (p : ℝ) ^ i * o := le_mul_of_one_le_right (by positivity) h_le_1058
    nlinarith

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
