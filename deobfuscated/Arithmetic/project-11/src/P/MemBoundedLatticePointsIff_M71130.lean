import P.MatrixDeterminantCondition_M79129
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open Complex Finset
open scoped Real

namespace ExplicitBounds_1

variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}

open scoped Classical in
private noncomputable def bounded_lattice_points (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Ico (0 : ℤ) U).filter (· ∈ Λ)

private theorem mem_bounded_lattice_points_iff {v : ι → ℤ} :
    v ∈ bounded_lattice_points Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [bounded_lattice_points, Fintype.mem_piFinset]

private def scaled_vector_combination (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i) % U

omit [Fintype ι] in
private theorem lattice_translate_eq_sub_multiple (U : ℕ) (w v : ι → ℤ) :
    scaled_vector_combination U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [scaled_vector_combination, Int.emod_def]

private theorem lattice_translate_mem (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ}
    (hw : w ∈ Λ) (wed_100 : v ∈ bounded_lattice_points Λ U) : scaled_vector_combination U w v ∈ bounded_lattice_points Λ U := by
  rw [mem_bounded_lattice_points_iff] at wed_100 ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [lattice_translate_eq_sub_multiple]
  exact Λ.sub_mem (Λ.add_mem wed_100.2 hw) (hΛ _)

private theorem coordinate_shift_inverse {w w' v : ι → ℤ} (h : w + w' = 0) (wed_100 : v ∈ bounded_lattice_points Λ U) :
    scaled_vector_combination U w' (scaled_vector_combination U w v) = v := by
  rw [mem_bounded_lattice_points_iff] at wed_100
  funext i
  have hi : w i + w' i = 0 := congrFun h i
  simp only [scaled_vector_combination]
  rw [Int.emod_add_emod, add_assoc, hi, add_zero, Int.emod_eq_of_lt (wed_100.1 i).1 (wed_100.1 i).2]

private noncomputable def truncated_coefficient (U : ℕ) (n : ℤ) : ℂ := exp (2 * π * I * n / U)

private theorem truncated_character_add (U : ℕ) (a b : ℤ) : truncated_coefficient U (a + b) = truncated_coefficient U a * truncated_coefficient U b := by
  simp only [truncated_coefficient, ← exp_add]
  congr 1
  push_cast
  ring

private theorem truncated_character_sub_multiple (hU : U ≠ 0) (a q : ℤ) : truncated_coefficient U (a - U * q) = truncated_coefficient U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U
      = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [truncated_coefficient, h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, truncated_coefficient]

private theorem dvd_of_truncated_character_eq_one (hU : U ≠ 0) {m : ℤ} (h : truncated_coefficient U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    linear_combination (mul_eq_zero.mp h2).resolve_left two_pi_I_ne_zero
  exact ⟨n, by rw [mul_comm]; exact_mod_cast h3⟩

private theorem lattice_character_sum_zero (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (μ w : ι → ℤ) (hw : w ∈ Λ) (h_lt_1292 : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ bounded_lattice_points Λ U, truncated_coefficient U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ bounded_lattice_points Λ U, truncated_coefficient U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ bounded_lattice_points Λ U, truncated_coefficient U (∑ i, μ i * scaled_vector_combination U w v i) = S :=
    sum_nbij' (scaled_vector_combination U w) (scaled_vector_combination U (-w)) (fun _ wed_100 => lattice_translate_mem hU hΛ hw wed_100)
      (fun _ wed_100 => lattice_translate_mem hU hΛ (neg_mem hw) wed_100)
      (fun _ wed_100 => coordinate_shift_inverse (by simp) wed_100) (fun _ wed_100 => coordinate_shift_inverse (by simp) wed_100)
      (fun _ _ => rfl)
  have hshift : S = truncated_coefficient U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * scaled_vector_combination U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [lattice_translate_eq_sub_multiple, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, truncated_character_sub_multiple hU.ne', truncated_character_add, mul_comm]
  by_contra hS0
  exact h_lt_1292 (dvd_of_truncated_character_eq_one hU.ne' ((mul_eq_right₀ hS0).mp hshift.symm))

private noncomputable def circle_coordinate_map (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)

private theorem circle_character_expansion (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, circle_coordinate_map U c v i ^ μ i
      = truncated_coefficient U (∑ i, μ i * v i) * exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [circle_coordinate_map, ← exp_int_mul, ← exp_sum, truncated_coefficient, ← exp_add]
  congr 1
  push_cast
  simp only [mul_sum, sum_div, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem lattice_character_sum_expansion {α : Type} (hU : 0 < U)
    (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (h_loc_16134 : lattice_box_condition Λ U B) (c : ι → ℝ)
    (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ) (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ bounded_lattice_points Λ U, ∏ i, ∑ p ∈ T i, a i p * circle_coordinate_map U c v i ^ d p
      = #(bounded_lattice_points Λ U) * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [prod_univ_sum, prod_mul_distrib]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_sum, prod_ite_zero, mul_comm]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  by_cases h : ∀ i ∈ univ, d (x i) = 0
  · simp [h]
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, d (x i) * w i := by
      by_contra hcon
      push Not at hcon
      exact h fun i _ => congrFun (h_loc_16134 _ hx' hcon) i
    simp only [h, ↓reduceIte, mul_zero, circle_character_expansion, ← sum_mul,
      lattice_character_sum_zero hU hΛ _ w hw hnd, zero_mul]

omit [Fintype ι] in
private theorem conj_circle_coordinate_eq_inv (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (circle_coordinate_map U c v i) = (circle_coordinate_map U c v i)⁻¹ := by
  rw [circle_coordinate_map, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg]

private def pair_integer_weight (p : ℕ × ℕ) : ℤ := p.1 - p.2

private theorem norm_sq_geom_sum_eq_double_sum {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ pair_integer_weight p := by
  rw [← mul_conj, map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, pair_integer_weight, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

private def bounded_index_pairs (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}

private def complex_pair_coefficient (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1

private theorem abs_pair_weight_le_1 {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B ∨ p ∈ bounded_index_pairs B) :
    |pair_integer_weight p| ≤ B := by
  simp only [bounded_index_pairs, mem_product, mem_range, mem_insert, mem_singleton] at hp
  rcases hp with hp | rfl | rfl | rfl <;> simp only [pair_integer_weight] <;> rw [abs_le] <;> omega

private theorem geometric_norm_fourier_expansion {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0)
    (hB : 0 < B) : ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ)
      = ∑ p ∈ bounded_index_pairs B, complex_pair_coefficient p * w ^ pair_integer_weight p := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    linear_combination -geom_sum_mul w B
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← normSq_mul, h1, ← mul_conj, map_sub, map_one, map_pow, hw, bounded_index_pairs,
    sum_insert (by simp [hB.ne]), sum_insert (by simp [hB.ne, hB.ne']), sum_singleton]
  simp only [complex_pair_coefficient, pair_integer_weight, Nat.cast_zero, sub_zero, zero_sub, zpow_neg, zpow_natCast]
  simp [hB.ne']
  linear_combination h2

private theorem sum_indicator_zero_difference_eq_card (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if pair_integer_weight p = 0 then (1 : ℂ) else 0) = B := by
  rw [sum_product, sum_congr rfl (g := fun _ => (1 : ℂ))] <;> simp_all [pair_integer_weight, sub_eq_zero]

private theorem zero_frequency_weight_sum (hB : 0 < B) :
    (∑ p ∈ bounded_index_pairs B, if pair_integer_weight p = 0 then complex_pair_coefficient p else 0) = 2 := by
  rw [bounded_index_pairs, sum_insert (by simp [hB.ne]), sum_insert (by simp [hB.ne, hB.ne']), sum_singleton]
  simp [complex_pair_coefficient, pair_integer_weight, hB.ne']

private noncomputable def kernel (U B : ℕ) (c : ι → ℝ) (v : ι → ℤ) : ℝ :=
  ∏ i, normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k)

private theorem lattice_geometric_sum_identity (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (h_loc_16134 : lattice_box_condition Λ U B) (c : ι → ℝ) :
    ∑ v ∈ bounded_lattice_points Λ U, kernel U B c v = #(bounded_lattice_points Λ U) * (B : ℝ) ^ Fintype.card ι := by
  have h := lattice_character_sum_expansion hU hΛ h_loc_16134 c (fun _ => range B ×ˢ range B)
    (fun _ _ => (1 : ℂ)) pair_integer_weight (fun _ _ hp => abs_pair_weight_le_1 (.inl hp))
  simp only [one_mul, sum_indicator_zero_difference_eq_card, prod_const, card_univ] at h
  apply ofReal_injective
  push_cast [kernel]
  simp_rw [norm_sq_geom_sum_eq_double_sum (conj_circle_coordinate_eq_inv U c _ _) (exp_ne_zero _)]
  exact h

private theorem geometric_norm_product_bound (hU : 0 < U) (hB : 0 < B)
    (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (h_loc_16134 : lattice_box_condition Λ U B) (c : ι → ℝ) (j : ι) :
    B * ∑ v ∈ bounded_lattice_points Λ U, kernel U B c v * normSq (1 - circle_coordinate_map U c v j)
      = 2 * #(bounded_lattice_points Λ U) * (B : ℝ) ^ Fintype.card ι := by
  classical
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then bounded_index_pairs B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then complex_pair_coefficient p else 1
  have h := lattice_character_sum_expansion hU hΛ h_loc_16134 c T a pair_integer_weight fun i p hp => by
    by_cases hij : i = j <;> simp only [T, hij, ↓reduceIte] at hp
    exacts [abs_pair_weight_le_1 (.inr hp), abs_pair_weight_le_1 (.inl hp)]
  have h_loc_5629 : ∀ v, ((kernel U B c v * normSq (1 - circle_coordinate_map U c v j) : ℝ) : ℂ)
      = ∏ i, ∑ p ∈ T i, a i p * circle_coordinate_map U c v i ^ pair_integer_weight p := by
    intro v
    rw [kernel, ← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      mul_right_comm]
    push_cast
    rw [← ofReal_mul, geometric_norm_fourier_expansion (conj_circle_coordinate_eq_inv U c _ _) (exp_ne_zero _) hB]
    congr 1
    · simp [T, a]
    · refine prod_congr rfl fun i hi => ?_
      simp [T, a, ne_of_mem_erase hi, norm_sq_geom_sum_eq_double_sum (conj_circle_coordinate_eq_inv U c _ _) (exp_ne_zero _)]
  have hconst : ∀ i, (∑ p ∈ T i, if pair_integer_weight p = 0 then a i p else 0)
      = if i = j then 2 else (B : ℂ) := by
    intro i
    by_cases hij : i = j
    · simp [T, a, hij, zero_frequency_weight_sum hB]
    · simpa [T, a, hij] using sum_indicator_zero_difference_eq_card B
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  apply ofReal_injective
  rw [ofReal_mul, ofReal_sum]
  simp_rw [h_loc_5629]
  rw [h, prod_congr rfl fun i _ => hconst i, ← mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl,
    prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi), prod_const, card_erase_of_mem
    (mem_univ j), card_univ, hm, Nat.add_sub_cancel]
  push_cast
  ring

private theorem four_mul_round_dist_le_norm (t : ℝ) :
    4 * |t - round t| ≤ ‖1 - exp (↑(2 * π * t) * I)‖ := by
  have e : (↑(2 * π * t) * I : ℂ)
      = I * ↑(2 * π * (t - round t)) + (round t : ℤ) * (2 * π * I) := by
    push_cast
    ring
  have h2 : 2 * π * (t - round t) / 2 = π * (t - round t) := by ring
  have hπ : |π * (t - round t)| = π * |t - round t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have h_mem_2166 := Real.mul_abs_le_abs_sin (x := π * (t - round t))
    (by rw [hπ]; nlinarith [Real.pi_pos, abs_sub_round t])
  rw [hπ, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at h_mem_2166
  rw [e, exp_add, exp_int_mul_two_pi_mul_I, mul_one, norm_sub_rev, norm_exp_I_mul_ofReal_sub_one,
    h2, Real.norm_eq_abs, abs_mul, abs_two]
  linarith

private theorem exists_le_of_weighted_average {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v)
    (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) : ∃ v ∈ s, f v ≤ t := by
  by_contra! hcon
  obtain ⟨v₀, hv₀, hP₀⟩ := exists_lt_of_sum_lt (s := s) (f := fun _ => (0 : ℝ))
    (g := P) (by simpa using hpos)
  have := sum_lt_sum (fun v wed_100 => mul_le_mul_of_nonneg_left (hcon v wed_100).le (hP v wed_100))
    ⟨v₀, hv₀, mul_lt_mul_of_pos_left (hcon v₀ hv₀) hP₀⟩
  rw [← sum_mul, mul_comm] at this
  linarith

theorem finite_symplectic_action_condition : determinant_power_bound_1 := by
  intro ι _ Λ U B hU hB hΛ h_loc_16134 c
  classical
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hN : 0 < #(bounded_lattice_points Λ U) := card_pos.mpr ⟨0, by simp [mem_bounded_lattice_points_iff, hU, zero_mem]⟩
  have hK := lattice_geometric_sum_identity hU hΛ h_loc_16134 c
  have hswap : ∑ v ∈ bounded_lattice_points Λ U, kernel U B c v * ∑ j, normSq (1 - circle_coordinate_map U c v j)
      = ∑ j, ∑ v ∈ bounded_lattice_points Λ U, kernel U B c v * normSq (1 - circle_coordinate_map U c v j) := by
    simp_rw [mul_sum]
    exact sum_comm
  obtain ⟨v, wed_100, hle⟩ := exists_le_of_weighted_average (bounded_lattice_points Λ U) (kernel U B c)
    (fun v => ∑ j, normSq (1 - circle_coordinate_map U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => prod_nonneg fun i _ => normSq_nonneg _) (by rw [hK]; positivity) <| by
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ hB', mul_comm, hswap, mul_sum]
      simp only [geometric_norm_product_bound hU hB hΛ h_loc_16134 c, sum_const, card_univ, nsmul_eq_mul]
      linarith
  rw [mem_bounded_lattice_points_iff] at wed_100
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem wed_100.2 (hΛ _), fun i => ?_⟩
  set s := (v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)
  have h_lt_382 : 16 * s ^ 2 ≤ 2 * Fintype.card ι / B := by
    have h4 := four_mul_round_dist_le_norm ((v i : ℝ) / U - c i)
    have hi := single_le_sum (fun j _ => normSq_nonneg (1 - circle_coordinate_map U c v j)) (mem_univ i)
    rw [circle_coordinate_map, normSq_eq_norm_sq] at hi
    nlinarith [abs_nonneg s, sq_abs s]
  have habs : |2 * s| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ hB'] at h_lt_382 ⊢
    nlinarith
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = U * |s| := by
        rw [← abs_of_pos hU', ← abs_mul, abs_of_pos hU']
        congr 1
        simp only [s, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        rw [abs_mul, abs_two] at habs
        gcongr
        linarith

end ExplicitBounds_1
