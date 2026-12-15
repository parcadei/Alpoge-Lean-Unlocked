module
public import P.MatrixDeterminantCondition_M94055
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

open Complex Finset
open scoped Real
open w_arith.exists_symplectic_action_with_shift.Core

namespace w_arith.exists_symplectic_action_with_shift.submodule_fg_of_finite_dimensional_containment

variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}

open scoped Classical in
noncomputable def bounded_lattice_points (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) U).filter (· ∈ Λ)

theorem mem_bounded_lattice_points_iff {v : ι → ℤ} :
    v ∈ bounded_lattice_points Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [bounded_lattice_points, Fintype.mem_piFinset]

def scaled_vector_combination (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i) % U

omit [Fintype ι] in
theorem lattice_translate_eq_sub_multiple (U : ℕ) (w v : ι → ℤ) :
    scaled_vector_combination U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [scaled_vector_combination, Int.emod_def]

theorem lattice_translate_mem (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ} (hw : w ∈ Λ)
    (wed_100 : v ∈ bounded_lattice_points Λ U) : scaled_vector_combination U w v ∈ bounded_lattice_points Λ U := by
  rw [mem_bounded_lattice_points_iff] at wed_100 ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [lattice_translate_eq_sub_multiple]
  exact Λ.sub_mem (Λ.add_mem wed_100.2 hw) (hΛ _)

theorem translate_neg_translate_2 {w v : ι → ℤ} (wed_100 : v ∈ bounded_lattice_points Λ U) :
    scaled_vector_combination U (-w) (scaled_vector_combination U w v) = v := by
  rw [mem_bounded_lattice_points_iff] at wed_100
  funext i
  simp only [scaled_vector_combination, Pi.neg_apply]
  rw [Int.emod_add_emod, add_neg_cancel_right, Int.emod_eq_of_lt (wed_100.1 i).1 (wed_100.1 i).2]

theorem translate_translate_neg {w v : ι → ℤ} (wed_100 : v ∈ bounded_lattice_points Λ U) :
    scaled_vector_combination U w (scaled_vector_combination U (-w) v) = v := by
  rw [mem_bounded_lattice_points_iff] at wed_100
  funext i
  simp only [scaled_vector_combination, Pi.neg_apply]
  rw [Int.emod_add_emod, neg_add_cancel_right, Int.emod_eq_of_lt (wed_100.1 i).1 (wed_100.1 i).2]

noncomputable def truncated_coefficient (U : ℕ) (n : ℤ) : ℂ := Complex.exp (2 * π * I * n / U)

theorem truncated_character_add (U : ℕ) (a b : ℤ) : truncated_coefficient U (a + b) = truncated_coefficient U a * truncated_coefficient U b := by
  simp only [truncated_coefficient, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem truncated_character_sub_multiple (hU : U ≠ 0) (a q : ℤ) : truncated_coefficient U (a - U * q) = truncated_coefficient U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [truncated_coefficient, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, truncated_coefficient]

theorem dvd_of_truncated_character_eq_one (hU : U ≠ 0) {m : ℤ} (h : truncated_coefficient U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    have := (mul_eq_zero.mp h2).resolve_left Complex.two_pi_I_ne_zero
    linear_combination this
  have h4 : m = n * U := by exact_mod_cast h3
  exact ⟨n, by rw [h4, mul_comm]⟩

theorem lattice_character_sum_zero (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (μ w : ι → ℤ)
    (hw : w ∈ Λ) (h_lt_1292 : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ bounded_lattice_points Λ U, truncated_coefficient U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ bounded_lattice_points Λ U, truncated_coefficient U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ bounded_lattice_points Λ U, truncated_coefficient U (∑ i, μ i * scaled_vector_combination U w v i) = S :=
    Finset.sum_nbij' (scaled_vector_combination U w) (scaled_vector_combination U (-w)) (fun v wed_100 => lattice_translate_mem hU hΛ hw wed_100)
      (fun v wed_100 => lattice_translate_mem hU hΛ (neg_mem hw) wed_100) (fun v wed_100 => translate_neg_translate_2 wed_100)
      (fun v wed_100 => translate_translate_neg wed_100) (fun v _ => rfl)
  have hshift : S = truncated_coefficient U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * scaled_vector_combination U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [lattice_translate_eq_sub_multiple, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, truncated_character_sub_multiple hU.ne', truncated_character_add, mul_comm]
  have eva_108 : truncated_coefficient U (∑ i, μ i * w i) ≠ 1 := fun h => h_lt_1292 (dvd_of_truncated_character_eq_one hU.ne' h)
  have h0 : (1 - truncated_coefficient U (∑ i, μ i * w i)) * S = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm eva_108))

noncomputable def circle_coordinate_map (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  Complex.exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)

theorem circle_character_expansion (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, circle_coordinate_map U c v i ^ μ i
      = truncated_coefficient U (∑ i, μ i * v i) * Complex.exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [circle_coordinate_map, ← Complex.exp_int_mul, ← Complex.exp_sum, truncated_coefficient, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_lattice_character_1 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (h_loc_16134 : lattice_box_condition Λ U B) (c : ι → ℝ) (μ : ι → ℤ) (hμ : ∀ i, |μ i| ≤ B) :
    ∑ v ∈ bounded_lattice_points Λ U, ∏ i, circle_coordinate_map U c v i ^ μ i
      = if μ = 0 then ((bounded_lattice_points Λ U).card : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, μ i * w i := by
      by_contra hcon
      push Not at hcon
      exact h (h_loc_16134 μ hμ hcon)
    simp only [circle_character_expansion, ← Finset.sum_mul, lattice_character_sum_zero hU hΛ μ w hw hnd, zero_mul]

theorem lattice_character_sum_expansion {α : Type} (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (h_loc_16134 : lattice_box_condition Λ U B) (c : ι → ℝ) (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ)
    (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ bounded_lattice_points Λ U, ∏ i, ∑ p ∈ T i, a i p * circle_coordinate_map U c v i ^ d p
      = (bounded_lattice_points Λ U).card * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  have h := sum_lattice_character_1 hU hΛ h_loc_16134 c (fun i => d (x i)) hx'
  rw [h, Finset.prod_ite_zero]
  have hiff : ((fun i => d (x i)) = 0) ↔ ∀ i ∈ Finset.univ, d (x i) = 0 := by
    simp [funext_iff]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring

omit [Fintype ι] in
theorem conj_circle_coordinate_eq_inv (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (circle_coordinate_map U c v i) = (circle_coordinate_map U c v i)⁻¹ := by
  rw [circle_coordinate_map, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

omit [Fintype ι] in
theorem circle_coordinate_ne_zero (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : circle_coordinate_map U c v i ≠ 0 :=
  Complex.exp_ne_zero _

def pair_integer_weight (p : ℕ × ℕ) : ℤ := p.1 - p.2

theorem abs_pair_weight_le_1 {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B) : |pair_integer_weight p| ≤ B := by
  simp only [Finset.mem_product, Finset.mem_range] at hp
  simp only [pair_integer_weight]
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem norm_sq_geom_sum_eq_double_sum {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ pair_integer_weight p := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, pair_integer_weight, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

theorem sum_indicator_zero_difference_eq_card (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if pair_integer_weight p = 0 then (1 : ℂ) else 0) = B := by
  rw [Finset.sum_product, Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
  · simp
  · intro k hk
    simp [pair_integer_weight, sub_eq_zero, Finset.sum_ite_eq, hk]

def bounded_index_pairs (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}

def complex_pair_coefficient (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1

theorem abs_pair_weight_le {p : ℕ × ℕ} (hp : p ∈ bounded_index_pairs B) :
    |pair_integer_weight p| ≤ B := by
  simp only [bounded_index_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp [pair_integer_weight]

theorem weighted_laurent_sum (hB : 0 < B) (w : ℂ) :
    ∑ p ∈ bounded_index_pairs B, complex_pair_coefficient p * w ^ pair_integer_weight p = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [bounded_index_pairs, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [complex_pair_coefficient, pair_integer_weight, hB.ne', zpow_neg, zpow_natCast, inv_pow]
  ring

theorem zero_frequency_weight_sum (hB : 0 < B) :
    (∑ p ∈ bounded_index_pairs B, if pair_integer_weight p = 0 then complex_pair_coefficient p else 0) = 2 := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [bounded_index_pairs, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [complex_pair_coefficient, pair_integer_weight, hB.ne']

theorem geometric_norm_fourier_expansion {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ) = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    have := geom_sum_mul w B
    linear_combination -this
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← Complex.normSq_mul, h1, ← Complex.mul_conj, map_sub, map_one, map_pow, hw]
  linear_combination h2

theorem lattice_geometric_sum_identity (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (h_loc_16134 : lattice_box_condition Λ U B)
    (c : ι → ℝ) :
    ∑ v ∈ bounded_lattice_points Λ U, ∏ i, normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k)
      = (bounded_lattice_points Λ U).card * (B : ℝ) ^ Fintype.card ι := by
  have h := lattice_character_sum_expansion hU hΛ h_loc_16134 c (fun _ => range B ×ˢ range B) (fun _ _ => (1 : ℂ))
    pair_integer_weight (fun _ _ hp => abs_pair_weight_le_1 hp)
  simp only [one_mul] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod,
    norm_sq_geom_sum_eq_double_sum (conj_circle_coordinate_eq_inv U c _ _) (circle_coordinate_ne_zero U c _ _)]
  rw [h, sum_indicator_zero_difference_eq_card, Finset.prod_const, Finset.card_univ]
  push_cast
  rfl

theorem geometric_norm_product_bound (hU : 0 < U) (hB : 0 < B) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (h_loc_16134 : lattice_box_condition Λ U B) (c : ι → ℝ) (j : ι) [DecidableEq ι] :
    ∑ v ∈ bounded_lattice_points Λ U,
        (∏ i, normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k)) * normSq (1 - circle_coordinate_map U c v j)
      = (bounded_lattice_points Λ U).card * ∏ i, (if i = j then (2 : ℝ) else B) := by
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then bounded_index_pairs B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then complex_pair_coefficient p else 1
  have hd : ∀ i, ∀ p ∈ T i, |pair_integer_weight p| ≤ B := by
    intro i p hp
    by_cases hij : i = j
    · simp only [T, hij, ↓reduceIte] at hp
      exact abs_pair_weight_le hp
    · simp only [T, hij, ↓reduceIte] at hp
      exact abs_pair_weight_le_1 hp
  have h := lattice_character_sum_expansion hU hΛ h_loc_16134 c T a pair_integer_weight hd
  have split : ∀ v, (∏ i, normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k)) * normSq (1 - circle_coordinate_map U c v j)
      = ∏ i, (if i = j then normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k) * normSq (1 - circle_coordinate_map U c v i)
          else normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k)) := by
    intro v
    have e : ∏ i, (if i = j then normSq (1 - circle_coordinate_map U c v i) else 1) = normSq (1 - circle_coordinate_map U c v j) := by
      simp
    rw [← e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have factor : ∀ v i, (((if i = j then normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k) * normSq (1 - circle_coordinate_map U c v i)
          else normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k)) : ℝ) : ℂ)
        = ∑ p ∈ T i, a i p * circle_coordinate_map U c v i ^ pair_integer_weight p := by
    intro v i
    by_cases hij : i = j
    · simp only [T, a, hij, ↓reduceIte]
      rw [geometric_norm_fourier_expansion (conj_circle_coordinate_eq_inv U c _ _) (circle_coordinate_ne_zero U c _ _),
        weighted_laurent_sum hB]
    · simp only [T, a, hij, ↓reduceIte, one_mul]
      exact norm_sq_geom_sum_eq_double_sum (conj_circle_coordinate_eq_inv U c _ _) (circle_coordinate_ne_zero U c _ _) B
  apply Complex.ofReal_injective
  simp_rw [split]
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod, factor]
  rw [h, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · simp only [T, a, hij, ↓reduceIte]
    rw [zero_frequency_weight_sum hB]
    norm_num
  · simp only [T, a, hij, ↓reduceIte]
    rw [sum_indicator_zero_difference_eq_card]
    norm_num

theorem round_dist_sq_le_norm_sq (t : ℝ) :
    16 * (t - round t) ^ 2 ≤ normSq (1 - Complex.exp (↑(2 * π * t) * I)) := by
  have hs : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hnorm : normSq (1 - Complex.exp (↑(2 * π * t) * I)) = 2 - 2 * Real.cos (2 * π * t) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq (2 * π * t)
  have hcos : Real.cos (2 * π * t) = Real.cos (2 * π * (t - round t)) := by
    have e : 2 * π * t = 2 * π * (t - round t) + ((round t : ℤ) : ℝ) * (2 * π) := by ring
    rw [e, Real.cos_add_int_mul_two_pi]
  have h_loc_7803 : Real.cos (2 * π * (t - round t)) = 1 - 2 * Real.sin (π * (t - round t)) ^ 2 := by
    rw [show 2 * π * (t - round t) = 2 * (π * (t - round t)) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (π * (t - round t))
  have hsq : Real.sin (π * (t - round t)) ^ 2 = Real.sin (π * |t - round t|) ^ 2 := by
    rcases abs_choice (t - round t) with h | h
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, neg_sq]
  have h_le_1463 : 2 * |t - round t| ≤ Real.sin (π * |t - round t|) := by
    have h1 := Real.mul_le_sin (x := π * |t - round t|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_nonneg (t - round t)])
    have h2 : 2 / π * (π * |t - round t|) = 2 * |t - round t| := by
      field_simp
    linarith
  have h0 : 0 ≤ 2 * |t - round t| := by positivity
  rw [hnorm, hcos, h_loc_7803, hsq]
  nlinarith [mul_le_mul h_le_1463 h_le_1463 h0 (h0.trans h_le_1463), sq_abs (t - round t)]

theorem exists_le_of_weighted_average {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v) (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) :
    ∃ v ∈ s, f v ≤ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v₀, hv₀, h_arg_2619⟩ : ∃ v ∈ s, 0 < P v := by
    by_contra h'
    push Not at h'
    exact absurd hpos (not_lt.mpr (Finset.sum_nonpos h'))
  have hlt : 0 < ∑ v ∈ s, P v * (f v - t) :=
    Finset.sum_pos' (fun v wed_100 => mul_nonneg (hP v wed_100) (sub_pos.mpr (hcon v wed_100)).le)
      ⟨v₀, hv₀, mul_pos h_arg_2619 (sub_pos.mpr (hcon v₀ hv₀))⟩
  have e : ∑ v ∈ s, P v * (f v - t) = ∑ v ∈ s, P v * f v - t * ∑ v ∈ s, P v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  linarith

theorem mul_prod_ite_eq_twice_pow [DecidableEq ι] (B : ℝ) (j : ι) :
    B * ∏ i, (if i = j then (2 : ℝ) else B) = 2 * B ^ Fintype.card ι := by
  have e1 : ∏ i, (if i = j then (2 : ℝ) else B) = 2 * ∏ i ∈ Finset.univ.erase j, B := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then (2 : ℝ) else B) (Finset.mem_univ j)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have e2 : B ^ Fintype.card ι = B * ∏ i ∈ Finset.univ.erase j, B := by
    rw [Finset.mul_prod_erase Finset.univ (fun _ => B) (Finset.mem_univ j), Finset.prod_const,
      Finset.card_univ]
  rw [e1, e2]
  ring

end w_arith.exists_symplectic_action_with_shift.submodule_fg_of_finite_dimensional_containment

theorem w_arith.exists_symplectic_action_with_shift.submodule_fg_of_finite_dimensional_containment.finite_symplectic_action_condition : w_arith.exists_symplectic_action_with_shift.Core.determinant_power_bound_1 := by
  intro ι _ Λ U B hU hB hΛ h_loc_16134 c
  classical
  have h_lt_205 : 0 < (bounded_lattice_points Λ U).card :=
    Finset.card_pos.mpr ⟨0, mem_bounded_lattice_points_iff.mpr ⟨fun _ => ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hU⟩, Λ.zero_mem⟩⟩
  have h_lt_849 : (0 : ℝ) < B := by exact_mod_cast hB
  have h_loc_7893 : (0 : ℝ) < U := by exact_mod_cast hU
  have hA := lattice_geometric_sum_identity (ι := ι) (B := B) hU hΛ h_loc_16134 c
  have h_loc_22298 : ∑ v ∈ bounded_lattice_points Λ U, (∏ i, normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k)) *
        ∑ j, normSq (1 - circle_coordinate_map U c v j)
      = ∑ j : ι, ((bounded_lattice_points Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => geometric_norm_product_bound hU hB hΛ h_loc_16134 c j
  have hsum : ∑ v ∈ bounded_lattice_points Λ U, (∏ i, normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k)) *
        ∑ j, normSq (1 - circle_coordinate_map U c v j)
      ≤ (2 * Fintype.card ι / B) *
        ∑ v ∈ bounded_lattice_points Λ U, ∏ i, normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k) := by
    rw [h_loc_22298, hA]
    have hmul : (B : ℝ) * ∑ j : ι, ((bounded_lattice_points Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B)
        = 2 * Fintype.card ι * ((bounded_lattice_points Λ U).card * (B : ℝ) ^ Fintype.card ι) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl
        (g := fun _ => 2 * ((bounded_lattice_points Λ U).card : ℝ) * (B : ℝ) ^ Fintype.card ι)
        (fun j _ => by linear_combination ((bounded_lattice_points Λ U).card : ℝ) * mul_prod_ite_eq_twice_pow (B : ℝ) j)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    apply le_of_eq
    rw [div_mul_eq_mul_div, eq_div_iff h_lt_849.ne']
    linarith [hmul]
  obtain ⟨v, h_mem_2323, wed_100⟩ := exists_le_of_weighted_average (bounded_lattice_points Λ U)
    (fun v => ∏ i, normSq (∑ k ∈ range B, circle_coordinate_map U c v i ^ k))
    (fun v => ∑ j, normSq (1 - circle_coordinate_map U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => Finset.prod_nonneg fun i _ => normSq_nonneg _)
    (by rw [hA]; exact mul_pos (by exact_mod_cast h_lt_205) (pow_pos h_lt_849 _)) hsum
  rw [mem_bounded_lattice_points_iff] at h_mem_2323
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem h_mem_2323.2 (hΛ _), fun i => ?_⟩
  have hle : normSq (1 - circle_coordinate_map U c v i) ≤ ∑ j, normSq (1 - circle_coordinate_map U c v j) :=
    Finset.single_le_sum (f := fun j => normSq (1 - circle_coordinate_map U c v j)) (fun j _ => normSq_nonneg _)
      (Finset.mem_univ i)
  have h_lt_382 : 16 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)) ^ 2 ≤ 2 * Fintype.card ι / B :=
    le_trans (round_dist_sq_le_norm_sq ((v i : ℝ) / U - c i)) (hle.trans wed_100)
  have adm_100 : (0 : ℝ) ≤ Fintype.card ι / B := by positivity
  have habs : |2 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    have e : 2 * (Fintype.card ι : ℝ) / B = 2 * (Fintype.card ι / B) := by ring
    nlinarith
  rw [abs_mul, abs_two] at habs
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = |(U : ℝ) * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| := by
        congr 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ = U * |(v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)| := by
        rw [abs_mul, abs_of_pos h_loc_7893]
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        gcongr
        linarith

