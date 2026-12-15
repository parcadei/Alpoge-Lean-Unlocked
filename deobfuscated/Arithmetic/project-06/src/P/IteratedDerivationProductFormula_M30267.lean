module
public import P.UniformTestBounds_M41613

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness

namespace has_adic_valuation

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K}

private theorem iterated_derivation_product_formula (d : Derivation ℚ K K) (M : ℕ) (a b : K) :
    (⇑d)^[M] (a + b) = (⇑d)^[M] a + (⇑d)^[M] b := by
  induction M generalizing a b with
  | zero => rfl
  | succ M ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, map_add, ih]

private theorem iterate_derivation_rat_cast_eq_zero (d : Derivation ℚ K K) (q : ℚ) (k : ℕ) : (⇑d)^[k + 1] (q : K) = 0 := by
  rw [Function.iterate_succ_apply, ← eq_ratCast (algebraMap ℚ K) q, d.map_algebraMap]
  exact Function.iterate_fixed (map_zero d) k

private theorem valuation_rat_cast (hq : ∀ q : ℚ, (q : K) ∈ O) {q : ℚ} (h : q ≠ 0) : O.valuation (q : K) = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff _).2 (hq q))
  have := (O.valuation_le_one_iff _).2 (hq q⁻¹)
  rwa [Rat.cast_inv, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Rat.cast_ne_zero.2 h))] at this

private theorem iterated_deriv_mem_add {d : Derivation ℚ K K} {M : ℕ} {a b : K} (ha : ∀ k ≤ M, (⇑d)^[k] a ∈ O)
    (hb : ∀ k ≤ M, (⇑d)^[k] b ∈ O) : ∀ k ≤ M, (⇑d)^[k] (a + b) ∈ O := fun k hk => by
  rw [iterated_derivation_product_formula]; exact add_mem (ha k hk) (hb k hk)

private theorem iterate_derivation_mul_mem {d : Derivation ℚ K K} : ∀ (M : ℕ) {a b : K}, (∀ k ≤ M, (⇑d)^[k] a ∈ O) →
    (∀ k ≤ M, (⇑d)^[k] b ∈ O) → ∀ k ≤ M, (⇑d)^[k] (a * b) ∈ O
  | 0, a, b, ha, hb, k, hk => by
    obtain rfl : k = 0 := by omega
    exact mul_mem (ha 0 le_rfl) (hb 0 le_rfl)
  | M + 1, a, b, ha, hb, k, hk => by
    cases k with
    | zero => exact mul_mem (ha 0 (Nat.zero_le _)) (hb 0 (Nat.zero_le _))
    | succ k =>
      have ha' : ∀ k ≤ M, (⇑d)^[k] a ∈ O := fun k hk => ha k (by omega)
      have hb' : ∀ k ≤ M, (⇑d)^[k] b ∈ O := fun k hk => hb k (by omega)
      have hda : ∀ k ≤ M, (⇑d)^[k] (d a) ∈ O := fun k hk => by
        rw [← Function.iterate_succ_apply]; exact ha (k + 1) (by omega)
      have hdb : ∀ k ≤ M, (⇑d)^[k] (d b) ∈ O := fun k hk => by
        rw [← Function.iterate_succ_apply]; exact hb (k + 1) (by omega)
      rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact iterated_deriv_mem_add (iterate_derivation_mul_mem M ha' hdb) (iterate_derivation_mul_mem M hb' hda) k (by omega)

private theorem iterated_deriv_mem_adjoin {n M : ℕ} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n} {y : K}
    (hq : ∀ q : ℚ, (q : K) ∈ O) (hz : ∀ l, z l ∈ O) (hD : rational_derivation_coordinate_condition D z) (hy : ∀ k ≤ M, (⇑(D i))^[k] y ∈ O)
    {c : K} (hc : c ∈ Algebra.adjoin ℚ (insert y (Set.range z))) : ∀ k ≤ M, (⇑(D i))^[k] c ∈ O := by
  have log_height_rat_cast_le_1 : ∀ (q : ℚ) (k : ℕ), (⇑(D i))^[k] (q : K) ∈ O := fun q k => by
    cases k with
    | zero => exact hq q
    | succ k => rw [iterate_derivation_rat_cast_eq_zero]; exact zero_mem O
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨l, rfl⟩
    · exact hy
    · intro k _
      cases k with
      | zero => exact hz l
      | succ k =>
        rw [Function.iterate_succ_apply, hD i l]
        split_ifs
        · simpa using log_height_rat_cast_le_1 1 k
        · simpa using log_height_rat_cast_le_1 0 k
  | algebraMap q => intro k _; rw [eq_ratCast]; exact log_height_rat_cast_le_1 q k
  | add x x' _ _ hx hx' => exact iterated_deriv_mem_add hx hx'
  | mul x x' _ _ hx hx' => exact iterate_derivation_mul_mem M hx hx'

variable {n : ℕ} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

private theorem valuation_eq_coordinate_mul_derivative (hS : CommonModulusApproximation_1) (hO : ideal_growth_bound) (hL : uniform_test_valuation_integrality_condition) (ht : IsTranscendenceBasis ℚ z)
    (hD : rational_derivation_coordinate_condition D z) (hA : is_dominant_coordinate O z i) {a : K} (ha : a ≠ 0) (hlt : O.valuation a < 1) :
    O.valuation a = O.valuation (z i) * O.valuation (D i a) := by
  obtain ⟨h, hh⟩ := (hS K n z).2 ht a
  obtain ⟨e, c, he, hc, normalized_weight_parameter_eq⟩ := (hO K O n h z i a ht.1 (hA h) hh ha).2 hlt
  obtain ⟨⟨hq, -⟩, -, -⟩ := hA 0
  have h_loc_8439 : z i ≠ 0 := ht.1.ne_zero i
  have h_ne_zero_468 : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_8439
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  set η := a ^ (e + 1) / z i ^ (c + 1) with hη
  have hlt_103 : η ≠ 0 := div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ h_loc_8439)
  have h_loc_9050 : O.valuation η = 1 := by
    rw [hη, map_div₀, map_pow, map_pow, normalized_weight_parameter_eq, div_self (pow_ne_zero _ h_ne_zero_468)]
  have exh_100 := hL K O n z D i ht hD hA
  obtain ⟨h_loc_1157, -⟩ := exh_100 a |>.1
  obtain ⟨-, h_le_37⟩ := exh_100 η |>.1
  replace h_le_37 := h_le_37 trivial h_loc_9050
  simp only [Derivation.smul_apply, smul_eq_mul] at h_loc_1157 h_le_37
  have h_ne_zero_955 : η * z i ^ (c + 1) = a ^ (e + 1) := div_mul_cancel₀ _ (pow_ne_zero _ h_loc_8439)
  have h_lt_573 : D i (z i) = 1 := by simpa using hD i i
  have h1 : D i (a ^ (e + 1)) = D i (η * z i ^ (c + 1)) := by rw [h_ne_zero_955]
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, h_lt_573] at h1
  simp only [nsmul_eq_mul, smul_eq_mul, mul_one, Nat.add_sub_cancel] at h1
  push_cast at h1
  set w := z i * D i η / η
  set u := z i * D i a / a with hu'
  have hw : w * η = z i * D i η := div_mul_cancel₀ _ hlt_103
  have hu : u * a = z i * D i a := div_mul_cancel₀ _ ha
  have local_valuation_transfer_of_variable_family : (((c + 1 : ℕ) : ℚ) : K) = ((e : K) + 1) * u - w := by
    have eva_108 : η * a * z i ^ (c + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hlt_103 ha) (pow_ne_zero _ h_loc_8439)
    apply mul_right_cancel₀ eva_108
    push_cast
    linear_combination (a * z i ^ (c + 1)) * hw - ((e + 1) * η * z i ^ (c + 1)) * hu - (z i * a) * h1 -
      ((e + 1) * z i * D i a) * h_ne_zero_955
  have hu1 : O.valuation u = 1 := by
    by_contra eva_108
    have hlt' : O.valuation u < 1 := lt_of_le_of_ne h_loc_1157 eva_108
    have he1 : O.valuation ((e : K) + 1) = 1 := by
      have := valuation_rat_cast hq (q := ((e + 1 : ℕ) : ℚ)) (by positivity)
      simpa using this
    have hsum : O.valuation (((e : K) + 1) * u - w) < 1 :=
      Valuation.map_sub_lt _ (by rw [map_mul, he1, one_mul]; exact hlt') h_le_37
    rw [← local_valuation_transfer_of_variable_family, valuation_rat_cast hq (by positivity)] at hsum
    exact lt_irrefl _ hsum
  rw [hu', map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 ha), map_mul] at hu1
  exact hu1.symm

private theorem valuation_eq_uniformizer_pow_1 (hS : CommonModulusApproximation_1) (hO : ideal_growth_bound) (hL : uniform_test_valuation_integrality_condition) (ht : IsTranscendenceBasis ℚ z)
    (hD : rational_derivation_coordinate_condition D z) (hA : is_dominant_coordinate O z i) (k : ℕ) : ∀ a : K, (∀ j ≤ k, (⇑(D i))^[j] a ∈ O) →
    a / z i ^ k ∉ O → ∃ j : ℕ, O.valuation a = O.valuation (z i) ^ j := by
  have h_ne_zero_468 : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ht.1.ne_zero i)
  induction k with
  | zero => intro a ha hn; exact absurd (by simpa using ha 0 le_rfl) hn
  | succ k ih =>
    intro a ha hn
    have ha0 : a ∈ O := ha 0 (Nat.zero_le _)
    have eva_108 : a ≠ 0 := by rintro rfl; exact hn (by simpa using zero_mem O)
    rcases lt_or_eq_of_le ((O.valuation_le_one_iff a).2 ha0) with hlt | heq
    · have hva := valuation_eq_coordinate_mul_derivative hS hO hL ht hD hA eva_108 hlt
      have height_ratio_le : O.valuation (a / z i ^ (k + 1)) = O.valuation (D i a / z i ^ k) := by
        rw [map_div₀, map_div₀, map_pow, map_pow, hva, pow_succ, mul_comm (O.valuation (z i) ^ k),
          mul_div_mul_left _ _ h_ne_zero_468]
      obtain ⟨j, hj⟩ := ih (D i a)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact ha (j + 1) (by omega))
        (fun hm => hn ((O.valuation_le_one_iff _).1 (height_ratio_le ▸ (O.valuation_le_one_iff _).2 hm)))
      exact ⟨j + 1, by rw [hva, hj, pow_succ, mul_comm]⟩
    · exact ⟨0, by rw [heq, pow_zero]⟩

private theorem valuation_bound_of_relative_derivation {N : ℕ} {y : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)} (hS : CommonModulusApproximation_1)
    (hF : exists_integral_denominator) (hO : ideal_growth_bound) (hL : uniform_test_valuation_integrality_condition) (hC : SzpiroConjectureSharp_1) (ht : IsTranscendenceBasis ℚ z)
    (hD : rational_derivation_coordinate_condition D z) (hA : is_dominant_coordinate O z i) (hW : relative_derivation_pair_condition z y W)
    (hN : z i ^ N / eval_section_at_point z y W.derivative ∈ O) (hy : ∀ k ≤ N + 1, (⇑(D i))^[k] y ∈ O) {a : K}
    (hlt : O.valuation a < 1) : a / z i ∈ O := by
  obtain ⟨h, hh⟩ := (hS K n z).2 ht a
  have h_mem_745 : a ∈ O := (O.valuation_le_one_iff a).1 hlt.le
  obtain ⟨b, -, h_arg_13684, hb1⟩ := hF K O n h z i a ht.1 (hA h) hh h_mem_745
  obtain ⟨⟨hq, h_mem_1253⟩, h_loc_12225, -⟩ := hA 0
  have h_loc_8439 : z i ≠ 0 := ht.1.ne_zero i
  have h_ne_zero_468 : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_8439
  have h_ne_zero_609 : eval_section_at_point z y W.derivative ≠ 0 := by obtain ⟨-, -, hd, -⟩ := hW; exact hd
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; simp at hb1
  have hβ := iterated_deriv_mem_adjoin hq h_mem_1253 hD hy (hC K n z y W ht.1 hW (b * a) h_arg_13684)
  have hd := iterated_deriv_mem_adjoin hq h_mem_1253 hD hy (hC K n z y W ht.1 hW 1 isIntegral_one)
  rw [mul_one] at hd
  suffices hm : b * a / z i ∈ O by
    have h_le_7192 : b⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hb1, inv_one])
    have he : a / z i = b⁻¹ * (b * a / z i) := by field_simp
    rw [he]; exact mul_mem h_le_7192 hm
  by_contra hm
  have h1 : eval_section_at_point z y W.derivative * (b * a) / z i ^ (N + 1) ∉ O := fun h' => hm (by
    have he : b * a / z i = (z i ^ N / eval_section_at_point z y W.derivative) *
        (eval_section_at_point z y W.derivative * (b * a) / z i ^ (N + 1)) := by field_simp; ring
    rw [he]; exact mul_mem hN h')
  have h2 : eval_section_at_point z y W.derivative / z i ^ (N + 1) ∉ O := fun h' => by
    have he : (z i)⁻¹ = (z i ^ N / eval_section_at_point z y W.derivative) * (eval_section_at_point z y W.derivative / z i ^ (N + 1)) := by
      field_simp; ring
    have wed_100 := (O.valuation_le_one_iff _).2 (he ▸ mul_mem hN h')
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 h_loc_8439)] at wed_100
    exact absurd h_loc_12225 (not_lt.2 wed_100)
  obtain ⟨j, hj⟩ := valuation_eq_uniformizer_pow_1 hS hO hL ht hD hA (N + 1) _ hβ h1
  obtain ⟨j', hj'⟩ := valuation_eq_uniformizer_pow_1 hS hO hL ht hD hA (N + 1) _ hd h2
  rw [map_mul, hj', map_mul, hb1, one_mul] at hj
  apply hm
  rw [← O.valuation_le_one_iff, map_div₀, map_mul, hb1, one_mul, div_le_one₀ ((Valuation.pos_iff _).2 h_loc_8439)]
  rcases le_or_gt j j' with h_loc_15441 | h_loc_15441
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h_loc_15441
    rw [pow_add, mul_assoc] at hj
    have he : O.valuation (z i) ^ m * O.valuation a = 1 :=
      mul_left_cancel₀ (pow_ne_zero j h_ne_zero_468) (hj.trans (mul_one _).symm)
    have hl : O.valuation (z i) ^ m * O.valuation a < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le' h_loc_12225.le)) hlt
    exact hl.ne he
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h_loc_15441
    rw [pow_add, pow_add, mul_assoc] at hj
    rw [mul_left_cancel₀ (pow_ne_zero j' h_ne_zero_468) hj, pow_one]
    exact mul_le_of_le_one_left' (pow_le_one₀ zero_le' h_loc_12225.le)

end has_adic_valuation

open has_adic_valuation in
public theorem has_adic_valuation_holds : has_adic_valuation := by
  intro hS hF hO hL hC K _ _ O n N z D i y W ht hD hA hW hN hy j x hx
  have exh_100 := hL K O n z D i ht hD hA x
  have h_loc_8439 : z i ≠ 0 := ht.1.ne_zero i
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  by_cases hji : j = i
  · rw [hji]
    obtain ⟨h1, h2⟩ := exh_100.1
    replace h2 := h2 trivial
    simp only [Derivation.smul_apply, smul_eq_mul] at h1 h2
    have core_of_structural_hypotheses : O.valuation (z i * D i x) < 1 := by
      rcases lt_or_eq_of_le ((O.valuation_le_one_iff x).2 hx) with hlt | heq
      · rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hx0)] at h1
        exact lt_of_le_of_lt h1 hlt
      · have := h2 heq
        rwa [map_div₀, heq, div_one] at this
    have he : D i x = z i * D i x / z i := by field_simp
    rw [he]
    exact valuation_bound_of_relative_derivation hS hF hO hL hC ht hD hA hW hN hy core_of_structural_hypotheses
  · obtain ⟨h1, -⟩ := exh_100.2 j hji
    have he : D j x = x * (D j x / x) := by field_simp
    rw [he]
    exact mul_mem hx ((O.valuation_le_one_iff _).1 h1)

end w_arith.polynomial_submodule_integrality_condition
