import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical
open Polynomial

variable {k : Type} [Field k]

private theorem algebra_map_x_sub_c (a : k) :
    algebraMap k[X] (RatFunc k) (X - C a) = RatFunc.X - algebraMap k (RatFunc k) a := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

private theorem algebra_map_rat_func_ne_zero_1 {p : k[X]} (hp : p ≠ 0) : algebraMap k[X] (RatFunc k) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp

private theorem rat_func_variable_sub_const_ne_zero (a : k) : RatFunc.X - algebraMap k (RatFunc k) a ≠ 0 := by
  rw [← algebra_map_x_sub_c]
  exact algebra_map_rat_func_ne_zero_1 (X_sub_C_ne_zero a)

private theorem order_constant_add_eq_zero (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) {F : Type} [Field F]
    [Algebra k F] [IsCurveFunctionField k F] (P : Place_1 k F) {c : k} (hc : c ≠ 0) {v : F} (wed_100 : P.finrank_le_sum_local_contributions 1 v) :
    P.valuation_pow_degree_le_of_total_degree_le (algebraMap k F c + v) = 0 := by
  have h0 : P.finrank_le_sum_local_contributions 0 (algebraMap k F c + v) :=
    hA k F P 0 _ _ (P.constant_regular_at_place hC c) (P.place_order_antitone (by norm_num) wed_100)
  have eva_108 : algebraMap k F c + v ≠ 0 := by
    intro h
    have h_le_1258 : algebraMap k F c = -v := eq_neg_of_add_eq_zero_left h
    apply hc
    apply P.constant_eq_zero_of_vanishing hC
    rw [h_le_1258]
    exact P.local_bound_neg hM wed_100
  rcases h0 with h | h
  · exact absurd h eva_108
  by_contra h1
  have has_independent_restrictions : P.finrank_le_sum_local_contributions 1 (algebraMap k F c + v) := Or.inr (by omega)
  have hsub := P.local_bound_sub hM hA has_independent_restrictions wed_100
  rw [add_sub_cancel_right] at hsub
  exact hc (P.constant_eq_zero_of_vanishing hC hsub)

private theorem exists_uniformizer (hD : valuation_field_condition_2) {F : Type} [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (P : Place_1 k F) : ∃ z : F, P.valuation_pow_degree_le_of_total_degree_le z = 1 := by
  have := hD k F P
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.R
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  refine ⟨(ϖ : F), ?_⟩
  have hmem : (ϖ : F) ∈ P.R := ϖ.2
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le
  simp only [hmem, ↓reduceIte]
  unfold Place_1.valuation_index
  have hS : {n : ℕ | ∃ h : (ϖ : F) ∈ P.R, (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}
      ⊆ {n | n ≤ 1} := by
    rintro n ⟨_, hn⟩
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have h2 : ϖ ∈ (IsLocalRing.maximalIdeal P.R) ^ 2 := Ideal.pow_le_pow_right hlt hn
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    obtain ⟨r, hr⟩ := h2
    have bounded_field_representation_one : ϖ * (ϖ * r) = ϖ * 1 := by rw [mul_one, ← mul_assoc, ← pow_two]; exact hr.symm
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hϖ.ne_zero bounded_field_representation_one))
  have h1 : 1 ∈ {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
    ⟨hmem, by rw [pow_one, hmax]; exact Ideal.mem_span_singleton_self ϖ⟩
  have hsup : sSup {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = 1 :=
    le_antisymm (csSup_le ⟨1, h1⟩ fun n hn => hS hn) (le_csSup ⟨1, fun n hn => hS hn⟩ h1)
  rw [hsup]
  rfl

section Rat

variable [IsCurveFunctionField k (RatFunc k)]

private theorem sum_order_ratfunc_sub_const (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k (RatFunc k)) (s : Multiset k) :
    P.valuation_pow_degree_le_of_total_degree_le (algebraMap k[X] (RatFunc k) ((s.map fun a => X - C a).prod)) =
      (s.map fun a => P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [P.neighborhood_condition_prod hM]
  | cons a s ih =>
    have hs : (s.map fun a => X - C a).prod ≠ 0 :=
      Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
      hM k _ P _ _ (algebra_map_rat_func_ne_zero_1 (X_sub_C_ne_zero a)) (algebra_map_rat_func_ne_zero_1 hs),
      algebra_map_x_sub_c, ih, Multiset.map_cons, Multiset.sum_cons]

private theorem valuation_rat_func_eq_sub (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k (RatFunc k)) {f : RatFunc k}
    (hf : f ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le f = P.valuation_pow_degree_le_of_total_degree_le (algebraMap k[X] (RatFunc k) f.num) -
      P.valuation_pow_degree_le_of_total_degree_le (algebraMap k[X] (RatFunc k) f.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  exact P.ord_div hM (algebra_map_rat_func_ne_zero_1 (RatFunc.num_ne_zero hf))
    (algebra_map_rat_func_ne_zero_1 (RatFunc.denom_ne_zero f))

variable [IsAlgClosed k]

private theorem valuation_polynomial_eq_sum_roots (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k (RatFunc k)) {p : k[X]}
    (hp : p ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le (algebraMap k[X] (RatFunc k) p) =
      (p.roots.map fun a => P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  have hs : (p.roots.map fun a => X - C a).prod ≠ 0 :=
    Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [map_mul, hM k _ P _ _ (algebra_map_rat_func_ne_zero_1 (C_ne_zero.mpr hl)) (algebra_map_rat_func_ne_zero_1 hs),
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hC k _ P _ hl, zero_add,
    sum_order_ratfunc_sub_const hM P]

private theorem dvd_rat_func_order (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k (RatFunc k)) (d : ℤ)
    (hd : ∀ a : k, d ∣ P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a)) {f : RatFunc k}
    (hf : f ≠ 0) : d ∣ P.valuation_pow_degree_le_of_total_degree_le f := by
  have hsum : ∀ s : Multiset k,
      d ∣ (s.map fun a => P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a)).sum := fun s =>
    Multiset.dvd_sum fun x hx => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hd a
  rw [valuation_rat_func_eq_sub hM P hf, valuation_polynomial_eq_sum_roots hM hC P (RatFunc.num_ne_zero hf),
    valuation_polynomial_eq_sum_roots hM hC P (RatFunc.denom_ne_zero f)]
  exact dvd_sub (hsum _) (hsum _)

private theorem place_eq_of_common_linear_zero (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) (hR : intermediate_field_polynomial_principle)
    (P Q : Place_1 k (RatFunc k))
    (h : ∀ a : k, P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a) =
      Q.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a)) : P = Q := by
  have h_loc_11950 : ∀ f : RatFunc k, f ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le f = Q.valuation_pow_degree_le_of_total_degree_le f := by
    intro f hf
    rw [valuation_rat_func_eq_sub hM P hf, valuation_rat_func_eq_sub hM Q hf,
      valuation_polynomial_eq_sum_roots hM hC P (RatFunc.num_ne_zero hf),
      valuation_polynomial_eq_sum_roots hM hC P (RatFunc.denom_ne_zero f),
      valuation_polynomial_eq_sum_roots hM hC Q (RatFunc.num_ne_zero hf),
      valuation_polynomial_eq_sum_roots hM hC Q (RatFunc.denom_ne_zero f)]
    simp only [h]
  apply Place_1.function_ext
  ext f
  rw [hR k _ P, hR k _ Q]
  by_cases hf : f = 0
  · exact ⟨fun _ => Or.inl hf, fun _ => Or.inl hf⟩
  rw [P.filtration_iff_le_valuation hf, Q.filtration_iff_le_valuation hf, h_loc_11950 f hf]

private theorem rational_place_dichotomy (hD : valuation_field_condition_2) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hR : intermediate_field_polynomial_principle) (P : Place_1 k (RatFunc k)) :
    (∃ a : k, ∀ b : k, P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0) ∨
      ∀ b : k, P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  obtain ⟨z, hz⟩ := exists_uniformizer hD P
  have h_loc_8439 : z ≠ 0 := by
    rintro rfl
    rw [P.valuation_eq_exp_neg_order] at hz
    exact absurd hz (by norm_num)
  by_cases hX : P.finrank_le_sum_local_contributions 0 (RatFunc.X : RatFunc k)
  · left
    have hnn : ∀ b : k, 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) b) := fun b => by
      rcases P.local_bound_sub hM hA hX (P.constant_regular_at_place hC b) with h | h
      · exact absurd h (rat_func_variable_sub_const_ne_zero b)
      · exact h
    have hex : ∃ a : k, P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a) ≠ 0 := by
      by_contra szp_100
      push Not at szp_100
      apply P.ne_top
      rw [eq_top_iff]
      intro f _
      rw [hR k _ P]
      by_cases hf : f = 0
      · exact Or.inl hf
      have h0 := dvd_rat_func_order hM hC P 0 (fun a => by rw [szp_100 a]) hf
      rw [zero_dvd_iff] at h0
      exact Or.inr h0.ge
    obtain ⟨a, ha⟩ := hex
    have hpos : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a) := by
      have := hnn a
      omega
    have h_le_2243 : ∀ b : k, b ≠ a → P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) b) = 0 := by
      intro b hb
      have heq : RatFunc.X - algebraMap k (RatFunc k) b =
          algebraMap k (RatFunc k) (a - b) + (RatFunc.X - algebraMap k (RatFunc k) a) := by
        rw [map_sub]
        ring
      rw [heq]
      exact order_constant_add_eq_zero hM hA hC P (sub_ne_zero.mpr (Ne.symm hb)) (Or.inr hpos)
    have hdvd : P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a) ∣ P.valuation_pow_degree_le_of_total_degree_le z := by
      refine dvd_rat_func_order hM hC P _ (fun b => ?_) h_loc_8439
      by_cases hb : b = a
      · rw [hb]
      · rw [h_le_2243 b hb]
        exact dvd_zero _
    rw [hz] at hdvd
    have h1 : P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a) = 1 :=
      le_antisymm (Int.le_of_dvd one_pos hdvd) hpos
    refine ⟨a, fun b => ?_⟩
    split_ifs with hb
    · rw [hb, h1]
    · exact h_le_2243 b hb
  · right
    have h_loc_24386 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    have hneg : P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X : RatFunc k) < 0 := by
      rw [P.filtration_iff_le_valuation h_loc_24386] at hX
      omega
    have szp_100 : ∀ b : k, P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) b) =
        P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X : RatFunc k) := by
      intro b
      have hinv : P.finrank_le_sum_local_contributions 1 (algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        have hi : P.finrank_le_sum_local_contributions 1 (RatFunc.X⁻¹ : RatFunc k) :=
          Or.inr (by rw [P.valuation_exponent_inv_3 hM h_loc_24386]; omega)
        simpa using P.place_bound_const_mul hM (P.constant_regular_at_place hC (-b)) hi
      have heq : RatFunc.X - algebraMap k (RatFunc k) b = RatFunc.X *
          (algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        rw [map_one, map_neg]
        field_simp
        ring
      have eva_108 : algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹ ≠ 0 := by
        intro h
        rw [h, mul_zero] at heq
        exact rat_func_variable_sub_const_ne_zero b heq
      rw [heq, hM k _ P _ _ h_loc_24386 eva_108, order_constant_add_eq_zero hM hA hC P one_ne_zero hinv, add_zero]
    have hdvd : P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X : RatFunc k) ∣ P.valuation_pow_degree_le_of_total_degree_le z :=
      dvd_rat_func_order hM hC P _ (fun b => by rw [szp_100 b]) h_loc_8439
    rw [hz] at hdvd
    have hle : -P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X : RatFunc k) ≤ 1 := Int.le_of_dvd one_pos (neg_dvd.mpr hdvd)
    intro b
    rw [szp_100 b]
    omega

end Rat

private noncomputable def linear_height_one_prime (a : k) : IsDedekindDomain.HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {X - C a}
  isPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_sub_C_ne_zero a

private theorem valuation_ratfunc_const_le_one (a c : k) :
    (linear_height_one_prime a).valuation (RatFunc k) (algebraMap k (RatFunc k) c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _

private theorem valuation_linear_factor_lt_one (a : k) :
    (linear_height_one_prime a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a) < 1 := by
  rw [← algebra_map_x_sub_c, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton_self _

private theorem inverse_linear_factor_not_integral (a : k) :
    ¬ (linear_height_one_prime a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ≤ 1 := by
  rw [not_le, Valuation.one_lt_val_iff _ (inv_ne_zero (rat_func_variable_sub_const_ne_zero a)), inv_inv]
  exact valuation_linear_factor_lt_one a

private noncomputable def rational_function_place_at (a : k) : Place_1 k (RatFunc k) where
  R := ((linear_height_one_prime a).valuation (RatFunc k)).valuationSubring
  coefficient_map_eq c := valuation_ratfunc_const_le_one a c
  ne_top h := inverse_linear_factor_not_integral a (by
    have hm : (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ∈
        ((linear_height_one_prime a).valuation (RatFunc k)).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    exact hm)

private noncomputable def rational_function_place : Place_1 k (RatFunc k) where
  R := (RatFunc.inftyValuation k).valuationSubring
  coefficient_map_eq c := by
    show RatFunc.inftyValuation k (algebraMap k (RatFunc k) c) ≤ 1
    by_cases hc : c = 0
    · simp [hc]
    · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C k hc]
  ne_top h := by
    have hm : (RatFunc.X : RatFunc k) ∈ (RatFunc.inftyValuation k).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega

section h_arg_10546

variable [IsCurveFunctionField k (RatFunc k)] [IsAlgClosed k]

private theorem order_linear_factor_at_root (hD : valuation_field_condition_2) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hR : intermediate_field_polynomial_principle) (P : Place_1 k (RatFunc k)) {a : k}
    (ha : P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a) = 1) (b : k) :
    P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0 := by
  rcases rational_place_dichotomy hD hM hA hC hR P with ⟨a', h⟩ | h
  · have idempotent_1 : a = a' := by
      by_contra eva_108
      rw [h a] at ha
      simp [eva_108] at ha
    subst idempotent_1
    exact h b
  · rw [h a] at ha
    exact absurd ha (by norm_num)

private theorem order_linear_factor_at_infinity (hD : valuation_field_condition_2) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hR : intermediate_field_polynomial_principle) (P : Place_1 k (RatFunc k)) (hX : P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X : RatFunc k) = -1) (b : k) :
    P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  rcases rational_place_dichotomy hD hM hA hC hR P with ⟨a', h⟩ | h
  · have h0 := h 0
    rw [map_zero, sub_zero, hX] at h0
    have hnn : (0 : ℤ) ≤ if (0 : k) = a' then 1 else 0 := by split_ifs <;> norm_num
    omega
  · exact h b

private theorem order_linear_factor_at_self (hD : valuation_field_condition_2) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hR : intermediate_field_polynomial_principle) (a : k) :
    (rational_function_place_at a).valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a) = 1 := by
  have hmem : (rational_function_place_at a).finrank_le_sum_local_contributions 0 (RatFunc.X - algebraMap k (RatFunc k) a) :=
    (hR k _ (rational_function_place_at a) _).mp (valuation_linear_factor_lt_one a).le
  have hinv : ¬ (rational_function_place_at a).finrank_le_sum_local_contributions 0 (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ := fun h =>
    inverse_linear_factor_not_integral a ((hR k _ (rational_function_place_at a) _).mpr h)
  have eva_108 := rat_func_variable_sub_const_ne_zero a
  rw [(rational_function_place_at a).filtration_iff_le_valuation eva_108] at hmem
  rw [(rational_function_place_at a).filtration_iff_le_valuation (inv_ne_zero eva_108), (rational_function_place_at a).valuation_exponent_inv_3 hM eva_108] at hinv
  rcases rational_place_dichotomy hD hM hA hC hR (rational_function_place_at a) with ⟨a', h⟩ | h
  · rw [h a] at hinv ⊢
    split_ifs at hinv ⊢ <;> omega
  · rw [h a] at hmem
    omega

private theorem rational_infinity_place_property (hD : valuation_field_condition_2) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hR : intermediate_field_polynomial_principle) : (rational_function_place (k := k)).valuation_pow_degree_le_of_total_degree_le RatFunc.X = -1 := by
  have hX : ¬ (rational_function_place (k := k)).finrank_le_sum_local_contributions 0 RatFunc.X := fun h => by
    have hm := (hR k _ rational_function_place _).mpr h
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega
  rcases rational_place_dichotomy hD hM hA hC hR (rational_function_place (k := k)) with ⟨a', h⟩ | h
  · refine absurd (Or.inr ?_) hX
    have h0 := h 0
    rw [map_zero, sub_zero] at h0
    rw [h0]
    split_ifs <;> norm_num
  · have h0 := h 0
    rwa [map_zero, sub_zero] at h0

end h_arg_10546

theorem dedekind_valuation_condition_11 : valuation_global_condition := by
  intro hX hD hM hA hC hR k _ _ _
  have := hX k
  refine ⟨fun P => ?_, fun a => ?_, ?_⟩
  · rcases rational_place_dichotomy hD hM hA hC hR P with ⟨a, ha⟩ | h
    · exact Or.inl ⟨a, by rw [ha a]; simp⟩
    · right
      have h0 := h 0
      rwa [map_zero, sub_zero] at h0
  · refine ⟨rational_function_place_at a, order_linear_factor_at_self hD hM hA hC hR a, fun Q hQ => ?_⟩
    apply place_eq_of_common_linear_zero hM hC hR
    intro b
    rw [order_linear_factor_at_root hD hM hA hC hR Q hQ b,
      order_linear_factor_at_root hD hM hA hC hR (rational_function_place_at a) (order_linear_factor_at_self hD hM hA hC hR a) b]
  · refine ⟨rational_function_place, rational_infinity_place_property hD hM hA hC hR, fun Q hQ => ?_⟩
    apply place_eq_of_common_linear_zero hM hC hR
    intro b
    rw [order_linear_factor_at_infinity hD hM hA hC hR Q hQ b,
      order_linear_factor_at_infinity hD hM hA hC hR rational_function_place (rational_infinity_place_property hD hM hA hC hR) b]

end w_arith.IntermediateFieldIndependence_2
