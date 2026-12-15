import Mathlib
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.IntegralMulShiftBound_M05344
import P.ExistsQuarticDuplicationMatrix_M72940

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace residue_matrix_condition_6.V.WeierstrassModel

open Polynomial WeierstrassCurve.Affine NumberField Height

noncomputable section

section Basic

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma eval_cubic_expanded (l x : F) : (f l).eval x = x * (x - 1) * (x - l) := by
  simp [f]

lemma eval_derivative_cubic (l x : F) : (derivative (f l)).eval x = 3 * x ^ 2 + 2 * exists_adjoin_generator_smul_sq l * x + l := by
  simp [f, exists_adjoin_generator_smul_sq, derivative_mul]
  ring

lemma marked_points_card_le (l : F) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    (marked_points l C).ncard ≤ valuation_pow_degree_le_of_total_degree_le l C := by
  unfold valuation_pow_degree_le_of_total_degree_le
  calc (marked_points l C).ncard ≤ (C : Set (MarkedLabel l).toAffine.Point).ncard :=
        Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    _ = Nat.card C := (Nat.card_coe_set_eq _).symm

lemma finite_of_finite_affine_subgroup (l : F) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    (marked_points l C).Finite :=
  (Set.toFinite (C : Set (MarkedLabel l).toAffine.Point)).sdiff

lemma valuation_factor_pos_of_finite (l : F) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] : 0 < valuation_pow_degree_le_of_total_degree_le l C :=
  Nat.card_pos

lemma uniform_exponent_smul_eq_zero (l : F) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
    {T : (MarkedLabel l).toAffine.Point} (hT : T ∈ C) : valuation_pow_degree_le_of_total_degree_le l C • T = 0 := by
  have h := congrArg Subtype.val (card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩))
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h
  exact h

end Basic

section Sums

variable {F : Type} [Field F]

lemma absolute_value_finsum_le (w : AbsoluteValue F ℝ) {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F)
    (B : ℝ) (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ s.ncard * B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs, Set.ncard_eq_toFinset_card s hs]
  calc w (∑ i ∈ hs.toFinset, g i) ≤ ∑ i ∈ hs.toFinset, w (g i) := w.sum_le _ _
    _ ≤ ∑ i ∈ hs.toFinset, B := Finset.sum_le_sum (fun i hi => hB i (hs.mem_toFinset.mp hi))
    _ = hs.toFinset.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma valuation_finsum_le (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_induction _ (fun z => w z ≤ B)
    (fun a b ha hb => (hna a b).trans (max_le ha hb)) (by simpa using hB0)
    (fun i hi => hB i (hs.mem_toFinset.mp hi))

lemma ultrametric_add_le_1 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a + b) ≤ B :=
  (hna a b).trans (max_le ha hb)

lemma sub_le_of_nonarchimedean_of_le (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact ultrametric_add_le_1 w hna ha (by rwa [AbsoluteValue.map_neg])

lemma absolute_value_mul_le (w : AbsoluteValue F ℝ) {a b : F} {A B : ℝ} (ha : w a ≤ A) (hb : w b ≤ B)
    (hA : 0 ≤ A) : w (a * b) ≤ A * B := by
  rw [map_mul]
  exact mul_le_mul ha hb (w.nonneg _) hA

lemma abs_pow_le_max_pow_one (w : AbsoluteValue F ℝ) {a : F} {A : ℝ} (ha : w a ≤ A) (k : ℕ) :
    w (a ^ k) ≤ A ^ k := by
  rw [map_pow]
  exact pow_le_pow_left₀ (w.nonneg _) ha k

lemma absolute_value_nat_mul_le (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) [k.AtLeastTwo]
    {a : F} {B : ℝ} (ha : w a ≤ B) : w ((OfNat.ofNat k : F) * a) ≤ B := by
  have h : w ((k : F) * a) ≤ B := by
    rw [map_mul]
    calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
      _ = B := one_mul B
  exact h

lemma abs_nat_mul_le (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) {a : F} {B : ℝ}
    (ha : w a ≤ B) : w ((k : F) * a) ≤ B := by
  rw [map_mul]
  calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
    _ = B := one_mul B

end Sums

def torsion_local_bound_condition : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation characteristic_locus Γ₀) (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (T : (MarkedLabel l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (definable_exists_of_reindexing T) * v (n : characteristic_locus) ^ 2 ≤ max 1 (v l)

def torsion_global_bound_condition : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (MarkedLabel l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖definable_exists_of_reindexing T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

section MarkedSubalgebraFamily

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

def valuation_of_nonarchimedean (w : FinitePlace F) : Valuation F NNReal where
  toFun x := ⟨w x, w.val.nonneg x⟩
  map_zero' := NNReal.eq (map_zero w)
  map_one' := NNReal.eq (map_one w)
  map_mul' x y := NNReal.eq (map_mul w x y)
  map_add_le_max' x y := by
    have h : w (x + y) ≤ max (w x) (w y) := w.add_le x y
    rcases le_total (w x) (w y) with hxy | hxy
    · have h2 : w (x + y) ≤ w y := h.trans (max_eq_right hxy).le
      exact le_max_of_le_right (NNReal.coe_le_coe.mp h2)
    · have h2 : w (x + y) ≤ w x := h.trans (max_eq_left hxy).le
      exact le_max_of_le_left (NNReal.coe_le_coe.mp h2)

lemma coe_valuation_abs (w : FinitePlace F) (x : F) : ((valuation_of_nonarchimedean w x : NNReal) : ℝ) = w x := rfl

lemma torsion_coordinate_local_bound (hC : torsion_local_bound_condition) (w : FinitePlace F) {l : F} (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1)
    {T : (MarkedLabel l).toAffine.Point} {n : ℕ} (hn : 0 < n) (h_le_4595 : n • T = 0) (hT : T ≠ 0) :
    w (definable_exists_of_reindexing T) * w (n : F) ^ 2 ≤ max 1 (w l) := by
  have h := NNReal.coe_le_coe.mpr (hC F NNReal (valuation_of_nonarchimedean w) l hlo_200 level_ne_one T n hn h_le_4595 hT)
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_max, NNReal.coe_one, coe_valuation_abs] at h
  exact h

lemma eventually_siegel_family_estimate {K : Type} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (T : W₁.toAffine.Point) (n : ℕ) :
    ∃ T' : W₂.toAffine.Point, definable_exists_of_reindexing T' = definable_exists_of_reindexing T ∧ (n • T = 0 → n • T' = 0) ∧ (T ≠ 0 → T' ≠ 0) := by
  subst h
  exact ⟨T, rfl, id, id⟩

lemma base_change_parameter_eq (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    (T : (MarkedLabel l).toAffine.Point) : definable_exists_of_reindexing (eval_eq_zero_of_aeval_eq_zero_of_indep l L T) = algebraMap F L (definable_exists_of_reindexing T) := by
  cases T with
  | zero => simp [definable_exists_of_reindexing, eval_eq_zero_of_aeval_eq_zero_of_indep]; rfl
  | some x y h => rfl

lemma adic_pushout_ne_zero (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    {T : (MarkedLabel l).toAffine.Point} (hT : T ≠ 0) : eval_eq_zero_of_aeval_eq_zero_of_indep l L T ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h => exact Point.some_ne_zero _

lemma torsion_coordinate_quadratic_bound (hC : torsion_global_bound_condition) (w : InfinitePlace F) {l : F} (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1)
    {T : (MarkedLabel l).toAffine.Point} {n : ℕ} (hn : 0 < n) (h_le_4595 : n • T = 0) (hT : T ≠ 0) :
    w (definable_exists_of_reindexing T) ≤ 15 * (n : ℝ) ^ 2 * max 1 (w l) := by
  let _ : Algebra F ℂ := w.embedding.toAlgebra
  have hE : (MarkedLabel l).baseChange ℂ = MarkedLabel (w.embedding l) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, MarkedLabel, exists_adjoin_generator_smul_sq,
      RingHom.algebraMap_toAlgebra, map_zero, map_neg, map_add, map_one]
  obtain ⟨T', hx', hn', hT'⟩ := eventually_siegel_family_estimate hE (eval_eq_zero_of_aeval_eq_zero_of_indep l ℂ T) n
  have h0 : w.embedding l ≠ 0 := (_root_.map_ne_zero _).mpr hlo_200
  have h1 : w.embedding l ≠ 1 := by
    intro h
    apply level_ne_one
    apply w.embedding.injective
    rw [h, map_one]
  have hnb : n • eval_eq_zero_of_aeval_eq_zero_of_indep l ℂ T = 0 := by rw [← map_nsmul, h_le_4595, map_zero]
  have hc := hC (w.embedding l) h0 h1 T' n hn (hn' hnb) (hT' (adic_pushout_ne_zero l ℂ hT))
  rw [hx', base_change_parameter_eq, RingHom.algebraMap_toAlgebra, w.norm_embedding_eq, w.norm_embedding_eq] at hc
  exact hc

end MarkedSubalgebraFamily

section uniform_derivation_property

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
  (l : F) (C : AddSubgroup (MarkedLabel l).toAffine.Point)

lemma exists_smul_translate_of_periodic (hn : (valuation_pow_degree_le_of_total_degree_le l C : F) ≠ 0) :
    P l C = (exists_adjoin_generator_smul_sq l - 3 * variable_degree_and_coeff_le l C) * (3 * (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹ + l := by
  unfold P p
  field_simp

lemma exists_scalar_multiple_of_normalized_form (hn : (valuation_pow_degree_le_of_total_degree_le l C : F) ≠ 0) :
    Q l C = (exists_adjoin_generator_smul_sq l ^ 2 - 3 * (l - 5 * affine_height_le_of_pullback_vanishes l C)) * ((3 * (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹) ^ 2 := by
  unfold Q
  field_simp
  ring

lemma r_eq_of_denominator_ne_zero (hn : (valuation_pow_degree_le_of_total_degree_le l C : F) ≠ 0) :
    R l C = (2 * exists_adjoin_generator_smul_sq l ^ 3 - 9 * (exists_adjoin_generator_smul_sq l * (l - 5 * affine_height_le_of_pullback_vanishes l C)) -
        27 * (4 * (exists_adjoin_generator_smul_sq l * affine_height_le_of_pullback_vanishes l C) + 7 * homogeneous_quotient_span_eq_iff l C)) * (6 * (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹ *
        ((3 * (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹) ^ 2 := by
  unfold R
  field_simp
  ring

end uniform_derivation_property

section h_arg_11651

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma nonarchimedean_subgroup_bound (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) (l : F) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
    (X ι : ℝ) (hX : 1 ≤ X) (hι : 1 ≤ ι) (hl : w l ≤ X) (hx : ∀ T ∈ marked_points l C, w (definable_exists_of_reindexing T) ≤ X)
    (h_loc_12458 : w ((3 * (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹) ≤ ι) (h_loc_5724 : w ((6 * (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹) ≤ ι)
    (form_nonneg_of_mem : (valuation_pow_degree_le_of_total_degree_le l C : F) ≠ 0) :
    w (P l C) ≤ X * ι ∧ w (Q l C) ≤ X ^ 2 * ι ^ 2 ∧ w (R l C) ≤ X ^ 3 * ι ^ 3 := by
  have h_loc_24386 : 0 ≤ X := by linarith
  have tez_100 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have polynomial_differentiation : w (exists_adjoin_generator_smul_sq l) ≤ X := by
    unfold exists_adjoin_generator_smul_sq
    rw [AbsoluteValue.map_neg]
    exact ultrametric_add_le_1 w hna tez_100 hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ T ∈ marked_points l C, w ((derivative (f l)).eval (definable_exists_of_reindexing T)) ≤ X ^ 2 := by
    intro T hT
    have h_loc_6446 := hx T hT
    rw [eval_derivative_cubic]
    refine ultrametric_add_le_1 w hna (ultrametric_add_le_1 w hna ?_ ?_) (hl.trans hX2)
    · exact absolute_value_nat_mul_le w hint 3 (abs_pow_le_max_pow_one w h_loc_6446 2)
    · exact (absolute_value_mul_le w (absolute_value_nat_mul_le w hint 2 polynomial_differentiation) h_loc_6446 h_loc_24386).trans_eq (by ring)
  have hf : ∀ T ∈ marked_points l C, w ((f l).eval (definable_exists_of_reindexing T)) ≤ X ^ 3 := by
    intro T hT
    have h_loc_6446 := hx T hT
    rw [eval_cubic_expanded]
    exact (absolute_value_mul_le w (absolute_value_mul_le w h_loc_6446 (sub_le_of_nonarchimedean_of_le w hna h_loc_6446 tez_100) h_loc_24386) (sub_le_of_nonarchimedean_of_le w hna h_loc_6446 hl)
      (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ marked_points l C,
      w (2 * (f l).eval (definable_exists_of_reindexing T) + definable_exists_of_reindexing T * (derivative (f l)).eval (definable_exists_of_reindexing T)) ≤ X ^ 3 := by
    intro T hT
    refine ultrametric_add_le_1 w hna (absolute_value_nat_mul_le w hint 2 (hf T hT)) ?_
    exact (absolute_value_mul_le w (hx T hT) (hf' T hT) h_loc_24386).trans_eq (by ring)
  have hsx : w (variable_degree_and_coeff_le l C) ≤ X := valuation_finsum_le w hna (finite_of_finite_affine_subgroup l C) _ X h_loc_24386 hx
  have mem_base_of_mem_dvr_localizations : w (affine_height_le_of_pullback_vanishes l C) ≤ X ^ 2 :=
    valuation_finsum_le w hna (finite_of_finite_affine_subgroup l C) _ _ (by positivity) hf'
  have height_pair_one : w (homogeneous_quotient_span_eq_iff l C) ≤ X ^ 3 :=
    valuation_finsum_le w hna (finite_of_finite_affine_subgroup l C) _ _ (by positivity) ht
  have h_mem_945 : w (l - 5 * affine_height_le_of_pullback_vanishes l C) ≤ X ^ 2 := sub_le_of_nonarchimedean_of_le w hna (hl.trans hX2) (absolute_value_nat_mul_le w hint 5 mem_base_of_mem_dvr_localizations)
  refine ⟨?_, ?_, ?_⟩
  · rw [exists_smul_translate_of_periodic l C form_nonneg_of_mem]
    refine ultrametric_add_le_1 w hna (absolute_value_mul_le w (sub_le_of_nonarchimedean_of_le w hna polynomial_differentiation (absolute_value_nat_mul_le w hint 3 hsx)) h_loc_12458 h_loc_24386) ?_
    exact hl.trans (le_mul_of_one_le_right h_loc_24386 hι)
  · rw [exists_scalar_multiple_of_normalized_form l C form_nonneg_of_mem]
    exact absolute_value_mul_le w (sub_le_of_nonarchimedean_of_le w hna (abs_pow_le_max_pow_one w polynomial_differentiation 2) (absolute_value_nat_mul_le w hint 3 h_mem_945))
      (abs_pow_le_max_pow_one w h_loc_12458 2) (by positivity)
  · rw [r_eq_of_denominator_ne_zero l C form_nonneg_of_mem]
    have e1 : w (2 * exists_adjoin_generator_smul_sq l ^ 3) ≤ X ^ 3 := absolute_value_nat_mul_le w hint 2 (abs_pow_le_max_pow_one w polynomial_differentiation 3)
    have e2 : w (9 * (exists_adjoin_generator_smul_sq l * (l - 5 * affine_height_le_of_pullback_vanishes l C))) ≤ X ^ 3 :=
      absolute_value_nat_mul_le w hint 9 ((absolute_value_mul_le w polynomial_differentiation h_mem_945 h_loc_24386).trans_eq (by ring))
    have spe_100 : w (27 * (4 * (exists_adjoin_generator_smul_sq l * affine_height_le_of_pullback_vanishes l C) + 7 * homogeneous_quotient_span_eq_iff l C)) ≤ X ^ 3 :=
      absolute_value_nat_mul_le w hint 27 (ultrametric_add_le_1 w hna (absolute_value_nat_mul_le w hint 4
        ((absolute_value_mul_le w polynomial_differentiation mem_base_of_mem_dvr_localizations h_loc_24386).trans_eq (by ring))) (absolute_value_nat_mul_le w hint 7 height_pair_one))
    have hA := sub_le_of_nonarchimedean_of_le w hna (sub_le_of_nonarchimedean_of_le w hna e1 e2) spe_100
    exact (absolute_value_mul_le w (absolute_value_mul_le w hA h_loc_5724 (by positivity)) (abs_pow_le_max_pow_one w h_loc_12458 2)
      (by positivity)).trans_eq (by ring)

end h_arg_11651

section h_arg_8733

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma weight_numeral_mul (w : AbsoluteValue F ℝ) (log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, w (k : F) = k) (k : ℕ) [k.AtLeastTwo]
    (a : F) : w ((OfNat.ofNat k : F) * a) = (OfNat.ofNat k : ℝ) * w a := by
  show w ((k : F) * a) = (k : ℝ) * w a
  rw [map_mul, log_height_nat_cast_le_finrank_mul]

lemma abs_sub_le_add_1 (w : AbsoluteValue F ℝ) (a b : F) : w (a - b) ≤ w a + w b := by
  rw [sub_eq_add_neg]
  exact (w.add_le _ _).trans_eq (by rw [AbsoluteValue.map_neg])

lemma archimedean_subgroup_bound (w : AbsoluteValue F ℝ) (log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, w (k : F) = k) (l : F)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X)
    (hx : ∀ T ∈ marked_points l C, w (definable_exists_of_reindexing T) ≤ X) (form_nonneg_of_mem : (valuation_pow_degree_le_of_total_degree_le l C : F) ≠ 0) :
    w (P l C) ≤ 3 * X ∧ w (Q l C) ≤ 15 * X ^ 2 ∧ w (R l C) ≤ 110 * X ^ 3 := by
  set N : ℝ := (valuation_pow_degree_le_of_total_degree_le l C : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_cast.mpr (valuation_factor_pos_of_finite l C)
  have h_loc_24386 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_le_4943 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have h_le_7814 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN1
  have h_le_4803 : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN1
  have h_le_5601 : w (valuation_pow_degree_le_of_total_degree_le l C : F) = N := log_height_nat_cast_le_finrank_mul _
  have hcard : ((marked_points l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast marked_points_card_le l C
  have hsum : ∀ (g : (MarkedLabel l).toAffine.Point → F) (B : ℝ), 0 ≤ B → (∀ T ∈ marked_points l C, w (g T) ≤ B) →
      w (∑ᶠ T ∈ marked_points l C, g T) ≤ N * B := fun g B hB h =>
    (absolute_value_finsum_le w (finite_of_finite_affine_subgroup l C) g B h).trans (mul_le_mul_of_nonneg_right hcard hB)
  have polynomial_differentiation : w (exists_adjoin_generator_smul_sq l) ≤ 2 * X := by
    unfold exists_adjoin_generator_smul_sq
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ T ∈ marked_points l C, w ((derivative (f l)).eval (definable_exists_of_reindexing T)) ≤ 8 * X ^ 2 := by
    intro T hT
    have h_loc_6446 := hx T hT
    rw [eval_derivative_cubic]
    have e1 := w.add_le (3 * definable_exists_of_reindexing T ^ 2 + 2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing T) l
    have e2 := w.add_le (3 * definable_exists_of_reindexing T ^ 2) (2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing T)
    rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 3, map_mul, weight_numeral_mul w log_height_nat_cast_le_finrank_mul 2, map_pow] at e2
    have p1 : w (definable_exists_of_reindexing T) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) h_loc_6446 2
    have p2 : w (exists_adjoin_generator_smul_sq l) * w (definable_exists_of_reindexing T) ≤ (2 * X) * X := mul_le_mul polynomial_differentiation h_loc_6446 (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ T ∈ marked_points l C, w ((f l).eval (definable_exists_of_reindexing T)) ≤ 4 * X ^ 3 := by
    intro T hT
    have h_loc_6446 := hx T hT
    rw [eval_cubic_expanded]
    have bracket_quadratic_form_le : w (definable_exists_of_reindexing T - 1) ≤ 2 * X := by
      have := abs_sub_le_add_1 w (definable_exists_of_reindexing T) 1
      rw [map_one] at this
      linarith
    have definable_formula_exists_arrays : w (definable_exists_of_reindexing T - l) ≤ 2 * X := by
      have := abs_sub_le_add_1 w (definable_exists_of_reindexing T) l
      linarith
    exact (absolute_value_mul_le w (absolute_value_mul_le w h_loc_6446 bracket_quadratic_form_le h_loc_24386) definable_formula_exists_arrays (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ marked_points l C,
      w (2 * (f l).eval (definable_exists_of_reindexing T) + definable_exists_of_reindexing T * (derivative (f l)).eval (definable_exists_of_reindexing T)) ≤ 16 * X ^ 3 := by
    intro T hT
    have e := w.add_le (2 * (f l).eval (definable_exists_of_reindexing T)) (definable_exists_of_reindexing T * (derivative (f l)).eval (definable_exists_of_reindexing T))
    rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 2, map_mul] at e
    have p := mul_le_mul (hx T hT) (hf' T hT) (w.nonneg _) h_loc_24386
    have := hf T hT
    nlinarith
  have hsx : w (variable_degree_and_coeff_le l C) ≤ N * X := hsum _ X h_loc_24386 hx
  have mem_base_of_mem_dvr_localizations : w (affine_height_le_of_pullback_vanishes l C) ≤ N * (8 * X ^ 2) := hsum _ _ (by positivity) hf'
  have height_pair_one : w (homogeneous_quotient_span_eq_iff l C) ≤ N * (16 * X ^ 3) := hsum _ _ (by positivity) ht
  have h3 : w ((3 * (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹) = (3 * N)⁻¹ := by
    rw [map_inv₀, weight_numeral_mul w log_height_nat_cast_le_finrank_mul 3, h_le_5601]
  have abv_100 : w ((6 * (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹) = (6 * N)⁻¹ := by
    rw [map_inv₀, weight_numeral_mul w log_height_nat_cast_le_finrank_mul 6, h_le_5601]
  have h_mem_945 : w (l - 5 * affine_height_le_of_pullback_vanishes l C) ≤ X + 40 * N * X ^ 2 := by
    have := abs_sub_le_add_1 w l (5 * affine_height_le_of_pullback_vanishes l C)
    rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 5] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [exists_smul_translate_of_periodic l C form_nonneg_of_mem]
    have e1 := w.add_le ((exists_adjoin_generator_smul_sq l - 3 * variable_degree_and_coeff_le l C) * (3 * (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹) l
    rw [map_mul, h3] at e1
    have e2 := abs_sub_le_add_1 w (exists_adjoin_generator_smul_sq l) (3 * variable_degree_and_coeff_le l C)
    rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 3] at e2
    have spe_100 : w (exists_adjoin_generator_smul_sq l - 3 * variable_degree_and_coeff_le l C) * (3 * N)⁻¹ ≤ 2 * X := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [exists_scalar_multiple_of_normalized_form l C form_nonneg_of_mem, map_mul, map_pow, h3]
    have e1 := abs_sub_le_add_1 w (exists_adjoin_generator_smul_sq l ^ 2) (3 * (l - 5 * affine_height_le_of_pullback_vanishes l C))
    rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 3, map_pow] at e1
    have p1 : w (exists_adjoin_generator_smul_sq l) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (w.nonneg _) polynomial_differentiation 2
    have e2 : w (exists_adjoin_generator_smul_sq l ^ 2 - 3 * (l - 5 * affine_height_le_of_pullback_vanishes l C)) ≤ 127 * N * X ^ 2 := by nlinarith
    have spe_100 : 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 ≤ 15 * X ^ 2 := by
      rw [show 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 = 127 / 9 * X ^ 2 * N⁻¹ by field_simp; norm_num]
      have : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
      have : 0 ≤ N⁻¹ := by positivity
      nlinarith
    calc _ ≤ 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ _ := spe_100
  · rw [r_eq_of_denominator_ne_zero l C form_nonneg_of_mem, map_mul, map_mul, map_pow, h3, abv_100]
    have e1 := abs_sub_le_add_1 w (2 * exists_adjoin_generator_smul_sq l ^ 3 - 9 * (exists_adjoin_generator_smul_sq l * (l - 5 * affine_height_le_of_pullback_vanishes l C)))
      (27 * (4 * (exists_adjoin_generator_smul_sq l * affine_height_le_of_pullback_vanishes l C) + 7 * homogeneous_quotient_span_eq_iff l C))
    have e2 := abs_sub_le_add_1 w (2 * exists_adjoin_generator_smul_sq l ^ 3) (9 * (exists_adjoin_generator_smul_sq l * (l - 5 * affine_height_le_of_pullback_vanishes l C)))
    have spe_100 := w.add_le (4 * (exists_adjoin_generator_smul_sq l * affine_height_le_of_pullback_vanishes l C)) (7 * homogeneous_quotient_span_eq_iff l C)
    rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 27] at e1
    rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 2, weight_numeral_mul w log_height_nat_cast_le_finrank_mul 9, map_pow, map_mul] at e2
    rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 4, weight_numeral_mul w log_height_nat_cast_le_finrank_mul 7, map_mul] at spe_100
    have p1 : w (exists_adjoin_generator_smul_sq l) ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ (w.nonneg _) polynomial_differentiation 3
    have p2 : w (exists_adjoin_generator_smul_sq l) * w (l - 5 * affine_height_le_of_pullback_vanishes l C) ≤ (2 * X) * (X + 40 * N * X ^ 2) :=
      mul_le_mul polynomial_differentiation h_mem_945 (w.nonneg _) (by positivity)
    have projection_eq_of_bracket_eq_zero : w (exists_adjoin_generator_smul_sq l) * w (affine_height_le_of_pullback_vanishes l C) ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul polynomial_differentiation mem_base_of_mem_dvr_localizations (w.nonneg _) (by positivity)
    have finite_prime_condition_of_max_valuation_diff : w (2 * exists_adjoin_generator_smul_sq l ^ 3 - 9 * (exists_adjoin_generator_smul_sq l * (l - 5 * affine_height_le_of_pullback_vanishes l C)) -
        27 * (4 * (exists_adjoin_generator_smul_sq l * affine_height_le_of_pullback_vanishes l C) + 7 * homogeneous_quotient_span_eq_iff l C)) ≤ 5506 * N * X ^ 3 := by nlinarith
    have integral_polynomial_hypothesis_of_aux_conditions : 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 ≤ 110 * X ^ 3 := by
      rw [show 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 = 5506 / 54 * X ^ 3 * (N ^ 2)⁻¹ by
        field_simp; norm_num]
      have : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
      have : 0 ≤ (N ^ 2)⁻¹ := by positivity
      have : 0 ≤ X ^ 3 := by positivity
      nlinarith
    calc _ ≤ 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 := by
          gcongr
      _ ≤ _ := integral_polynomial_hypothesis_of_aux_conditions

end h_arg_8733

section h_arg_2065

lemma log_mul_le_of_factorial_bound (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (h_le_5319 : K ≤ 6 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (6 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h_lt_382 : (16 : ℝ) * Real.log (6 * (n : ℝ)) = Real.log ((6 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [h_lt_382]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul h_le_5319 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

lemma log_mul_pow_le_1 (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (h_le_5319 : K ≤ 2 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h_lt_382 : (16 : ℝ) * Real.log (2 * (n : ℝ)) = Real.log ((2 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [h_lt_382]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul h_le_5319 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma finite_place_nat_cast_le_one_6 (v : FinitePlace F) (k : ℕ) : v (k : F) ≤ 1 := by
  simpa using residue_matrix_condition_6.G.NumberFieldHeights.finite_place_int_cast_le_one_1 v (k : ℤ)

lemma log_height_parameter_le (l : F) :
    logHeight₁ (a l) ≤ 2 * logHeight₁ l + (Module.finrank ℚ F : ℝ) * Real.log 4 := by
  have e0 : a l = (2 * l * (l - 1))⁻¹ := by unfold a; rw [one_div]
  rw [e0, logHeight₁_inv]
  have h1 := logHeight₁_mul_le (2 * l) (l - 1)
  have h2 := logHeight₁_mul_le (2 : F) l
  have h3 := logHeight₁_sub_le l (1 : F)
  have h4 := logHeight₁_add_le (1 : F) 1
  rw [logHeight₁_one] at h3 h4
  rw [one_add_one_eq_two] at h4
  rw [totalWeight_eq_finrank] at h3 h4
  have h_le_3210 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h_le_3210]
  linarith

theorem log_bound_of_weierstrass (h_loc_14091 : torsion_local_bound_condition) (h_loc_4856 : torsion_global_bound_condition) : weierstrass_height_condition_16 := by
  intro F _ _ _ l hlo_200 level_ne_one C _
  have hn : 0 < valuation_pow_degree_le_of_total_degree_le l C := valuation_factor_pos_of_finite l C
  have form_nonneg_of_mem : (valuation_pow_degree_le_of_total_degree_le l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (valuation_pow_degree_le_of_total_degree_le l C : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 5 → F := ![l, 1, P l C, Q l C, R l C] with hy
  set c : ℝ := 400000 * (valuation_pow_degree_le_of_total_degree_le l C : ℝ) ^ 6 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (valuation_pow_degree_le_of_total_degree_le l C : ℝ) ^ 6 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 5),
      v (y i) ≤ max 1 (v l) ^ 3 * ((v ((6 * valuation_pow_degree_le_of_total_degree_le l C : ℕ) : F))⁻¹) ^ 9 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    have hcast : ((6 * valuation_pow_degree_le_of_total_degree_le l C : ℕ) : F) = 6 * (valuation_pow_degree_le_of_total_degree_le l C : F) := by push_cast; ring
    rw [hcast]
    set ι := (v (6 * (valuation_pow_degree_le_of_total_degree_le l C : F)))⁻¹ with hι
    have hpos : 0 < v (6 * (valuation_pow_degree_le_of_total_degree_le l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) form_nonneg_of_mem)
    have hnpos : 0 < v (valuation_pow_degree_le_of_total_degree_le l C : F) := FinitePlace.pos_iff.mpr form_nonneg_of_mem
    have h_lt_723 : 0 < v (3 * (valuation_pow_degree_le_of_total_degree_le l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) form_nonneg_of_mem)
    have h_le_5710 : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      have := finite_place_nat_cast_le_one_6 v (6 * valuation_pow_degree_le_of_total_degree_le l C)
      push_cast at this
      exact this
    have h_loc_5391 : v (6 * (valuation_pow_degree_le_of_total_degree_le l C : F)) ≤ v (3 * (valuation_pow_degree_le_of_total_degree_le l C : F)) := by
      rw [show (6 : F) * (valuation_pow_degree_le_of_total_degree_le l C : F) = 2 * (3 * (valuation_pow_degree_le_of_total_degree_le l C : F)) by ring, map_mul]
      have := finite_place_nat_cast_le_one_6 v 2
      push_cast at this
      nlinarith [v.val.nonneg (3 * (valuation_pow_degree_le_of_total_degree_le l C : F))]
    have h_loc_1324 : v (6 * (valuation_pow_degree_le_of_total_degree_le l C : F)) ≤ v (valuation_pow_degree_le_of_total_degree_le l C : F) := by
      rw [map_mul]
      have := finite_place_nat_cast_le_one_6 v 6
      push_cast at this
      nlinarith [v.val.nonneg (valuation_pow_degree_le_of_total_degree_le l C : F)]
    have h_loc_12458 : v ((3 * (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹) ≤ ι := by
      rw [map_inv₀, hι]; exact inv_anti₀ hpos h_loc_5391
    have h_loc_5724 : v ((6 * (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹) ≤ ι := by rw [map_inv₀]
    have h_loc_22563 : (v (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹ ≤ ι := by rw [hι]; exact inv_anti₀ hpos h_loc_1324
    have hx : ∀ T ∈ marked_points l C, v (definable_exists_of_reindexing T) ≤ m * ι ^ 2 := by
      intro T hT
      have h := torsion_coordinate_local_bound h_loc_14091 v hlo_200 level_ne_one hn (uniform_exponent_smul_eq_zero l C hT.1) hT.2
      have h2 : v (definable_exists_of_reindexing T) ≤ m * ((v (valuation_pow_degree_le_of_total_degree_le l C : F))⁻¹) ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact h
      exact h2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_loc_22563 2) (by positivity))
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_le_5710)
    obtain ⟨hP, hQ, hR⟩ := nonarchimedean_subgroup_bound v.val (fun x y => v.add_le x y) (finite_place_nat_cast_le_one_6 v) l C (m * ι ^ 2) ι
      hX h_le_5710 (hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_le_5710))) hx h_loc_12458 h_loc_5724 form_nonneg_of_mem
    have mon : ∀ a b : ℕ, a ≤ 3 → b ≤ 9 → m ^ a * ι ^ b ≤ m ^ 3 * ι ^ 9 := fun a b ha hb =>
      mul_le_mul (pow_le_pow_right₀ hm1 ha) (pow_le_pow_right₀ h_le_5710 hb) (by positivity)
        (by positivity)
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ m ^ 1 * ι ^ 0 by simpa using hlm).trans (mon 1 0 (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      simpa using mon 0 0 (by norm_num) (by norm_num)
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ m ^ 1 * ι ^ 3 by
        refine hP.trans_eq ?_; ring).trans (mon 1 3 (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ m ^ 2 * ι ^ 6 by
        refine hQ.trans_eq ?_; ring).trans (mon 2 6 (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ m ^ 3 * ι ^ 9 by
        refine hR.trans_eq ?_; ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 5), v (y i) ≤ c * max 1 (v l) ^ 3 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (valuation_pow_degree_le_of_total_degree_le l C : ℝ) with hN
    set X : ℝ := 15 * N ^ 2 * m with h_mem_1673
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_mem_1673]; nlinarith
    have hx : ∀ T ∈ marked_points l C, v (definable_exists_of_reindexing T) ≤ X := fun T hT =>
      torsion_coordinate_quadratic_bound h_loc_4856 v hlo_200 level_ne_one hn (uniform_exponent_smul_eq_zero l C hT.1) hT.2
    obtain ⟨hP, hQ, hR⟩ := archimedean_subgroup_bound v.val (fun k => InfinitePlace.map_natCast v k) l C X hX
      (hlm.trans (by rw [h_mem_1673]; nlinarith)) hx form_nonneg_of_mem
    have h_le_5182 : ∀ e : ℕ, e ≤ 6 → N ^ e ≤ N ^ 6 := fun e he => pow_le_pow_right₀ hN1 he
    have thr_100 : ∀ e : ℕ, e ≤ 3 → m ^ e ≤ m ^ 3 := fun e he => pow_le_pow_right₀ hm1 he
    have commute_adjoin_of_commute_pow : ∀ (K : ℝ) (a b : ℕ), 0 ≤ K → K ≤ 400000 → a ≤ 6 → b ≤ 3 →
        K * N ^ a * m ^ b ≤ c * m ^ 3 := by
      intro K a b hK0 hK hab h_ne_zero_1195
      rw [hc]
      have h1 := h_le_5182 a hab
      have h2 := thr_100 b h_ne_zero_1195
      have : 0 ≤ N ^ a := by positivity
      have : 0 ≤ m ^ b := by positivity
      calc K * N ^ a * m ^ b ≤ 400000 * N ^ 6 * m ^ 3 := by gcongr
        _ = _ := rfl
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ 1 * N ^ 0 * m ^ 1 by simpa using hlm).trans
        (commute_adjoin_of_commute_pow 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      exact (show v (1 : F) ≤ 1 * N ^ 0 * m ^ 0 by simp).trans
        (commute_adjoin_of_commute_pow 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ 45 * N ^ 2 * m ^ 1 by
        refine hP.trans_eq ?_; rw [h_mem_1673]; ring).trans
        (commute_adjoin_of_commute_pow 45 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ 3375 * N ^ 4 * m ^ 2 by
        refine hQ.trans_eq ?_; rw [h_mem_1673]; ring).trans
        (commute_adjoin_of_commute_pow 3375 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ 371250 * N ^ 6 * m ^ 3 by
        refine hR.trans_eq ?_; rw [h_mem_1673]; ring).trans
        (commute_adjoin_of_commute_pow 371250 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hG := residue_matrix_condition_6.G.modular_matrix_family_theorem F (Fin 5) y l 3 9 (6 * valuation_pow_degree_le_of_total_degree_le l C) c (by omega) hc1 hfin hinf
  set u : Fin 6 → F := ![1, 1, a l, 1, 1, 1] with hu
  set exponent_table : Fin 6 → F := ![1, l, 1, P l C, Q l C, R l C] with h_le_5332
  have e1 : characteristic_points l C = u * exponent_table := by
    funext i; fin_cases i <;> simp [characteristic_points, hu, h_le_5332]
  have e2 : exponent_table = residue_matrix_condition_6.G.extend_coordinates_1 y ∘ finSuccEquiv 5 := by
    funext i; fin_cases i <;> simp [h_le_5332, hy, residue_matrix_condition_6.G.extend_coordinates_1, finSuccEquiv] <;> rfl
  have spe_100 : u = ![a l, 1] ∘ (![1, 1, 0, 1, 1, 1] : Fin 6 → Fin 2) := by
    funext i; fin_cases i <;> rfl
  have hsplit : logHeight (characteristic_points l C) ≤ logHeight₁ (a l) + logHeight (residue_matrix_condition_6.G.extend_coordinates_1 y) := by
    rw [e1]
    refine (logHeight_mul_le u exponent_table).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [spe_100, logHeight₁_eq_logHeight]
      exact logHeight_comp_le _ _
    · rw [e2, logHeight_comp_equiv]
  have hA := log_height_parameter_le l
  have hb1 := residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have has_matrix_derivative_at_ratio : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log 4 + Real.log c ≤ 16 * Real.log (6 * (valuation_pow_degree_le_of_total_degree_le l C : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity), hc, ← mul_assoc]
    exact log_mul_le_of_factorial_bound (valuation_pow_degree_le_of_total_degree_le l C) hn _ (by norm_num) (by norm_num) 6 (by norm_num)
  have hcast : (((6 * valuation_pow_degree_le_of_total_degree_le l C : ℕ) : ℝ)) = 6 * (valuation_pow_degree_le_of_total_degree_le l C : ℝ) := by push_cast; ring
  rw [hcast] at hG
  rw [div_le_iff₀ has_matrix_derivative_at_ratio]
  have hm := mul_le_mul_of_nonneg_left hL has_matrix_derivative_at_ratio.le
  rw [hb1] at hA hG
  push_cast at hG
  nlinarith [hsplit, hA, hG, hm]

end h_arg_2065

def weierstrass_compatibility_condition : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C], paired_compatibility_data l hl ∉ C →
      recursive_weight_bound l C = (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) * l +
        ∑ᶠ T ∈ marked_points l C, (2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing (T + paired_compatibility_data l hl) + 3 * definable_exists_of_reindexing (T + paired_compatibility_data l hl) ^ 2)

section h_arg_10024

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma paired_add_self_eq_zero (l : F) (hl : l ≠ 0) : paired_compatibility_data l hl + paired_compatibility_data l hl = 0 := by
  unfold paired_compatibility_data
  exact Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, MarkedLabel])

theorem number_field_log_estimate_19 (h_loc_14091 : torsion_local_bound_condition) (h_loc_4856 : torsion_global_bound_condition) (h_le_2747 : weierstrass_compatibility_condition) : affine_height_recursive_weight_bound := by
  intro F _ _ _ l hl level_ne_one C _ he0
  have hn : 0 < valuation_pow_degree_le_of_total_degree_le l C := valuation_factor_pos_of_finite l C
  have form_nonneg_of_mem : (valuation_pow_degree_le_of_total_degree_le l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (valuation_pow_degree_le_of_total_degree_le l C : ℝ) := Nat.one_le_cast.mpr hn
  have h_loc_108 := paired_add_self_eq_zero l hl
  have h_loc_11624 : -paired_compatibility_data l hl = paired_compatibility_data l hl := neg_eq_of_add_eq_zero_right h_loc_108
  have hS : ∀ T ∈ marked_points l C, (2 * valuation_pow_degree_le_of_total_degree_le l C) • (T + paired_compatibility_data l hl) = 0 ∧ T + paired_compatibility_data l hl ≠ 0 := by
    intro T hT
    refine ⟨?_, ?_⟩
    · rw [nsmul_add, mul_nsmul' T, uniform_exponent_smul_eq_zero l C hT.1, nsmul_zero, zero_add, mul_nsmul,
        two_nsmul, h_loc_108, nsmul_zero]
    · intro h
      apply he0
      have h2 := eq_neg_of_add_eq_zero_left h
      rw [h_loc_11624] at h2
      rw [← h2]
      exact hT.1
  have h2n : 0 < 2 * valuation_pow_degree_le_of_total_degree_le l C := by omega
  have length_condition := h_le_2747 F l hl level_ne_one C he0
  set y : Fin 1 → F := ![recursive_weight_bound l C] with hy
  set c : ℝ := 28800 * (valuation_pow_degree_le_of_total_degree_le l C : ℝ) ^ 5 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (valuation_pow_degree_le_of_total_degree_le l C : ℝ) ^ 5 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 1),
      v (y i) ≤ max 1 (v l) ^ 2 * ((v ((2 * valuation_pow_degree_le_of_total_degree_le l C : ℕ) : F))⁻¹) ^ 4 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set ι := (v ((2 * valuation_pow_degree_le_of_total_degree_le l C : ℕ) : F))⁻¹ with hι
    have hpos : 0 < v ((2 * valuation_pow_degree_le_of_total_degree_le l C : ℕ) : F) :=
      FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr h2n.ne')
    have h_le_5710 : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      exact finite_place_nat_cast_le_one_6 v _
    have h_loc_24386 : 0 ≤ m * ι ^ 2 := by positivity
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_le_5710)
    have hX2 : m * ι ^ 2 ≤ (m * ι ^ 2) ^ 2 := by nlinarith
    have h_diff_62 : v l ≤ m * ι ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_le_5710))
    have hx : ∀ T ∈ marked_points l C, v (definable_exists_of_reindexing (T + paired_compatibility_data l hl)) ≤ m * ι ^ 2 := by
      intro T hT
      have h := torsion_coordinate_local_bound h_loc_14091 v hl level_ne_one h2n (hS T hT).1 (hS T hT).2
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hna : ∀ x y : F, v.val (x + y) ≤ max (v.val x) (v.val y) := fun x y => v.add_le x y
    have tez_100 : v.val 1 ≤ m * ι ^ 2 := by rw [map_one]; exact hX
    have polynomial_differentiation : v.val (exists_adjoin_generator_smul_sq l) ≤ m * ι ^ 2 := by
      unfold exists_adjoin_generator_smul_sq
      rw [AbsoluteValue.map_neg]
      exact ultrametric_add_le_1 v.val hna tez_100 h_diff_62
    fin_cases i
    show v (recursive_weight_bound l C) ≤ _
    rw [length_condition]
    refine (ultrametric_add_le_1 v.val hna (abs_nat_mul_le v.val (finite_place_nat_cast_le_one_6 v) _ (h_diff_62.trans hX2))
      (valuation_finsum_le v.val hna (finite_of_finite_affine_subgroup l C) _ _ (by positivity) ?_)).trans_eq (by ring)
    intro T hT
    exact ultrametric_add_le_1 v.val hna ((absolute_value_mul_le v.val (absolute_value_nat_mul_le v.val (finite_place_nat_cast_le_one_6 v) 2 polynomial_differentiation) (hx T hT)
      h_loc_24386).trans_eq (by ring)) (absolute_value_nat_mul_le v.val (finite_place_nat_cast_le_one_6 v) 3 (abs_pow_le_max_pow_one v.val (hx T hT) 2))
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 1), v (y i) ≤ c * max 1 (v l) ^ 2 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (valuation_pow_degree_le_of_total_degree_le l C : ℝ) with hN
    set X : ℝ := 60 * N ^ 2 * m with h_mem_1673
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_mem_1673]; nlinarith
    have h_loc_24386 : 0 ≤ X := by linarith
    have h_diff_62 : v l ≤ X := hlm.trans (by rw [h_mem_1673]; nlinarith)
    have hx : ∀ T ∈ marked_points l C, v (definable_exists_of_reindexing (T + paired_compatibility_data l hl)) ≤ X := by
      intro T hT
      have h := torsion_coordinate_quadratic_bound h_loc_4856 v hl level_ne_one h2n (hS T hT).1 (hS T hT).2
      rw [h_mem_1673, hN]
      push_cast at h
      linarith
    have log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, v.val (k : F) = k := fun k => InfinitePlace.map_natCast v k
    have polynomial_differentiation : v.val (exists_adjoin_generator_smul_sq l) ≤ 2 * X := by
      unfold exists_adjoin_generator_smul_sq
      rw [AbsoluteValue.map_neg]
      have := v.val.add_le 1 l
      rw [map_one] at this
      have : v.val l ≤ X := h_diff_62
      linarith
    have h_loc_5629 : ∀ T ∈ marked_points l C,
        v.val (2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing (T + paired_compatibility_data l hl) + 3 * definable_exists_of_reindexing (T + paired_compatibility_data l hl) ^ 2) ≤ 7 * X ^ 2 := by
      intro T hT
      have e := v.val.add_le (2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing (T + paired_compatibility_data l hl)) (3 * definable_exists_of_reindexing (T + paired_compatibility_data l hl) ^ 2)
      rw [map_mul, weight_numeral_mul v.val log_height_nat_cast_le_finrank_mul 2, weight_numeral_mul v.val log_height_nat_cast_le_finrank_mul 3, map_pow] at e
      have h_loc_6446 : v.val (definable_exists_of_reindexing (T + paired_compatibility_data l hl)) ≤ X := hx T hT
      have p1 : v.val (definable_exists_of_reindexing (T + paired_compatibility_data l hl)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (v.val.nonneg _) h_loc_6446 2
      have p2 : v.val (exists_adjoin_generator_smul_sq l) * v.val (definable_exists_of_reindexing (T + paired_compatibility_data l hl)) ≤ 2 * X * X :=
        mul_le_mul polynomial_differentiation h_loc_6446 (v.val.nonneg _) (by positivity)
      nlinarith
    have hcard : ((marked_points l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast marked_points_card_le l C
    have hsum := (absolute_value_finsum_le v.val (finite_of_finite_affine_subgroup l C) _ _ h_loc_5629).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
    fin_cases i
    show v (recursive_weight_bound l C) ≤ _
    rw [length_condition]
    have e := v.val.add_le ((valuation_pow_degree_le_of_total_degree_le l C : F) * l)
      (∑ᶠ T ∈ marked_points l C, (2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing (T + paired_compatibility_data l hl) + 3 * definable_exists_of_reindexing (T + paired_compatibility_data l hl) ^ 2))
    rw [map_mul, log_height_nat_cast_le_finrank_mul] at e
    have p1 : N * v.val l ≤ N * X := mul_le_mul_of_nonneg_left h_diff_62 (by positivity)
    have p2 : N * X ≤ N * X ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have projection_eq_of_bracket_eq_zero : 8 * N * X ^ 2 = c * m ^ 2 := by rw [h_mem_1673, hc]; ring
    show v.val _ ≤ _
    nlinarith
  have hG := residue_matrix_condition_6.G.modular_matrix_family_theorem F (Fin 1) y l 2 4 (2 * valuation_pow_degree_le_of_total_degree_le l C) c (by omega) hc1 hfin hinf
  have h1 : logHeight₁ (recursive_weight_bound l C) ≤ logHeight (residue_matrix_condition_6.G.extend_coordinates_1 y) := by
    rw [logHeight₁_eq_logHeight]
    have : ![recursive_weight_bound l C, 1] = residue_matrix_condition_6.G.extend_coordinates_1 y ∘ (![some 0, none] : Fin 2 → Option (Fin 1)) := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hbg := residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height F (recursive_weight_bound l C)
  have hbl := residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have has_matrix_derivative_at_ratio : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log c ≤ 16 * Real.log (2 * (valuation_pow_degree_le_of_total_degree_le l C : ℝ)) := by
    rw [hc]
    exact log_mul_pow_le_1 (valuation_pow_degree_le_of_total_degree_le l C) hn _ (by norm_num) (by norm_num) 5 (by norm_num)
  have hcast : (((2 * valuation_pow_degree_le_of_total_degree_le l C : ℕ) : ℝ)) = 2 * (valuation_pow_degree_le_of_total_degree_le l C : ℝ) := by push_cast; ring
  rw [hcast, hbl] at hG
  rw [hbg] at h1
  push_cast at hG
  have hm := mul_le_mul_of_nonneg_left hL has_matrix_derivative_at_ratio.le
  apply le_of_mul_le_mul_left _ has_matrix_derivative_at_ratio
  nlinarith [h1, hG, hm]

end h_arg_10024

end

end residue_matrix_condition_6.V.WeierstrassModel
