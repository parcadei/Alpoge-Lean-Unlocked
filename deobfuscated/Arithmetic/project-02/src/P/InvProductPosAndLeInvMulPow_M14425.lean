import P.ExistsChartForParameterFiber_M53953
import P.LogProductFormulaFiniteSupport_M36917
import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

namespace w_arith.ExtensionMatrices

open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1
open Fintype (card)

namespace ExplicitBounds_1

variable {F : Type} [Field F] [NumberField F]

def exists_independent_subfamily_span_eq (w : AbsoluteValue F ℝ) (a : F) : Fin 2 := if w a ≤ w (1 - a) then 0 else 1

open Classical in
def inv_product_pos_and_le_inv_mul_pow (a : F) (w : FinitePlace F) : ℝ := if w a ≠ 1 ∨ w (1 - a) ≠ 1 then AffineRatioCover.log_residue_norm w else 0

lemma log_abs_ratio_of_opposite (w : AbsoluteValue F ℝ) {a : F} (z : Fin 2 → F) (ha : a ≠ 0) (harnack_imaginary_part : a ≠ 1) (ht : z 0 ≠ 0)
    (hz : z 1 = -z 0) :
    Real.log (w (z (exists_independent_subfamily_span_eq w a) / (![a, 1 - a] : Fin 2 → F) (exists_independent_subfamily_span_eq w a))) =
      Real.log (w (z 0)) - Real.log (w a) - Real.log (w (1 - a)) + Real.log (max (w a) (w (1 - a))) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm harnack_imaginary_part)
  have pa := w.pos ha
  have p1 := w.pos h1
  have pt := w.pos ht
  unfold exists_independent_subfamily_span_eq
  split_ifs with h
  · simp only [Matrix.cons_val_zero, map_div₀]
    rw [Real.log_div pt.ne' pa.ne', max_eq_right h]
    ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, hz, map_div₀, w.map_neg]
    rw [Real.log_div pt.ne' p1.ne', max_eq_left (not_le.1 h).le]
    ring

lemma log_max_add_le (w : AbsoluteValue F ℝ) {a : F} {κ : ℝ} (h_loc_8506 : 0 < κ) (h_le_1469 : κ ≤ 1)
    (h : κ ≤ max (w a) (w (1 - a))) :
    Real.log (max (w a) 1) + Real.log κ ≤ Real.log (max (w a) (w (1 - a))) := by
  rw [← Real.log_mul (lt_max_of_lt_right one_pos).ne' h_loc_8506.ne']
  apply Real.log_le_log (mul_pos (lt_max_of_lt_right one_pos) h_loc_8506)
  rcases le_total 1 (w a) with h1 | h1
  · rw [max_eq_left h1]
    exact (mul_le_of_le_one_right (w.nonneg a) h_le_1469).trans (le_max_left _ _)
  · rw [max_eq_right h1, one_mul]
    exact h

lemma half_le_max_abs_one_sub (w : AbsoluteValue F ℝ) (a : F) : 2⁻¹ ≤ max (w a) (w (1 - a)) := by
  have h := w.add_le a (1 - a)
  rw [add_sub_cancel, w.map_one] at h
  have := le_max_left (w a) (w (1 - a))
  have := le_max_right (w a) (w (1 - a))
  linarith

lemma one_le_valuation_max_coordinate (w : FinitePlace F) (a : F) : 1 ≤ max (w a) (w (1 - a)) := by
  have h := w.add_le a (1 - a)
  rwa [add_sub_cancel, map_one] at h

lemma sum_log_residue_norm_le_height (a : F) (ha : a ≠ 0) (harnack_imaginary_part : a ≠ 1) (z : Fin 2 → F) (ht : z 0 ≠ 0) (hz : z 1 = -z 0) :
    logHeight₁ a - finrank ℚ F * Real.log 2 -
        (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), AffineRatioCover.log_residue_norm w) ≤
      adelic_height (fun l => z l / (![a, 1 - a] : Fin 2 → F) l) (fun l (_ : Unit) => (![a, 1 - a] : Fin 2 → F) l)
        (fun v => exists_independent_subfamily_span_eq v.1 a) (fun w => exists_independent_subfamily_span_eq w.1 a) := by
  classical
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm harnack_imaginary_part)
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w ∉ S, w (z 0) = 1 ∧ w a = 1 ∧ w (1 - a) = 1 := by
    have h₁ : (Function.mulSupport fun w : FinitePlace F => w (z 0)).Finite := FinitePlace.hasFiniteMulSupport ht
    have h₂ : (Function.mulSupport fun w : FinitePlace F => w a).Finite := FinitePlace.hasFiniteMulSupport ha
    have h₃ : (Function.mulSupport fun w : FinitePlace F => w (1 - a)).Finite := FinitePlace.hasFiniteMulSupport h1
    refine ⟨(h₁.union (h₂.union h₃)).toFinset, fun w hw => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hw
    exact hw
  have hunit : ∀ w ∉ S, ∀ l, w ((![a, 1 - a] : Fin 2 → F) l) = 1 := fun w hw l => by
    fin_cases l
    · simpa using (hS w hw).2.1
    · simpa using (hS w hw).2.2
  have h_loc_1568 : (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), AffineRatioCover.log_residue_norm w) = ∑ w ∈ S, inv_product_pos_and_le_inv_mul_pow a w := by
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · exact Finset.sum_congr rfl fun w _ => by rw [finsum_eq_if]; rfl
    · intro w hw
      by_contra h_loc_23872
      apply hw
      have := hS w h_loc_23872
      simp [this.2.1, this.2.2]
  simp only [adelic_height]
  rw [h_loc_1568, finsum_eq_sum_of_support_subset (s := S)]
  swap
  · intro w hw
    by_contra h_loc_23872
    apply hw
    beta_reduce
    have e := log_abs_ratio_of_opposite w.1 z ha harnack_imaginary_part ht hz
    simp only [← FinitePlace.coe_apply] at e
    rw [e, (hS w h_loc_23872).1, (hS w h_loc_23872).2.1, (hS w h_loc_23872).2.2]
    simp [hunit w h_loc_23872]
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v (z 0)) - Real.log (v a) - Real.log (v (1 - a)) +
      Real.log (max (v a) 1) - Real.log 2) ≤
        (v.mult : ℝ) * Real.log (v (z (exists_independent_subfamily_span_eq v.1 a) / (![a, 1 - a] : Fin 2 → F) (exists_independent_subfamily_span_eq v.1 a))) := fun v => by
    have e := log_abs_ratio_of_opposite v.1 z ha harnack_imaginary_part ht hz
    have k := log_max_add_le v.1 (a := a) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) (half_le_max_abs_one_sub v.1 a)
    simp only [← InfinitePlace.coe_apply] at e k
    rw [Real.log_inv] at k
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have P0 := has_negligible_height.log_product_formula_finite_support (z 0) ht S fun w hw => (hS w hw).1
  have has_bounded_polynomial_representation := has_negligible_height.log_product_formula_finite_support a ha S fun w hw => (hS w hw).2.1
  have scaled_corrections_mem_valuation_subring := has_negligible_height.log_product_formula_finite_support (1 - a) h1 S fun w hw => (hS w hw).2.2
  have H := has_negligible_height.log_height_finite_place_formula a S fun w hw => by rw [(hS w hw).2.1, max_self]
  have D : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log 2 = finrank ℚ F * Real.log 2 := by
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast InfinitePlace.sum_mult_eq
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v)
    (Finset.sum_le_sum (f := fun w => Real.log (w (z 0)) - Real.log (w a) - Real.log (w (1 - a)) +
      Real.log (max (w a) 1) - inv_product_pos_and_le_inv_mul_pow a w) fun w _ => ?_))
  · simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  · have e := log_abs_ratio_of_opposite w.1 z ha harnack_imaginary_part ht hz
    have k := log_max_add_le w.1 (a := a) one_pos le_rfl (one_le_valuation_max_coordinate w a)
    simp only [← FinitePlace.coe_apply] at e k
    rw [Real.log_one, add_zero] at k
    have hr0 : 0 ≤ inv_product_pos_and_le_inv_mul_pow a w := by
      unfold inv_product_pos_and_le_inv_mul_pow AffineRatioCover.log_residue_norm
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    try dsimp only
    rw [e]
    split_ifs with hc
    · have hr : inv_product_pos_and_le_inv_mul_pow a w = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        unfold inv_product_pos_and_le_inv_mul_pow AffineRatioCover.log_residue_norm
        rw [if_pos]
        by_contra hr
        push_neg at hr
        obtain ⟨_, hc⟩ := hc
        apply hc
        generalize exists_independent_subfamily_span_eq w.1 a = l
        fin_cases l
        · simpa using hr.1
        · simpa using hr.2
      linarith
    · linarith

end ExplicitBounds_1

open ExplicitBounds_1 in
theorem explicit_bounds : arithmetic_extension_condition_5 := by
  intro G G' hGG' hT g F _ _ a hg ha harnack_imaginary_part
  have hG := hGG'.1
  have has_matrix_derivative_at_ratio : 0 < finrank ℚ F := Module.finrank_pos
  have hx : ∀ l, (![a, 1 - a] : Fin 2 → F) l ≠ 0 := by
    intro l
    fin_cases l
    · simpa using ha
    · simpa [sub_eq_zero] using Ne.symm harnack_imaginary_part
  obtain ⟨u, h_loc_17048, height_cons_one_le_sum, h_loc_12629⟩ :=
    hT (2 * g + 2) (Fin 2) F ![a, 1 - a] (by simp only [Fintype.card_fin]; omega) (by omega) hx
  have hB1 : 2 * g + 2 ≤ G^[1 + 1] g := by
    have h1 : g + 1 ≤ G^[1] g := hG.add_le_iterate_succ_of_le_iterate_2 1 g
    have := hG.lev_100 h1 h1
    omega
  have h_le_422 : G (2 * g + 2) ≤ G^[1 + 1 + 1] g := hG.apply_le_iterate_succ hB1
  have h2g : 2 * g ≤ G^[1 + 1 + 1] g := hG.up (by omega : 2 * g ≤ G^[1 + 1] g) (by norm_num)
  have hg3 : g ≤ G^[1 + 1 + 1] g := hG.le_iterate_of_growth _ g
  have hB : 2 * g + G (2 * g + 2) ≤ G' g := Lift.le hGG' (hG.lev_100 h2g h_le_422) (by norm_num)
  have weight_le : g * G (2 * g + 2) ≤ G' g := Lift.le hGG' (hG.mat_101 hg3 h_le_422) (by norm_num)
  have h_le_4350 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), AffineRatioCover.log_residue_norm w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have log_height_linear_family : 0 ≤ logHeight₁ a := zero_le_logHeight₁ a
  have con_105 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hg
  have tan_101 : 0 ≤ logHeight₁ a / ((g : ℝ) + 1) := by positivity
  by_cases hu : u 0 = 0
  · have h_loc_19600 : ht a ≤ G (2 * g + 2) := by simpa using (height_cons_one_le_sum 0).resolve_left (not_not.2 hu)
    have eva_108 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
    have e : logHeight₁ a = finrank ℚ F * ht   a := by unfold ht; field_simp
    have h_le_6442 : 0 ≤ ht a := by unfold ht; positivity
    have : logHeight₁ a ≤ G' g := by
      rw [e]
      calc (finrank ℚ F : ℝ) * ht a ≤ g * G    (2 * g + 2) := mul_le_mul con_105 h_loc_19600 h_le_6442 (Nat.cast_nonneg _)
        _ ≤ G' g := by exact_mod_cast weight_le
    linarith
  · have hp : Bounded_1 (2 * g + 2) (X 0 + X 1 + C (-1) : MvPolynomial (Fin 2) ℤ) := by
      have hL := bombieri_lang_height_conjecture_holds_1 (Fin 2) (Fin 2)
      have hX : ∀ i, Bounded_1 1 (X i : MvPolynomial (Fin 2) ℤ) := (hL 0 0 0 0).2.2.1
      have h2 : Bounded_1 (1 + 1) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) := (hL 1 0 (X 0) (X 1)).2.2.2.2.2.1 (hX 0) (hX 1)
      have hc : Bounded_1 (1 + 1) (C (-1) : MvPolynomial (Fin 2) ℤ) := (hL (1 + 1) 0 0 0).2.2.2.1 (-1) (by norm_num)
      have h3 := (hL (1 + 1) 0 (X 0 + X 1) (C (-1))).2.2.2.2.2.1 h2 hc
      exact (hL (1 + 1 + 1) (2 * g + 2) _ 0).1 (by omega) h3
    have hd := h_loc_17048 _ hp (by simp)
    simp [differentiable_on_fderiv_apply, Fin.sum_univ_two, pderiv_X, Pi.single_apply] at hd
    have hz : u 1 = -u 0 := by linear_combination hd
    have hei_109 := sum_log_residue_norm_le_height a ha harnack_imaginary_part u hu hz
    have height_linear_forms_le := h_loc_12629 (fun v => exists_independent_subfamily_span_eq v.1 a) (fun w => exists_independent_subfamily_span_eq w.1 a)
    have hsum : ∑ l, logHeight₁ ((![a, 1 - a] : Fin 2 → F) l) = logHeight₁ a + logHeight₁ (1 - a) := by
      simp [Fin.sum_univ_two]
    rw [hsum] at height_linear_forms_le
    have h_le_8729 : logHeight₁ (1 - a) ≤ finrank ℚ F * Real.log 2 + logHeight₁ a := by
      have := logHeight₁_sub_le (1 : F) a
      rw [logHeight₁_one, totalWeight_eq_finrank] at this
      linarith
    have h_loc_5194 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hle_124 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have h_lt_325 : 0 ≤ (finrank ℚ F : ℝ) * Real.log 2 := by positivity
    have hL2 : (finrank ℚ F : ℝ) * Real.log 2 ≤ g := by nlinarith
    have hc : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    have hcast : (((2 * g + 2 : ℕ) : ℝ) + 1) = 2 * ((g : ℝ) + 1) + 1 := by push_cast; ring
    have hlo_102 : (logHeight₁ a + logHeight₁ (1 - a)) / (((2 * g + 2 : ℕ) : ℝ) + 1) ≤
        logHeight₁ a / ((g : ℝ) + 1) + finrank ℚ F * Real.log 2 := by
      rw [hcast, div_le_iff₀ (by positivity), add_mul]
      have e : logHeight₁ a / ((g : ℝ) + 1) * (2 * ((g : ℝ) + 1) + 1) =
          2 * logHeight₁ a + logHeight₁ a / ((g : ℝ) + 1) := by
        field_simp
      rw [e]
      nlinarith [mul_nonneg h_lt_325 hc.le]
    have h_subset_119 : (2 * (g : ℝ) + G (2 * g + 2)) ≤ G' g := by exact_mod_cast hB
    linarith

end w_arith.ExtensionMatrices
