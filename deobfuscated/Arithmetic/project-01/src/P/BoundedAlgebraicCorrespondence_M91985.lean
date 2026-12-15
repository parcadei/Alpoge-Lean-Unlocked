import Mathlib
import P.AffineHeightNonneg_M01719
import P.WeierstrassMapAdditive_M72305
import P.WeierstrassMarkedValueRelation_M70814
import P.EventuallySiegelFamilyEstimate_M70311
import P.ValuationNatEqPrimeZpow_M92771
import P.WeierstrassGlobalBoundHolds_M65659
import P.IntegralMulShiftBound_M05344
import P.ExistsQuarticDuplicationMatrix_M72940

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassArithmetic

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma lattice_le_of_weierstrass_relation {l : ℂ} (Λ : PeriodPairCorrespondence l) : Λ.L1.lattice ≤ Λ.L2.lattice := by
  unfold PeriodPair.lattice
  rw [Submodule.span_le]
  intro z hz
  rcases hz with rfl | hz
  · rw [Λ.first_period_eq]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))
  · rw [Set.mem_singleton_iff.mp hz, Λ.hM1]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))

lemma period_pair_kernel_criterion {l : ℂ} (Λ : PeriodPairCorrespondence l) : l ≠ 0 ∧ l ≠ 1 := by
  have key : ¬ (l = 0 ∨ l = 1) := by
    intro hl
    obtain ⟨z, hz, hwp⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.zeta_weierstrass_identity Λ.L1 (l + exists_adjoin_generator_smul_sq l / 3)
    have hns := residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.weierstrass_period_relation Λ.L1 (exists_adjoin_generator_smul_sq l) hz
    rw [residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_curve_eq_marked_curve Λ.L1 l Λ.weighted_density] at hns
    have hx : residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value Λ.L1 (exists_adjoin_generator_smul_sq l) z = l := by
      simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value, hwp]; ring
    rw [hx] at hns
    rw [nonsingular_iff', equation_iff'] at hns
    obtain ⟨he, hd⟩ := hns
    simp only [MarkedLabel, exists_adjoin_generator_smul_sq] at he hd
    have hy : residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function Λ.L1 z = 0 := by
      rcases hl with rfl | rfl
      · have : residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
      · have : residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
    rw [hy] at hd
    rcases hl with rfl | rfl <;> norm_num at hd
  exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassArithmetic

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassArithmetic

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma torsion_of_same_coordinates (W₁ W₂ : WeierstrassCurve ℂ) (hW : W₁ = W₂) (x y : ℂ)
    (h1 : W₁.toAffine.Nonsingular x y) (h2 : W₂.toAffine.Nonsingular x y) (n : ℕ)
    (hn : n • (Point.some x y h2 : W₂.toAffine.Point) = 0) :
    n • (Point.some x y h1 : W₁.toAffine.Point) = 0 := by
  subst hW
  exact hn

lemma marked_label_algebra_map (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l) :
    (MarkedLabel lF).map (algebraMap F ℂ) = MarkedLabel l := by
  simp only [WeierstrassCurve.map, MarkedLabel, exists_adjoin_generator_smul_sq, map_zero, map_neg, map_add, map_one,
    IntermediateField.algebraMap_apply, hl]

lemma exists_torsion_descent (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l)
    (T : (MarkedLabel l).toAffine.Point) (hT : T ≠ 0) (hx : definable_exists_of_reindexing T ∈ F) (hy : residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder T ∈ F) (n : ℕ)
    (hn : n • T = 0) :
    ∃ rational_trace : (MarkedLabel lF).toAffine.Point, ((definable_exists_of_reindexing rational_trace : F) : ℂ) = definable_exists_of_reindexing T ∧ n • rational_trace = 0 ∧ rational_trace ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have hx' : x ∈ F := hx
    have hy' : y ∈ F := hy
    have hW := marked_label_algebra_map F lF hl
    have hF : (MarkedLabel lF).toAffine.Nonsingular (⟨x, hx'⟩ : F) ⟨y, hy'⟩ := by
      rw [← WeierstrassCurve.Affine.map_nonsingular (W := (MarkedLabel lF).toAffine)
        (f := algebraMap F ℂ) (algebraMap F ℂ).injective]
      show ((MarkedLabel lF).map (algebraMap F ℂ)).toAffine.Nonsingular x y
      rw [hW]
      exact h
    refine ⟨.some _ _ hF, rfl, ?_, Point.some_ne_zero _⟩
    have hinj : Function.Injective (residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep lF ℂ) := Point.map_injective _
    apply hinj
    rw [map_nsmul, map_zero]
    exact torsion_of_same_coordinates ((MarkedLabel lF).baseChange ℂ) (MarkedLabel l) hW x y _ h n hn

lemma exists_finite_extension_containing (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (S : Set ℂ)
    (hS : S.Finite) (h_le_6181 : ∀ x ∈ S, IsIntegral ℚ x) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ (∀ a, ι a ∈ F) ∧ S ⊆ F := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin h_le_6181
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv.finiteDimensional
  refine ⟨ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S, inferInstance, ?_, ?_⟩
  · intro a
    exact (le_sup_left : ι.toRatAlgHom.fieldRange ≤ _) ⟨a, rfl⟩
  · intro x hx
    exact (le_sup_right : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin ℚ S hx)

section Bounds

variable {F : Type} [Field F]

lemma nonarchimedean_cubic_root_bound (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {r a b c : F}
    {B : ℝ} (hB : 1 ≤ B) (ha : w a ≤ B) (hb : w b ≤ B) (hc : w c ≤ B)
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ B := by
  by_contra hr
  rw [not_le] at hr
  have h1 : 1 < w r := lt_of_le_of_lt hB hr
  have hlo_128 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ B * w r ^ 2 := by
    rw [hlo_128, AbsoluteValue.map_neg]
    have p1 : w (a * r ^ 2) ≤ B * w r ^ 2 := by
      rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_right ha (by positivity)
    have p2 : w (b * r) ≤ B * w r ^ 2 := by
      rw [map_mul]
      have : w r ≤ w r ^ 2 := by nlinarith
      calc w b * w r ≤ B * w r := mul_le_mul_of_nonneg_right hb (w.nonneg _)
        _ ≤ B * w r ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
    have projection_eq_of_bracket_eq_zero : w c ≤ B * w r ^ 2 := by
      have : 1 ≤ w r ^ 2 := by nlinarith
      nlinarith
    exact (hna _ _).trans (max_le ((hna _ _).trans (max_le p1 p2)) projection_eq_of_bracket_eq_zero)
  rw [map_pow] at e
  have hpos : 0 < w r ^ 2 := by positivity
  have : w r * w r ^ 2 ≤ B * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right this hpos
  linarith

lemma cubic_root_bound (w : AbsoluteValue F ℝ) {r a b c : F}
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ 1 + w a + w b + w c := by
  by_cases hr : w r ≤ 1
  · have := w.nonneg a; have := w.nonneg b; have := w.nonneg c; linarith
  rw [not_le] at hr
  have hlo_128 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ w a * w r ^ 2 + w b * w r + w c := by
    rw [hlo_128, AbsoluteValue.map_neg]
    calc w (a * r ^ 2 + b * r + c) ≤ w (a * r ^ 2 + b * r) + w c := w.add_le _ _
      _ ≤ w (a * r ^ 2) + w (b * r) + w c := by linarith [w.add_le (a * r ^ 2) (b * r)]
      _ = _ := by rw [map_mul, map_mul, map_pow]
  rw [map_pow] at e
  have ha := w.nonneg a; have hb := w.nonneg b; have hc := w.nonneg c
  have h2 : w r ≤ w r ^ 2 := by nlinarith
  have h3 : 1 ≤ w r ^ 2 := by nlinarith
  have e2 : w r * w r ^ 2 ≤ (w a + w b + w c) * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right e2 (by positivity)
  linarith

end Bounds

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassArithmetic

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassArithmetic

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.V.WeierstrassModel

noncomputable section

section Entries

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

def coordinate_degree_condition {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (3 * x i ^ 2 + 2 * exists_adjoin_generator_smul_sq l * x i + l)

def paired_coordinate_locus_1 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (2 * (x i * (x i - 1) * (x i - l)) + x i * (3 * x i ^ 2 + 2 * exists_adjoin_generator_smul_sq l * x i + l))

lemma finite_sum_coordinate_bound (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {α : Type*} (s : Set α) (hs : s.Finite) (x : α → F) (l : F)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (coordinate_degree_condition s x l) ≤ X ^ 2 ∧ w (paired_coordinate_locus_1 s x l) ≤ X ^ 3 := by
  have h_loc_24386 : 0 ≤ X := by linarith
  have tez_100 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have polynomial_differentiation : w (exists_adjoin_generator_smul_sq l) ≤ X := by
    unfold exists_adjoin_generator_smul_sq
    rw [AbsoluteValue.map_neg]
    exact ultrametric_add_le_1 w hna tez_100 hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * exists_adjoin_generator_smul_sq l * x i + l) ≤ X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    refine ultrametric_add_le_1 w hna (ultrametric_add_le_1 w hna ?_ ?_) (hl.trans hX2)
    · exact absolute_value_nat_mul_le w hint 3 (abs_pow_le_max_pow_one w hxi 2)
    · exact (absolute_value_mul_le w (absolute_value_nat_mul_le w hint 2 polynomial_differentiation) hxi h_loc_24386).trans_eq (by ring)
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    exact (absolute_value_mul_le w (absolute_value_mul_le w hxi (sub_le_of_nonarchimedean_of_le w hna hxi tez_100) h_loc_24386) (sub_le_of_nonarchimedean_of_le w hna hxi hl)
      (by positivity)).trans_eq (by ring)
  refine ⟨valuation_finsum_le w hna hs _ _ (by positivity) hf', ?_⟩
  refine valuation_finsum_le w hna hs _ _ (by positivity) fun i hi => ?_
  refine ultrametric_add_le_1 w hna (absolute_value_nat_mul_le w hint 2 (hf i hi)) ?_
  exact (absolute_value_mul_le w (hx i hi) (hf' i hi) h_loc_24386).trans_eq (by ring)

lemma finite_set_coordinate_bound (w : AbsoluteValue F ℝ) (log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, w (k : F) = k) {α : Type*} (s : Set α)
    (hs : s.Finite) (x : α → F) (l : F) (N X : ℝ) (hN : (s.ncard : ℝ) ≤ N) (hX : 1 ≤ X)
    (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (coordinate_degree_condition s x l) ≤ N * (8 * X ^ 2) ∧ w (paired_coordinate_locus_1 s x l) ≤ N * (16 * X ^ 3) := by
  have h_loc_24386 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hsum : ∀ (g : α → F) (B : ℝ), 0 ≤ B → (∀ i ∈ s, w (g i) ≤ B) →
      w (∑ᶠ i ∈ s, g i) ≤ N * B := fun g B hB h =>
    (absolute_value_finsum_le w hs g B h).trans (mul_le_mul_of_nonneg_right hN hB)
  have polynomial_differentiation : w (exists_adjoin_generator_smul_sq l) ≤ 2 * X := by
    unfold exists_adjoin_generator_smul_sq
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * exists_adjoin_generator_smul_sq l * x i + l) ≤ 8 * X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    have e1 := w.add_le (3 * x i ^ 2 + 2 * exists_adjoin_generator_smul_sq l * x i) l
    have e2 := w.add_le (3 * x i ^ 2) (2 * exists_adjoin_generator_smul_sq l * x i)
    rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 3, map_mul, weight_numeral_mul w log_height_nat_cast_le_finrank_mul 2, map_pow] at e2
    have p1 : w (x i) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) hxi 2
    have p2 : w (exists_adjoin_generator_smul_sq l) * w (x i) ≤ (2 * X) * X := mul_le_mul polynomial_differentiation hxi (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ 4 * X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    have bracket_quadratic_form_le : w (x i - 1) ≤ 2 * X := by
      have := abs_sub_le_add_1 w (x i) 1
      rw [map_one] at this
      linarith
    have definable_formula_exists_arrays : w (x i - l) ≤ 2 * X := by
      have := abs_sub_le_add_1 w (x i) l
      linarith
    exact (absolute_value_mul_le w (absolute_value_mul_le w hxi bracket_quadratic_form_le h_loc_24386) definable_formula_exists_arrays (by positivity)).trans_eq (by ring)
  refine ⟨hsum _ _ (by positivity) hf', hsum _ _ (by positivity) fun i hi => ?_⟩
  have e := w.add_le (2 * (x i * (x i - 1) * (x i - l))) (x i * (3 * x i ^ 2 + 2 * exists_adjoin_generator_smul_sq l * x i + l))
  rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 2] at e
  have em := map_mul w (x i) (3 * x i ^ 2 + 2 * exists_adjoin_generator_smul_sq l * x i + l)
  have p := mul_le_mul (hx i hi) (hf' i hi) (w.nonneg _) h_loc_24386
  have := hf i hi
  have e2 : (OfNat.ofNat 2 : ℝ) = 2 := rfl
  nlinarith

structure Bou_100 (l t1 t2 : F) (r : Fin 3 → F) : Prop where
  c2 : -(r 0 + r 1 + r 2) = -(1 + l)
  c1 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = l - 5 * t1
  c0 : -(r 0 * r 1 * r 2) = -4 * exists_adjoin_generator_smul_sq l * t1 - 7 * t2

lemma leading_term_eq_neg_sum_of_root_1 (r : Fin 3 → F) (i : Fin 3) :
    r i ^ 3 + (-(r 0 + r 1 + r 2)) * r i ^ 2 + (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) * r i +
      (-(r 0 * r 1 * r 2)) = 0 := by
  fin_cases i <;> simp <;> ring

lemma cubic_correspondence_bound (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {l t1 t2 : F} {r : Fin 3 → F} (hR : Bou_100 l t1 t2 r)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (h1 : w t1 ≤ X ^ 2) (h2 : w t2 ≤ X ^ 3) :
    ∀ i : Fin 8, w (weierstrass_root_parameters l r i.succ) ≤ X ^ 3 := by
  have h_loc_24386 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_le_4943 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have tez_100 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have polynomial_differentiation : w (exists_adjoin_generator_smul_sq l) ≤ X := by
    unfold exists_adjoin_generator_smul_sq
    rw [AbsoluteValue.map_neg]
    exact ultrametric_add_le_1 w hna tez_100 hl
  have spe_100 : w (-(r 0 + r 1 + r 2)) ≤ X ^ 3 := by
    rw [hR.c2]; exact polynomial_differentiation.trans (hX2.trans h_le_4943)
  have finite_prime_condition_of_max_valuation_diff : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X ^ 3 := by
    rw [hR.c1]; exact (sub_le_of_nonarchimedean_of_le w hna (hl.trans hX2) (absolute_value_nat_mul_le w hint 5 h1)).trans h_le_4943
  have integral_polynomial_hypothesis_of_aux_conditions : w (-(r 0 * r 1 * r 2)) ≤ X ^ 3 := by
    rw [hR.c0]
    refine sub_le_of_nonarchimedean_of_le w hna ?_ (absolute_value_nat_mul_le w hint 7 h2)
    have : w (-4 * exists_adjoin_generator_smul_sq l * t1) = w (4 * (exists_adjoin_generator_smul_sq l * t1)) := by
      rw [show (-4 : F) * exists_adjoin_generator_smul_sq l * t1 = -(4 * (exists_adjoin_generator_smul_sq l * t1)) by ring, AbsoluteValue.map_neg]
    rw [this]
    exact absolute_value_nat_mul_le w hint 4 ((absolute_value_mul_le w polynomial_differentiation h1 h_loc_24386).trans_eq (by ring))
  have hr : ∀ j : Fin 3, w (r j) ≤ X ^ 3 := fun j =>
    nonarchimedean_cubic_root_bound w hna (one_le_pow₀ hX) spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions (leading_term_eq_neg_sum_of_root_1 r j)
  intro i
  fin_cases i
  · exact hl.trans (hX2.trans h_le_4943)
  · show w (-(1 + l)) ≤ _
    exact (show w (exists_adjoin_generator_smul_sq l) ≤ X by exact polynomial_differentiation).trans (hX2.trans h_le_4943)
  · exact spe_100
  · exact finite_prime_condition_of_max_valuation_diff
  · exact integral_polynomial_hypothesis_of_aux_conditions
  · exact hr 0
  · exact hr 1
  · exact hr 2

lemma scaled_cubic_correspondence_bound (w : AbsoluteValue F ℝ) (log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, w (k : F) = k) {l t1 t2 : F}
    {r : Fin 3 → F} (hR : Bou_100 l t1 t2 r) (N X : ℝ) (hN : 1 ≤ N) (hX : 1 ≤ X) (hl : w l ≤ X)
    (h1 : w t1 ≤ N * (8 * X ^ 2)) (h2 : w t2 ≤ N * (16 * X ^ 3)) :
    ∀ i : Fin 8, w (weierstrass_root_parameters l r i.succ) ≤ 220 * N * X ^ 3 := by
  have h_loc_24386 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_le_4943 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hNX : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN
  have polynomial_differentiation : w (exists_adjoin_generator_smul_sq l) ≤ 2 * X := by
    unfold exists_adjoin_generator_smul_sq
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have spe_100 : w (-(r 0 + r 1 + r 2)) ≤ 2 * X := by rw [hR.c2]; exact polynomial_differentiation
  have finite_prime_condition_of_max_valuation_diff : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X + 40 * N * X ^ 2 := by
    rw [hR.c1]
    have := abs_sub_le_add_1 w l (5 * t1)
    rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 5] at this
    linarith
  have integral_polynomial_hypothesis_of_aux_conditions : w (-(r 0 * r 1 * r 2)) ≤ 176 * N * X ^ 3 := by
    rw [hR.c0]
    have := abs_sub_le_add_1 w (-4 * exists_adjoin_generator_smul_sq l * t1) (7 * t2)
    rw [weight_numeral_mul w log_height_nat_cast_le_finrank_mul 7] at this
    have h4 : w (-4 * exists_adjoin_generator_smul_sq l * t1) = 4 * (w (exists_adjoin_generator_smul_sq l) * w t1) := by
      rw [show (-4 : F) * exists_adjoin_generator_smul_sq l * t1 = -(4 * (exists_adjoin_generator_smul_sq l * t1)) by ring, AbsoluteValue.map_neg,
        weight_numeral_mul w log_height_nat_cast_le_finrank_mul 4, map_mul]
    have p : w (exists_adjoin_generator_smul_sq l) * w t1 ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul polynomial_differentiation h1 (w.nonneg _) (by positivity)
    nlinarith
  have hr : ∀ j : Fin 3, w (r j) ≤ 220 * N * X ^ 3 := by
    intro j
    have := cubic_root_bound w (leading_term_eq_neg_sum_of_root_1 r j)
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  have h_loc_15676 : X ≤ N * X ^ 3 := hX2.trans (h_le_4943.trans hNX)
  intro i
  fin_cases i
  · show w l ≤ _; nlinarith
  · show w (-(1 + l)) ≤ _
    have : w (exists_adjoin_generator_smul_sq l) ≤ 2 * X := polynomial_differentiation
    unfold exists_adjoin_generator_smul_sq at this
    nlinarith
  · show w (-(r 0 + r 1 + r 2)) ≤ _; nlinarith
  · show w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ _
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  · show w (-(r 0 * r 1 * r 2)) ≤ _; nlinarith
  · exact hr 0
  · exact hr 1
  · exact hr 2

end Entries

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassArithmetic

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassArithmetic

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.V.WeierstrassModel NumberField

noncomputable section

lemma cubic_coefficients_injective {R : Type} [CommRing R] (a b c a' b' c' : R)
    (h : X ^ 3 + Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c =
      X ^ 3 + Polynomial.C a' * X ^ 2 + Polynomial.C b' * X + Polynomial.C c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h2 := congrArg (fun p => Polynomial.coeff p 2) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  simp [coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
  exact ⟨h2, h1, h0⟩

lemma cubic_eq_prod_roots {R : Type} [CommRing R] (ρ : Fin 3 → R) :
    ∏ i : Fin 3, (X - Polynomial.C (ρ i)) =
      X ^ 3 + Polynomial.C (-(ρ 0 + ρ 1 + ρ 2)) * X ^ 2 +
        Polynomial.C (ρ 0 * ρ 1 + ρ 0 * ρ 2 + ρ 1 * ρ 2) * X + Polynomial.C (-(ρ 0 * ρ 1 * ρ 2)) := by
  rw [Fin.prod_univ_three]
  simp only [map_neg, map_add, map_mul]
  ring

lemma log_million_le : Real.log ((10 : ℝ) ^ 6) ≤ 143 / 10 := by
  have h_le_3817 : (10 : ℝ) ^ 6 < Real.exp 14 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ^ 6 < 2.7182818283 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) h.le 14
  have := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h_le_3817
  exact le_of_lt (this.trans (by norm_num))

theorem weierstrass_polynomial_property_holds (h_arg_14673 : residue_matrix_condition_6.WeierstrassPolynomials_1.U.algebraic_coordinates_of_torsion_point) : residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassModel_3.weierstrass_arithmetic_condition := by
  intro l Λ K1 _ _ ι l1 r level_ne_one hg
  obtain ⟨hlo_200, h_arg_13971⟩ := period_pair_kernel_criterion Λ
  have h_le_2234 := lattice_le_of_weierstrass_relation Λ
  set ConjugatePeriodLattice := residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_kernel_subgroup Λ.L1 Λ.L2 (exists_adjoin_generator_smul_sq l) (MarkedLabel l) with h_loc_13171
  haveI : Finite ConjugatePeriodLattice := (residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_rational_condition l Λ.L1 Λ.L2 Λ.weighted_density h_le_2234).1
  have h_loc_11950 : valuation_pow_degree_le_of_total_degree_le l ConjugatePeriodLattice = Λ.N := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_matrix_condition l Λ.L1 Λ.L2 Λ.M Λ.weighted_density Λ.first_period_eq Λ.hM1
  have h_loc_20745 : Λ.trace_mul_nilpotent_eq_zero 2 = g l ConjugatePeriodLattice := by
    have hb : Λ.eval_sum_elim_eq_algebra_map_mul 2 = Λ.L2 := by simp [PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul]
    rw [PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, hb]
    exact residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_property_1 l Λ.L1 Λ.L2 Λ.weighted_density h_le_2234
  have hn : 0 < valuation_pow_degree_le_of_total_degree_le l ConjugatePeriodLattice := valuation_factor_pos_of_finite l ConjugatePeriodLattice
  rw [h_loc_20745, cubic_eq_prod_roots] at hg
  obtain ⟨nor_101, hc1, hc0⟩ := cubic_coefficients_injective _ _ _ _ _ _ hg
  have h_loc_17284 : IsAlgebraic ℚ l := by
    rw [← level_ne_one]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l1).algHom ι.toRatAlgHom
  have h_loc_18213 : ∀ T ∈ marked_points l ConjugatePeriodLattice, IsIntegral ℚ (definable_exists_of_reindexing T) ∧ IsIntegral ℚ (residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder T) := by
    intro T hT
    cases T with
    | zero => exact absurd rfl hT.2
    | some x y h =>
      have h_le_4595 := uniform_exponent_smul_eq_zero l ConjugatePeriodLattice hT.1
      have hfo : addOrderOf (Point.some x y h : (MarkedLabel l).toAffine.Point) ≠ 0 :=
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hn, h_le_4595⟩).addOrderOf_pos.ne'
      obtain ⟨ha, hb⟩ := h_arg_14673 l h_loc_17284 x y h hfo
      exact ⟨ha.isIntegral, hb.isIntegral⟩
  set S : Set ℂ := definable_exists_of_reindexing '' marked_points l ConjugatePeriodLattice ∪ residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder '' marked_points l ConjugatePeriodLattice with hS
  have h_finite_95 : S.Finite := ((finite_of_finite_affine_subgroup l ConjugatePeriodLattice).image _).union ((finite_of_finite_affine_subgroup l ConjugatePeriodLattice).image _)
  have h_le_73 : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact (h_loc_18213 T hT).1
    · exact (h_loc_18213 T hT).2
  obtain ⟨F, hfd, h_loc_15719, h_mem_130⟩ := exists_finite_extension_containing K1 ι S h_finite_95 h_le_73
  have : NumberField F := {}
  let φ : K1 →+* F := ι.codRestrict F h_loc_15719
  have hφ : ∀ a, ((φ a : F) : ℂ) = ι a := fun a => rfl
  set lF : F := φ l1 with h_arg_7475
  have h_loc_20849 : (lF : ℂ) = l := level_ne_one
  have h_ne_zero_897 : lF ≠ 0 := by
    intro h; apply hlo_200; rw [← h_loc_20849, h]; rfl
  have h_ne_2 : lF ≠ 1 := by
    intro h; apply h_arg_13971; rw [← h_loc_20849, h]; rfl
  let modular_invariant_identity : (MarkedLabel l).toAffine.Point → F := fun T =>
    @dite _ (definable_exists_of_reindexing T ∈ F) (Classical.propDecidable _) (fun h => ⟨definable_exists_of_reindexing T, h⟩) (fun _ => 0)
  have hxF : ∀ T ∈ marked_points l ConjugatePeriodLattice, ((modular_invariant_identity T : F) : ℂ) = definable_exists_of_reindexing T := by
    intro T hT
    simp only [modular_invariant_identity]
    split
    · rfl
    · next h => exact absurd (h_mem_130 (Or.inl ⟨T, hT, rfl⟩)) h
  have h_mem_1423 : ∀ T ∈ marked_points l ConjugatePeriodLattice, ∃ rational_trace : (MarkedLabel lF).toAffine.Point,
      definable_exists_of_reindexing rational_trace = modular_invariant_identity T ∧ valuation_pow_degree_le_of_total_degree_le l ConjugatePeriodLattice • rational_trace = 0 ∧ rational_trace ≠ 0 := by
    intro T hT
    obtain ⟨rational_trace, h1, h2, h3⟩ := exists_torsion_descent F lF h_loc_20849 T hT.2 (h_mem_130 (Or.inl ⟨T, hT, rfl⟩))
      (h_mem_130 (Or.inr ⟨T, hT, rfl⟩)) _ (uniform_exponent_smul_eq_zero l ConjugatePeriodLattice hT.1)
    exact ⟨rational_trace, Subtype.ext (h1.trans (hxF T hT).symm), h2, h3⟩
  set h_loc_1860 : F := coordinate_degree_condition (marked_points l ConjugatePeriodLattice) modular_invariant_identity lF with h_arg_9628
  set h_loc_23835 : F := paired_coordinate_locus_1 (marked_points l ConjugatePeriodLattice) modular_invariant_identity lF with h_arg_5586
  have h_finite_78 := finite_of_finite_affine_subgroup l ConjugatePeriodLattice
  have hA : ∀ z : F, algebraMap F ℂ z = (z : ℂ) := fun _ => rfl
  have h_loc_10966 : (h_loc_1860 : ℂ) = affine_height_le_of_pullback_vanishes l ConjugatePeriodLattice := by
    rw [h_arg_9628, coordinate_degree_condition, affine_height_le_of_pullback_vanishes, finsum_mem_eq_finite_toFinset_sum _ h_finite_78,
      finsum_mem_eq_finite_toFinset_sum _ h_finite_78, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [eval_derivative_cubic]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, exists_adjoin_generator_smul_sq]
    simp only [hA, hxF T hT, h_loc_20849]
  have h_loc_17658 : (h_loc_23835 : ℂ) = homogeneous_quotient_span_eq_iff l ConjugatePeriodLattice := by
    rw [h_arg_5586, paired_coordinate_locus_1, homogeneous_quotient_span_eq_iff, finsum_mem_eq_finite_toFinset_sum _ h_finite_78,
      finsum_mem_eq_finite_toFinset_sum _ h_finite_78, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [eval_derivative_cubic, eval_cubic_expanded]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, exists_adjoin_generator_smul_sq]
    simp only [hA, hxF T hT, h_loc_20849]
  set eval_extra_variable_mul : Fin 3 → F := fun i => φ (r i) with h_loc_11683
  have hR : Bou_100 lF h_loc_1860 h_loc_23835 eval_extra_variable_mul := by
    refine ⟨?_, ?_, ?_⟩
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, exists_adjoin_generator_smul_sq]
      simp only [hA, h_loc_11683, hφ, h_loc_20849]
      have h := nor_101
      simp only [exists_adjoin_generator_smul_sq] at h
      linear_combination -h
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, exists_adjoin_generator_smul_sq]
      simp only [hA, h_loc_11683, hφ, h_loc_20849, h_loc_10966]
      linear_combination -hc1
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, exists_adjoin_generator_smul_sq]
      simp only [hA, h_loc_11683, hφ, h_loc_20849, h_loc_10966, h_loc_17658]
      have h := hc0
      simp only [exists_adjoin_generator_smul_sq] at h
      linear_combination -h
  have eva_108 : weierstrass_root_parameters l1 r ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have finite_module_eq := residue_matrix_condition_6.G.normalized_log_height_map K1 F φ (Fin 9) (weierstrass_root_parameters l1 r) eva_108
  have is_unit_of_matrix_base_change : (fun i => φ (weierstrass_root_parameters l1 r i)) = weierstrass_root_parameters lF eval_extra_variable_mul := by
    funext i
    fin_cases i <;> simp [weierstrass_root_parameters, h_loc_11683, h_arg_7475]
  rw [is_unit_of_matrix_base_change] at finite_module_eq
  rw [← finite_module_eq, ← (residue_matrix_condition_6.G.affine_height_map K1 F φ l1), ← h_loc_11950]
  set N : ℕ := valuation_pow_degree_le_of_total_degree_le l ConjugatePeriodLattice with h_loc_22791
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 8 → F := fun i => weierstrass_root_parameters lF eval_extra_variable_mul i.succ with hy
  have he : weierstrass_root_parameters lF eval_extra_variable_mul = residue_matrix_condition_6.G.extend_coordinates_1 y ∘ finSuccEquiv 8 := by
    funext i
    cases i using Fin.cases with
    | zero => simp [residue_matrix_condition_6.G.extend_coordinates_1, weierstrass_root_parameters]
    | succ j => simp [residue_matrix_condition_6.G.extend_coordinates_1, hy]
  rw [he, Height.logHeight_comp_equiv]
  set c : ℝ := 10 ^ 6 * (N : ℝ) ^ 7 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have lie_103 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfin : ∀ (v : FinitePlace F) (i : Fin 8),
      v (y i) ≤ max 1 (v lF) ^ 3 * ((v (N : F))⁻¹) ^ 6 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    have hnpos : 0 < v (N : F) := FinitePlace.pos_iff.mpr lie_103
    set ι' := (v (N : F))⁻¹ with hι'
    have h_le_5710 : 1 ≤ ι' := (one_le_inv₀ hnpos).mpr (finite_place_nat_cast_le_one_6 v N)
    have hx : ∀ T ∈ marked_points l ConjugatePeriodLattice, v (modular_invariant_identity T) ≤ m * ι' ^ 2 := by
      intro T hT
      obtain ⟨rational_trace, h1, h2, h3⟩ := h_mem_1423 T hT
      have h := torsion_coordinate_local_bound residue_matrix_condition_6.C.valuation_group_criterion v h_ne_zero_897 h_ne_2 hn h2 h3
      rw [h1] at h
      rw [hι', inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hX : 1 ≤ m * ι' ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_le_5710)
    have h_diff_62 : v lF ≤ m * ι' ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_le_5710))
    obtain ⟨h1, h2⟩ := finite_sum_coordinate_bound v.val (fun x y => v.add_le x y) (finite_place_nat_cast_le_one_6 v) (marked_points l ConjugatePeriodLattice) h_finite_78 modular_invariant_identity lF
      (m * ι' ^ 2) hX h_diff_62 hx
    have := cubic_correspondence_bound v.val (fun x y => v.add_le x y) (finite_place_nat_cast_le_one_6 v) hR (m * ι' ^ 2) hX h_diff_62 h1 h2 i
    exact this.trans_eq (by ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 8), v (y i) ≤ c * max 1 (v lF) ^ 3 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    set X : ℝ := 15 * (N : ℝ) ^ 2 * m with h_mem_1673
    have hN2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_mem_1673]; nlinarith
    have h_diff_62 : v lF ≤ X := hlm.trans (by rw [h_mem_1673]; nlinarith)
    have hx : ∀ T ∈ marked_points l ConjugatePeriodLattice, v (modular_invariant_identity T) ≤ X := by
      intro T hT
      obtain ⟨rational_trace, h1, h2, h3⟩ := h_mem_1423 T hT
      have h := torsion_coordinate_quadratic_bound residue_matrix_condition_6.C.weierstrass_global_bound_holds v h_ne_zero_897 h_ne_2 hn h2 h3
      rw [h1] at h
      exact h
    have hcard : ((marked_points l ConjugatePeriodLattice).ncard : ℝ) ≤ (N : ℝ) := by exact_mod_cast marked_points_card_le l ConjugatePeriodLattice
    obtain ⟨h1, h2⟩ := finite_set_coordinate_bound v.val (fun k => InfinitePlace.map_natCast v k) (marked_points l ConjugatePeriodLattice) h_finite_78
      modular_invariant_identity lF N X hcard hX h_diff_62 hx
    have := scaled_cubic_correspondence_bound v.val (fun k => InfinitePlace.map_natCast v k) hR N X hN1 hX h_diff_62 h1 h2 i
    refine this.trans ?_
    rw [h_mem_1673, hc]
    have thr_100 : 0 ≤ m ^ 3 := by positivity
    have polynomial_data_11 : 0 ≤ (N : ℝ) ^ 7 := by positivity
    nlinarith
  have hG := residue_matrix_condition_6.G.modular_matrix_family_theorem F (Fin 8) y lF 3 6 N c hn hc1 hfin hinf
  have hb1 := residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height F lF
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have has_matrix_derivative_at_ratio : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have h_loc_21374 : Real.log c = Real.log ((10 : ℝ) ^ 6) + 7 * Real.log (N : ℝ) := by
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hL := log_million_le
  have h_le_5243 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [hb1] at hG
  push_cast at hG
  rw [div_le_iff₀ has_matrix_derivative_at_ratio]
  have hm : d * Real.log c ≤ d * (7 * Real.log (N : ℝ) + 143 / 10) :=
    mul_le_mul_of_nonneg_left (by rw [h_loc_21374]; linarith) has_matrix_derivative_at_ratio.le
  nlinarith [hG, hm]

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassArithmetic

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

theorem weierstrass_polynomial_property_holds (h_arg_14673 : residue_matrix_condition_6.WeierstrassPolynomials_1.U.algebraic_coordinates_of_torsion_point) : residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassModel_3.weierstrass_arithmetic_condition :=
  residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassArithmetic.weierstrass_polynomial_property_holds h_arg_14673

end residue_matrix_condition_6.WeierstrassPolynomials_1
