module
public import P.LevelLeOfParameterSubset_M89751
import P.ValuationBoundOfCurveExpansion_M24198
import P.PointComplexityBoundAntitone_M32862
import P.PlaceValZero_M44814

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.MonotoneChainCompleteness w_arith.polynomial_submodule_integrality_condition Real
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (alg_111 val_eq_hom_of_mem residue_congr_mul)

namespace integral_submodule_lift_1

variable {a : ℕ} {G : ℕ → ℕ}

theorem exists_valuation_over_unit_bound_place {s : ℕ} {N : ℕ+} {E : ℝ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {F : Type} [Field F]
    [NumberField F] {z : FieldValuedPoint P.K F} (hz : PointTransferHypotheses s N E P T z) (w : FinitePlace F)
    (hw : Place_1.bound (.inr w) N = 1) : ∃ O : ValuationSubring P.K, (∀ q : ℚ, (q : P.K) ∈ O) ∧
      ∀ x, Alg_102 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1) := by
  let A : Set P.K := {x | Alg_102 s (P.x ∘ T) x ∧ w (z.val x) ≤ 1}
  let B : Set P.K := {x | Alg_102 s (P.x ∘ T) x ∧ w (z.val x) < 1}
  have key : ¬ ∀ O : ValuationSubring P.K, rationals_and_tuple_mem_valuation_subring O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b := by
    intro h
    obtain ⟨b, hb, hb1⟩ := hz.transfer A B (fun x hx => hx.elim (fun h => h.1) (fun h => h.1)) h (.inr w)
      (fun x hx => hx.2)
    rw [hw, one_mul] at hb1
    exact absurd hb.2 (not_lt.mpr hb1)
  push_neg at key
  obtain ⟨O, h_diff_76, h_mem_1786⟩ := key
  exact ⟨O, h_diff_76.1, fun x hx => ⟨fun h => h_diff_76.2 ⟨x, hx, h⟩, fun h => h_mem_1786 x ⟨hx, h⟩⟩⟩

theorem finite_place_point_bound (hG : SublatticeShiftAndTailConditions a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : admissible_pair_indices a P T)
    {F : Type} [Field F] [NumberField F] {z : FieldValuedPoint P.K F} (hz : point_complexity_bound s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, Alg_102 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : Alg_102 h (P.x ∘ T) x) :
    (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) := by
  have h_le_6588 : h ≤ G h := by have := hG.lev_100 h; omega
  have hxs : Alg_102 s (P.x ∘ T) x := alg_111 (h_le_6588.trans hs) hx
  have hxi : Alg_102 s (P.x ∘ T) x⁻¹ :=
    alg_111 hs (hG.alg_size_arithmetic ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩ h x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x hxs
  have h_mem_452 : x⁻¹ ∈ z.A := hz _ hxi
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← residue_congr_mul z hxA h_mem_452, mul_inv_cancel₀ h0, normalized_valuation_condition_1.val_100]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have h_loc_3417 : w (z.val 0) = 0 := by rw [normalized_valuation_condition_1.place_val_zero, map_zero]
  refine ⟨⟨fun h_loc_13692 => ?_, (hO x hxs).1⟩, ⟨fun wed_100 => ?_, (hO x hxs).2⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_loc_3417] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact normalized_valuation_condition_1.not_valuation_inv_lt_one O h0 ((O.valuation_le_one_iff x).mpr h_loc_13692) ((hO _ hxi).2 hlt)
  · by_contra has_independent_restrictions
    push_neg at has_independent_restrictions
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_loc_3417] at has_independent_restrictions
      exact absurd has_independent_restrictions (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ has_independent_restrictions
    exact normalized_valuation_condition_1.not_valuation_inv_lt_one O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr ((hO _ hxi).1 hle))
      (by rwa [inv_inv])

theorem point_bound_at_valuation (hG : SublatticeShiftAndTailConditions a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : admissible_pair_indices a P T)
    {F : Type} [Field F] [NumberField F] {z : FieldValuedPoint P.K F} (hz : point_complexity_bound s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, Alg_102 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : Alg_102 h (P.x ∘ T) x) : O.valuation x = 1 ↔ w (z.val x) = 1 := by
  obtain ⟨hm, hl⟩ := finite_place_point_bound hG hT hz w hO hs hx
  constructor
  · intro h1
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  · intro h1
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)

theorem regularity_under_point_transfer (hG : SublatticeShiftAndTailConditions a G) (h_loc_10601 : number_field_valuation_hypothesis_4 a G) {s k : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : admissible_pair_indices a P T) {e r : ℕ} {t : Fin r → P.K} {b : P.K} (hreg : bounded_parameter_specialization k P T e t b)
    {F : Type} [Field F] [NumberField F] {z : FieldValuedPoint P.K F} (hz : point_complexity_bound s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K} (h_le_3431 : ∀ q : ℚ, (q : P.K) ∈ O)
    (hO : ∀ x, Alg_102 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G^[8] k ≤ s) (ht : ∀ j, w (z.val (t j)) ≤ 1) {v : Fin P.n → P.K} (wed_100 : IntegralDifferentialBasis k P T v)
    (hv1 : ∀ l, w (z.val (v l)) = 1) :
    1 ≤ w (z.val b) * w (z.val (P.der_117 v)) ^ e ∨ ∃ v', IntegralDifferentialBasis (G k) P T v' ∧
      (∀ l, w (z.val (v' l)) = 1) ∧
        exp (Place_1.log_residue_norm (.inr w)) * w (z.val (P.der_117 v)) ≤ w (z.val (P.der_117 v')) := by
  have height_linear_forms_le : ∀ i, i ≤ 8 → G^[i] k ≤ s := fun i hi => (hG.maj_100 hi le_rfl).trans hs
  have h_loc_20222 : ∀ i, i ≤ 7 → G (G^[i] k) ≤ s := fun i hi => by
    rw [← Function.iterate_succ_apply' G i k]
    exact height_linear_forms_le (i + 1) (by omega)
  have hA : ∀ i, i ≤ 8 → ∀ x, Alg_102 (G^[i] k) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (alg_111 (height_linear_forms_le i hi) hx)
  have hiff : ∀ i, i ≤ 7 → ∀ x, Alg_102 (G^[i] k) (P.x ∘ T) x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) :=
    fun i hi x hx => finite_place_point_bound hG hT hz w hO (h_loc_20222 i hi) hx
  have hunit : ∀ i, i ≤ 7 → ∀ x, Alg_102 (G^[i] k) (P.x ∘ T) x → (O.valuation x = 1 ↔ w (z.val x) = 1) :=
    fun i hi x hx => point_bound_at_valuation hG hT hz w hO (h_loc_20222 i hi) hx
  have hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T := hreg.2.1
  have hb : Alg_102 k (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have ht' : ∀ j, Alg_102 k (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have h_loc_20009 : rationals_and_tuple_mem_valuation_subring O t := ⟨h_le_3431, fun j => ((hiff 0 (by norm_num) _ (ht' j)).1).mpr (ht j)⟩
  have h_iff_47 : ∀ l, O.valuation (v l) = 1 := fun l => (hunit 0 (by norm_num) _ (wed_100.1 l)).mpr (hv1 l)
  have blo_104 : Alg_102 (G^[4] k) (P.x ∘ T) (P.der_117 v) := hG.derivation_basis_consequence hT hD wed_100.1
  rcases h_loc_10601 k P T e r t b O v hT hreg h_loc_20009 wed_100 h_iff_47 with h_loc_15676 | ⟨v', hv', h_arg_13070, hlt⟩
  · left
    have hc : Alg_102 (G^[5] k) (P.x ∘ T) (b * P.der_117 v ^ e) := by
      have hw' : ∀ l, Alg_102 (G^[4] k) (P.x ∘ T) (![b, P.der_117 v] l) := by
        intro l
        fin_cases l
        · exact alg_111 (hG.le_iterate_of_growth 4 k) hb
        · exact blo_104
      have h_monic_17 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
        rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
      have hq : aeval ![b, P.der_117 v] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.der_117 v ^ e) =
          aeval ![b, P.der_117 v] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
        simp
      have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
        rw [Fintype.card_fin]
        exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)
      rw [Function.iterate_succ_apply']
      refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot _ (Fin 2) _ _ hcard hw'
        ⟨X 0 * X 1 ^ e, 1, valuation_integrality_condition_6.bounded_monomial_one_1 _ h_monic_17 ?_,
          valuation_integrality_condition_6.bounded_monomial_one_1 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      have := hG.add_le_iterate_succ_of_le_iterate_2 4 k
      have := hreg.2.2.2.1
      omega
    have h1 : 1 ≤ w (z.val (b * P.der_117 v ^ e)) :=
      not_lt.mp fun h_loc_18716 => not_lt.mpr h_loc_15676 (((hiff 5 (by norm_num) _ hc).2).mpr h_loc_18716)
    have h_loc_5200 := hA 0 (by norm_num) b hb
    have hme_112 := hA 4 (by norm_num) _ blo_104
    rwa [residue_congr_mul z h_loc_5200 (z.A.pow_mem hme_112 e), valuation_integrality_condition_6.valuation_bound_of_curve_expansion z hme_112, map_mul, map_pow] at h1
  · right
    have hJ' : Alg_102 (G^[5] k) (P.x ∘ T) (P.der_117 v') := by
      rw [Function.iterate_succ_apply]
      exact hG.derivation_basis_consequence hT hD hv'.1
    have h_ne_zero_1191 : P.der_117 v' ≠ 0 := hv'.2
    have am := hG.alg_size_arithmetic ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
    set q := P.der_117 v / P.der_117 v' with hq
    have h_loc_22325 : Alg_102 (G^[7] k) (P.x ∘ T) q := by
      have hinv : Alg_102 (G^[6] k) (P.x ∘ T) (P.der_117 v')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (am _ _ _ hJ' hJ').2.2.2.1
      have h_loc_12488 : Alg_102 (G^[6] k) (P.x ∘ T) (P.der_117 v) :=
        alg_111 (hG.maj_100 (by norm_num) le_rfl) blo_104
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (am _ _ _ h_loc_12488 hinv).2.1
    have h_le_85 : O.valuation q < 1 := by
      by_contra has_independent_restrictions
      push_neg at has_independent_restrictions
      have h2 : O.valuation (P.der_117 v') ≤ O.valuation q * O.valuation (P.der_117 v') :=
        le_mul_of_one_le_left' has_independent_restrictions
      rw [← map_mul, hq, div_mul_cancel₀ _ h_ne_zero_1191] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hiff 7 le_rfl _ h_loc_22325).2).mp h_le_85
    have com_102 : z.val (P.der_117 v) = z.val q * z.val (P.der_117 v') := by
      rw [← residue_congr_mul z (hA 7 (by norm_num) _ h_loc_22325) (hA 5 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ h_ne_zero_1191]
    refine ⟨v', hv', fun l => (hunit 1 (by norm_num) _ (hv'.1 l)).mp (h_arg_13070 l), ?_⟩
    have hN := valuation_integrality_condition_6.abs_norm_mul_place_le_one w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show Place_1.log_residue_norm (Sum.inr w : Place_1 F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Real.exp_log hpos, com_102, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end integral_submodule_lift_1

open integral_submodule_lift_1 in
theorem integral_submodule_lift : LogarithmicHeights_1.integral_submodule_lift_1 := by
  intro a G G' hS h_loc_10601 g L s N E P T e r t b u hT hreg hu hs F _ _ z w hz hw ht hu1
  have hG := hS.1
  obtain ⟨O, h_le_3431, hO⟩ := exists_valuation_over_unit_bound_place hz w hw
  have key : ∀ j ≤ L, ∃ u', IntegralDifferentialBasis (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.der_117 u')) ^ e ∨
        exp (j * Place_1.log_residue_norm (.inr w)) * w (z.val (P.der_117 u)) ≤ w (z.val (P.der_117 u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, wed_100, hv1, exists_linear_derivation_matrix⟩ := ih (by omega)
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.maj_100 (by omega) le_rfl
      rcases exists_linear_derivation_matrix with hstop | h_le_7551
      · exact ⟨v, w_arith.polynomial_submodule_integrality_condition.integral_submodule_lift_1.lifted_field_basis_mono_1 hmono wed_100, hv1, Or.inl hstop⟩
      · have h_le_4151 : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have h_loc_9582 : G^[8] (G^[j] g) ≤ s := by
          rw [← Function.iterate_add_apply]
          exact (hS.iterate_le_size_add_mul (by omega : 8 + j ≤ 99 * L) g).trans hs
        rcases regularity_under_point_transfer hG h_loc_10601 hT (w_arith.polynomial_submodule_integrality_condition.integral_submodule_lift_1.valuation_rank_bound_mono (hG.le_iterate_of_growth j g) hreg) hz.tangent_finrank_eq_trdeg_of_adjoin_eq_top
          w h_le_3431 hO h_loc_9582 ht wed_100 hv1 with hstop | ⟨v', hv', h_arg_13070, h_arg_13937⟩
        · exact ⟨v, w_arith.polynomial_submodule_integrality_condition.integral_submodule_lift_1.lifted_field_basis_mono_1 hmono wed_100, hv1, Or.inl hstop⟩
        · refine ⟨v', h_le_4151 ▸ hv', h_arg_13070, Or.inr ?_⟩
          calc exp (((j + 1 : ℕ) : ℝ) * Place_1.log_residue_norm (.inr w)) * w (z.val (P.der_117 u))
              = exp (Place_1.log_residue_norm (.inr w)) *
                  (exp ((j : ℝ) * Place_1.log_residue_norm (.inr w)) * w (z.val (P.der_117 u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (Place_1.log_residue_norm (.inr w)) * w (z.val (P.der_117 v)) :=
                mul_le_mul_of_nonneg_left h_le_7551 (exp_pos _).le
            _ ≤ w (z.val (P.der_117 v')) := h_arg_13937
  obtain ⟨u', hu', h_loc_6528, exists_linear_derivation_matrix⟩ := key L le_rfl
  exact ⟨u', w_arith.polynomial_submodule_integrality_condition.integral_submodule_lift_1.lifted_field_basis_mono_1 ((hS.iterate_le_size_add_mul (by omega : L ≤ 99 * L) g).trans hs) hu',
    h_loc_6528, exists_linear_derivation_matrix⟩

end w_arith.LogarithmicHeights_1
