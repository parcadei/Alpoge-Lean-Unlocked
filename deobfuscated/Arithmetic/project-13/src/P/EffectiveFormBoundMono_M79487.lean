import P.ValuativeRankOneBounds_M81933
import P.EvalWeightedHomogeneousScale_M33132
import P.PeriodSeriesRelation_M14948
import P.RadicalMapMaximalIdealOfReducedFibers_M83655

namespace w_arith.FixedDegree_1.VariableIndex
open Fintype (card)

abbrev finite_pattern_type (s r W : ℕ) : Type :=
  Fin 3 × Bool × ((Fin s ⊕ Fin r) → Fin (2 * W + 1)) × (Fin s ⊕ Fin r) ×
      (Fin (s + 1) → Equiv.Perm (Fin (s + r)))

def finite_pattern_type.place_degree_bound {s r W : ℕ} (c : finite_pattern_type s r W) (l : Fin s ⊕ Fin r) : ℤ :=
  if c.1 = 0 then 0 else ((c.2.2.1 l : ℕ) : ℤ) - W

def finite_pattern_type.kind {s r W : ℕ} (c : finite_pattern_type s r W) : Fin 3 :=
  if c.1 = 1 ∧ c.place_degree_bound c.2.2.2.1 = 0 then 2 else c.1

def finite_pattern_type.affine_chart_of_stalk_condition {s r W : ℕ} (c : finite_pattern_type s r W) : ValuativeRankOneBounds (Fin s ⊕ Fin r) :=
  ⟨c.kind, c.2.1, c.place_degree_bound, c.2.2.2.1⟩

theorem finite_pattern_type.chart_pattern_weight_bound {s r W : ℕ} (c : finite_pattern_type s r W) : c.affine_chart_of_stalk_condition.valuation_weight_bound W := by
  refine ⟨fun l => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [affine_chart_of_stalk_condition, place_degree_bound]
    split_ifs
    · simp
    · have := (c.2.2.1 l).isLt
      omega
  · funext l
    simp only [affine_chart_of_stalk_condition, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · simp [place_degree_bound, h]
  · simp only [affine_chart_of_stalk_condition, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · intro h0
      exact h' ⟨h, h0⟩

theorem pattern_bound_eq (s r W : ℕ) :
    card (finite_pattern_type s r W) = 3 * (2 * ((2 * W + 1) ^ (s + r) *
        ((s + r) * (s + r).factorial ^ (s + 1)))) := by
  simp only [finite_pattern_type, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_sum]

private theorem six_mul_le_four_pow (K : ℕ) (hK : 2 ≤ K) : 6 * K ≤ 4 ^ (2 * K - 2) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
    rw [h, pow_add]
    omega

theorem card_pattern_le_pow {K s r W : ℕ} (hs : 0 < s) (hK : s + r ≤ K) (hW : (K + 1) ^ K ≤ W) :
    card (finite_pattern_type s r W) ≤ (W + 2) ^ (4 * K) := by
  rw [pattern_bound_eq]
  rcases Nat.lt_or_ge K 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : K = 1 := by omega
    norm_num
    nlinarith [Nat.zero_le W, sq_nonneg (W + 2), Nat.zero_le (W * W), Nat.zero_le (W * W * W)]
  · set n := s + r
    set A := W + 2
    have hA1 : 1 ≤ A := by omega
    have hKA : (K + 1) ^ K ≤ A := by omega
    have hfac : n.factorial ≤ A :=
      (Nat.factorial_le hK).trans ((Nat.factorial_le_pow K).trans
        ((Nat.pow_le_pow_left (by omega) K).trans hKA))
    have htwo : 2 ^ K ≤ A := (Nat.pow_le_pow_left (by omega) K).trans hKA
    have hbase : (2 * W + 1) ^ n ≤ A ^ (K + 1) := by
      calc (2 * W + 1) ^ n ≤ (2 * A) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ (2 * A) ^ K := Nat.pow_le_pow_right (by omega) hK
        _ = 2 ^ K * A ^ K := mul_pow 2 A K
        _ ≤ A * A ^ K := Nat.mul_le_mul_right _ htwo
        _ = A ^ (K + 1) := by ring
    have h_le_562 : n.factorial ^ (s + 1) ≤ A ^ (K + 1) :=
      (Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right hA1 (by omega))
    have abv_100 : 6 * K ≤ A ^ (2 * K - 2) :=
      (six_mul_le_four_pow K h2).trans (Nat.pow_le_pow_left
          ((Nat.pow_le_pow_right (by norm_num) h2).trans htwo) _)
    calc 3 * (2 * ((2 * W + 1) ^ n * (n * n.factorial ^ (s + 1))))
        = 6 * n * ((2 * W + 1) ^ n * n.factorial ^ (s + 1)) := by ring
      _ ≤ 6 * K * (A ^ (K + 1) * A ^ (K + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hK) (Nat.mul_le_mul hbase h_le_562)
      _ ≤ A ^ (2 * K - 2) * (A ^ (K + 1) * A ^ (K + 1)) := Nat.mul_le_mul_right _ abv_100
      _ = A ^ (4 * K) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega

end w_arith.FixedDegree_1.VariableIndex

namespace w_arith.FixedDegree_1
open Fintype (card)

namespace bounded_valuation_weight_enumeration

private def relation_of_nonmembership {s r W : ℕ} (c : VariableIndex.finite_pattern_type s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem exists_limit_model_of_coprime_sequences {s r W : ℕ} (κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)) (hκ : κ.valuation_weight_bound W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : VariableIndex.finite_pattern_type s r W, c.affine_chart_of_stalk_condition = κ ∧ relation_of_nonmembership c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have parabolic_lie_automorphism_exp_of_nilpotent_ad : VariableIndex.finite_pattern_type.place_degree_bound
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : VariableIndex.finite_pattern_type s r W) = κ.e := by
      funext l
      simp only [VariableIndex.finite_pattern_type.place_degree_bound]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [VariableIndex.finite_pattern_type.affine_chart_of_stalk_condition, VariableIndex.finite_pattern_type.kind, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [relation_of_nonmembership]

end bounded_valuation_weight_enumeration

theorem arithmetic_polynomial_estimate_holds : bounded_valuation_weight_enumeration := by
  intro s r K W hs hK hW
  refine ⟨VariableIndex.finite_pattern_type s r W, inferInstance, VariableIndex.finite_pattern_type.affine_chart_of_stalk_condition,
    bounded_valuation_weight_enumeration.relation_of_nonmembership, VariableIndex.card_pattern_le_pow hs hK hW,
    VariableIndex.finite_pattern_type.chart_pattern_weight_bound, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := bounded_valuation_weight_enumeration.exists_limit_model_of_coprime_sequences κ hκ τ
  exact ⟨c, hc, hτ⟩

end w_arith.FixedDegree_1

namespace w_arith.FixedDegree_1
open w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.RelativeForm_1 NumberField Module
open AbcStatement_1 (ht)

private theorem logarithmic_field_height_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logarithmic_field_height F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ log_discriminant F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold logarithmic_field_height
  positivity

private theorem lie_word_height_nonneg {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ height_1 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold height_1
  linarith

private theorem cubic_le_power_growth (b : ℕ) : 100 * (b + 1) ^ 3 ≤ power_growth_bound 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = power_growth_bound 0 b := by simp only [power_growth_bound]; ring

private theorem power_growth_le_comparison (hF : siegel_generator_iteration_bounds) (b : ℕ) : power_growth_bound 0 b ≤ hom_congruence_of_trace_nondegenerate 0 2 b := by
  have h := ((hF 0).2.2 (power_growth_bound 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem mixed_cubic_le_comparison (hF : siegel_generator_iteration_bounds) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ hom_congruence_of_trace_nondegenerate 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ power_growth_bound 0 g := cubic_le_power_growth g
    _ ≤ hom_congruence_of_trace_nondegenerate 0 2 g := power_growth_le_comparison hF g

theorem number_field_polynomial_finset_bound : valuative_matrix_polynomial_condition := by
  intro hF F _ _ K W g γ _ c J hK hW blo_104
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) := by
    exact_mod_cast mixed_cubic_le_comparison hF hK hW
  have he := logarithmic_field_height_nonneg F
  have hh := lie_word_height_nonneg c
  have hL : (0 : ℝ) ≤ (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * logarithmic_field_height F
      ≤ (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) * logarithmic_field_height F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) * (height_1 c + logarithmic_field_height F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := blo_104

end w_arith.FixedDegree_1

namespace w_arith.FixedDegree_1

theorem polynomial_height_condition_is_satisfied : polynomial_height_condition_14 :=
  fun _ _ _ _ _ _ _ hs hX hx hV => fixed_degree_place_criterion.MarkedSubalgebraFamily.matrix_condition_of_empty_complement hs hx hV hX

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.RelativeForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace has_affine_point

theorem eval_subst_eq_nested_eval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = eval_nested_mv_polynomial c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, eval_nested_mv_polynomial]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [eval_nested_mv_polynomial]

theorem pderiv_aeval_sum_inr {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

end has_affine_point

open has_affine_point in
theorem exists_affine_point : has_affine_point := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_14065, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [witt_constraint_polynomials, Option.elim]
    rw [eval_subst_eq_nested_eval]
    exact h_loc_14065.zero i
  · simp only [witt_constraint_polynomials, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [weighted_transpose]
      field_simp [h_loc_14065.ne_zero l]
    simp_rw [hcol, pderiv_aeval_sum_inr, eval_subst_eq_nested_eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := h_loc_14065.tangent b i
    calc ∑ l, eval_nested_mv_polynomial c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, eval_nested_mv_polynomial c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1

private theorem double_exponential_mono {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem degree_bound_monotone (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    recursive_bound_with_fourfold_iterate d n L ≤ recursive_bound_with_fourfold_iterate d n L' := by
  unfold recursive_bound_with_fourfold_iterate hei_104
  exact Nat.mul_le_mul_left _ (by omega)

private theorem lt_recursive_degree_bound (d n L : ℕ) : L < recursive_bound_with_fourfold_iterate d n L := by
  unfold recursive_bound_with_fourfold_iterate hei_104
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem height_power_double_exp_bound (h_loc_22189 : log_height_power_double_exp_bound) (d L : ℕ) :
    (log_height_bound_2 d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + log_height_bound_1 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (h_loc_22189 d L)

private theorem recursive_height_base_bound (h_loc_21587 : number_field_log_condition) (h_loc_22189 : log_height_power_double_exp_bound) (n d L : ℕ) :
    recursive_height_bound d n 0 L ≤ 2 ^ 2 ^ (L + log_height_bound_1 d) := by
  have h : recursive_height_bound d n 0 L ≤ log_height_bound_2 d L := by
    rw [recursive_height_bound]
    exact h_loc_21587 d _ _ (double_exponential_mono (Nat.le_add_right L (8 * (d + 3))))
  calc recursive_height_bound d n 0 L ≤ log_height_bound_2 d L + 2 := by omega
    _ ≤ (log_height_bound_2 d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := h_loc_22189 d L

private theorem triple_product_double_exp_bound {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have h_loc_2605 : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem logarithmic_height_estimate : uniform_log_bound_condition := by
  intro h_loc_21587 h_loc_22189 d n s
  induction s with
  | zero =>
    intro L
    have h := lt_recursive_degree_bound d n (L + (0 + 1) * log_height_bound_1 d)
    exact (recursive_height_base_bound h_loc_21587 h_loc_22189 n d L).trans (double_exponential_mono (by omega))
  | succ s ih =>
    intro L
    have h_loc_2468 : L + log_height_bound_1 d + (s + 1) * log_height_bound_1 d = L + (s + 1 + 1) * log_height_bound_1 d := by
      ring
    have h_loc_7739 := ih (L + log_height_bound_1 d)
    rw [h_loc_2468] at h_loc_7739
    have h_le_527 : L + log_height_bound_1 d ≤ L + (s + 1 + 1) * log_height_bound_1 d := by nlinarith
    have h_loc_14932 := lt_recursive_degree_bound d n (L + (s + 1 + 1) * log_height_bound_1 d)
    rw [recursive_height_bound]
    exact triple_product_double_exp_bound (double_exponential_mono (degree_bound_monotone d n (by omega)))
      ((height_power_double_exp_bound h_loc_22189 d L).trans (double_exponential_mono (by omega))) h_loc_7739

end w_arith.FixedDegree_1

namespace w_arith.FixedDegree_1

private theorem two_pow_le_succ_factorial (d : ℕ) : 2 ^ d ≤ (d + 1).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ d + 1 + 1 := by omega
    calc 2 ^ d * 2 ≤ (d + 1).factorial * (d + 1 + 1) := Nat.mul_le_mul ih h2
      _ = (d + 1 + 1) * (d + 1).factorial := Nat.mul_comm _ _

private theorem nested_power_bound_1 (f : ℕ) (hf : 1 ≤ f) : ((f ^ 6) ^ 3 + 1) ^ 7 ≤ 128 * f ^ 126 := by
  have h1 : 1 ≤ f ^ 18 := Nat.one_le_pow _ _ hf
  have h2 : (f ^ 6) ^ 3 + 1 ≤ 2 * f ^ 18 := by
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring]; omega
  calc ((f ^ 6) ^ 3 + 1) ^ 7 ≤ (2 * f ^ 18) ^ 7 := Nat.pow_le_pow_left h2 7
    _ = 128 * f ^ 126 := by ring

private theorem discriminant_factorial_bounds (d n : ℕ) :
    d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3) ^ 2) := by
  ring_nf
  nlinarith [Nat.zero_le (n * d), Nat.zero_le (n * d ^ 2), Nat.zero_le d, Nat.zero_le n]

private theorem polynomial_size_product_bound_2 (d n f A B C : ℕ) (hf : 24 ≤ f) (hd : d + 3 ≤ f)
    (hA : A ≤ 128 * f ^ 126) (hB : B ≤ f ^ 2) (hC : C ≤ (n + 2) * (6010 * f ^ 2)) :
    10 ^ 25 * (2 * (n + 2)) * A * B * C + d + 3 ≤ f ^ 160 * (n + 2) ^ 2 := by
  have h1 : 10 ^ 25 * (2 * (n + 2)) * A * B * C ≤
      10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) := by
    gcongr
  have h2 : 10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) =
      (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 := by ring
  have hK : 10 ^ 25 * 2 * 128 * 6010 ≤ f ^ 29 :=
    calc 10 ^ 25 * 2 * 128 * 6010 ≤ 24 ^ 29 := by norm_num
      _ ≤ f ^ 29 := Nat.pow_le_pow_left hf 29
  have h3 : (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2
        ≤ f ^ 29 * f ^ 130 * (n + 2) ^ 2 := by gcongr
      _ = f ^ 159 * (n + 2) ^ 2 := by ring
  have hf1 : 1 ≤ f := by omega
  have h4 : f ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc f = f ^ 1 * 1 := by ring
      _ ≤ f ^ 159 * (n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hf1 (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have h5 : 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f ^ 160 * (n + 2) ^ 2 := by
    calc 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f * (f ^ 159 * (n + 2) ^ 2) := by gcongr; omega
      _ = f ^ 160 * (n + 2) ^ 2 := by ring
  omega

theorem log_height_principle_holds : log_height_principle := by
  intro d n hd
  unfold recursive_bound_with_fourfold_iterate hei_104 w_arith.One.degree_cutoff log_height_bound_1
  have hf : 24 ≤ (d + 3).factorial := by
    have : (3 + 1).factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have hlo_173 : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  have hB : 2 ^ d * (d + 2).factorial ≤ (d + 3).factorial ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul ((two_pow_le_succ_factorial d).trans (Nat.factorial_le (by omega)))
      (Nat.factorial_le (by omega))
  have hC : d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3).factorial ^ 2) :=
    (discriminant_factorial_bounds d n).trans (by gcongr)
  exact polynomial_size_product_bound_2 d n _ _ _ _ hf hlo_173 (nested_power_bound_1 _ (by omega)) hB hC

end w_arith.FixedDegree_1

namespace w_arith.FixedDegree_1
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1

namespace log_bound_mono_2

theorem effective_form_bound_mono {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end log_bound_mono_2

theorem log_bound_monotone : log_bound_mono_2 := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => log_bound_mono_2.effective_form_bound_mono hg (h.2.1 i),
    fun i => log_bound_mono_2.effective_form_bound_mono hg (h.2.2 i)⟩

end w_arith.FixedDegree_1
