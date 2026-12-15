module
public import P.IntegralHeightCondition_M15122
public import P.AddLeIterateSuccOfLeIterate_M17163

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

theorem bounded_degree_solution_estimate (eventually_uniform_galois_estimate : coordinate_and_rescaled_coefficient_heights) (sum : integral_point_property) {G : ℕ → ℕ} (hG : Num_100 G)
    (facts : field_growth_function_condition G) (fibre : degree_bound_condition_1 G) (d H : ℕ) {K : Type} [Field K] [NumberField K]
    (a b c : K) (S : Set K) (T : Set (K × K)) (W : ℝ) (hd : finrank ℚ K ≤ d) (hc : c ≠ 0) (h_mem_1800 : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hS : IntermediateField.adjoin ℚ S = ⊤) (hW : 0 ≤ W)
    (h_mem_603 : ∀ z ∈ S, ht z ≤ 10100 * (1 + W) + H) (hab : ht a + ht b ≤ 10100 * (1 + W))
    (hT : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ W ≤ weighted_coordinate_sum a b p.1 ∧ ∀ w : FinitePlace K, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) :
    T.encard ≤ iterated_growth_height_bound G d H := by
  obtain ⟨hmono, h_loc_1919⟩ := hG
  obtain ⟨hdisc, h_arg_4329⟩ := facts K
  set k : ℕ := 40400 * (G d + 1) with hk
  set g : ℕ := 10 ^ 4 * (k + 1) with hg
  set B : ℕ := 25 + 6 * H + 4 * G g with hB
  set auxiliary_matrix_minor : ℕ := G d * (1 + 10100 * (1 + B) + H) with h_loc_21879
  set box : ℕ := 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * auxiliary_matrix_minor + 2 * G g + 10)) with height_bound_scaled_monomial
  have hbound : iterated_growth_height_bound G d H = 2 * G g + 20 + G (d + box) ^ 2 := rfl
  rw [hbound]
  set d' := finrank ℚ K
  set D : ℝ := Real.log |(discr K : ℝ)|
  have height_comparison_of_auxiliary_hypotheses : ∀ x : K, 0 ≤ ht x := fun x => div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hD0 : 0 ≤ D := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h_le_3399 : d < G d := by
    have h1 : d + 2 ≤ (d + 2) ^ (d + 2) := Nat.le_self_pow (by omega) _
    have h2 := h_loc_1919 d
    omega
  have h_lt_130 : k ≤ g := by
    have h4 : (10 : ℕ) ^ 4 = 10000 := by norm_num
    rw [hg, h4]
    omega
  have hQ : d' ≤ g := by omega
  have h_diff_2 : (0 : ℝ) ≤ G d := Nat.cast_nonneg _
  have h_loc_8616 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_ne_zero_173 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_loc_23798 : (k : ℝ) + 1 = 40400 * ((G d : ℝ) + 1) + 1 := by rw [hk]; push_cast; ring
  have h_loc_23712 : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by rw [hg]; push_cast; ring
  have h_loc_14637 : ((G d' : ℕ) : ℝ) ≤ G d := Nat.cast_le.mpr (hmono hd)
  have h_loc_24386 : (0 : ℝ) ≤ 10100 * (1 + W) + H := by positivity
  have hDX : D ≤ G d * (1 + (10100 * (1 + W) + H)) :=
    (hdisc S _ hS h_loc_24386 h_mem_603).trans (mul_le_mul_of_nonneg_right h_loc_14637 (by linarith))
  have h_loc_17865 : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace K, w 6 = 1 → w c = 1 → w a ≤ 1 →
      w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1 := fun p hp => ⟨(hT p hp).1, (hT p hp).2.2⟩
  have h_loc_20058 : ∀ T' ⊆ T, ((2 * G g + 20 : ℕ) : ℕ∞) < T'.encard → ∃ p ∈ T', weighted_coordinate_sum a b p.1 ≤
      (ht a + ht b + ht c) / ((k : ℝ) + 1) + 2 * max 0 (D / ((g : ℝ) + 1) + G g) + 10 :=
    fun T' hsub hlt => sum G (fun e f => f ≤ e) (fun e _ L => L / (e + 1) + G e) fibre k K a b c T' hQ hc hΔ
      (fun p hp => h_loc_17865 p (hsub hp)) hlt
  clear_value box auxiliary_matrix_minor B g k D
  rcases le_or_gt T.encard ((2 * G g + 20 : ℕ) : ℕ∞) with h1 | h1
  · exact h1.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  obtain ⟨p, hp, hwp⟩ := h_loc_20058 T subset_rfl h1
  have polynomial_condition_6 : W ≤ weighted_coordinate_sum a b p.1 := (hT p hp).2.1
  have h_loc_22281 : (40400 : ℝ) ≤ (k : ℝ) + 1 := by rw [h_loc_23798]; nlinarith
  have val_151 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hA1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ (1 + W) / 4 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : (1 + W) / 4 * 40400 ≤ (1 + W) / 4 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left h_loc_22281 (by linarith)
    have e2 : (H : ℝ) * 1 ≤ H * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left val_151 h_ne_zero_173
    nlinarith
  have h_loc_5473 : 404000000 * ((G d : ℝ) + 1) ≤ (g : ℝ) + 1 := by rw [h_loc_23712, h_loc_23798]; nlinarith
  have hA2 : D / ((g : ℝ) + 1) ≤ (1 + W) / 8 + 1 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : ((1 + W) / 8 + 1 + H) * (404000000 * ((G d : ℝ) + 1)) ≤ ((1 + W) / 8 + 1 + H) * ((g : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h_loc_5473 (by linarith)
    nlinarith [mul_nonneg h_diff_2 hW, mul_nonneg h_diff_2 h_ne_zero_173]
  have hmax : max 0 (D / ((g : ℝ) + 1) + G g) ≤ (1 + W) / 8 + 1 + H + G g :=
    max_le (by linarith) (by linarith)
  have h_loc_22355 : ((B : ℕ) : ℝ) = 25 + 6 * H + 4 * G g := by rw [hB]; push_cast; ring
  have h_loc_4403 : W ≤ B := by rw [h_loc_22355]; linarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h_loc_21897 : ((auxiliary_matrix_minor : ℕ) : ℝ) = G d * (1 + 10100 * (1 + (B : ℝ)) + H) := by rw [h_loc_21879]; push_cast; ring
  have h_le_1948 : D ≤ auxiliary_matrix_minor := by
    rw [h_loc_21897]
    refine hDX.trans (mul_le_mul_of_nonneg_left ?_ h_diff_2)
    linarith
  have h_le_5978 : ht a + ht b ≤ 10100 * (1 + (B : ℝ)) := hab.trans (by linarith)
  set B₂ : ℝ := 10100 * (1 + (B : ℝ)) + H + 2 * auxiliary_matrix_minor + 2 * G g + 10 with hB₂
  set T₂ : Set (K × K) := {q ∈ T | B₂ < weighted_coordinate_sum a b q.1}
  have h_le_259 : T₂.encard ≤ ((2 * G g + 20 : ℕ) : ℕ∞) := by
    by_contra hlt
    obtain ⟨q, hq, hwq⟩ := h_loc_20058 T₂ (fun q hq => hq.1) (not_le.mp hlt)
    have e1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ ht a + ht b + ht c :=
      div_le_self (by linarith [height_comparison_of_auxiliary_hypotheses a, height_comparison_of_auxiliary_hypotheses b, height_comparison_of_auxiliary_hypotheses c]) val_151
    have e2 : D / ((g : ℝ) + 1) ≤ D := div_le_self hD0 (by linarith)
    have spe_100 : max 0 (D / ((g : ℝ) + 1) + G g) ≤ auxiliary_matrix_minor + G g := max_le (by positivity) (by linarith)
    have finite_prime_condition_of_max_valuation_diff := hq.2
    linarith
  have h_loc_12632 : ((box : ℕ) : ℝ) = 100 * (1 + 10100 * (1 + (B : ℝ)) + B₂) := by
    rw [height_bound_scaled_monomial, hB₂]; push_cast; ring
  set RootCorootAxioms : Set K := {x | ht x ≤ ((box : ℕ) : ℝ)}
  have hsub : T ⊆ T₂ ∪ RootCorootAxioms ×ˢ RootCorootAxioms := by
    intro q hq
    by_cases h_loc_15676 : B₂ < weighted_coordinate_sum a b q.1
    · exact Or.inl ⟨hq, h_loc_15676⟩
    · have hle := not_lt.mp h_loc_15676
      have h2 := (eventually_uniform_galois_estimate K a b q.1 q.2 (hT q hq).1 hΔ).1
      have h3 : ht q.1 + ht q.2 ≤ ((box : ℕ) : ℝ) := by rw [h_loc_12632]; linarith
      have hei_103 := height_comparison_of_auxiliary_hypotheses q.1
      have h_ne_143 := height_comparison_of_auxiliary_hypotheses q.2
      exact Or.inr ⟨show ht q.1 ≤ ((box : ℕ) : ℝ) by linarith, show ht q.2 ≤ ((box : ℕ) : ℝ) by linarith⟩
  have h_le_6371 : RootCorootAxioms.encard ≤ G (d + box) :=
    (h_arg_4329 box).trans (Nat.cast_le.mpr (hmono (by omega)))
  calc T.encard ≤ T₂.encard + (RootCorootAxioms ×ˢ RootCorootAxioms).encard := (Set.encard_mono hsub).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G g + 20 : ℕ) : ℕ∞) + (G (d + box) : ℕ∞) * G (d + box) := by
      rw [Set.encard_prod]
      gcongr
    _ = _ := by push_cast; ring

end Corollaries_1.Integral
