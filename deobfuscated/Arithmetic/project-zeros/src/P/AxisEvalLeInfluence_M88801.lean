module

public import P.ExistsAlgClosedValuationExtension_M31302

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)

theorem uniform_stochastic_matrix_estimate {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (X v)] {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → double_block_equiv} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → double_block_equiv),
      G.val (is_term_eval_section T y) + c * half_support_integral k - C * half_support_integral k ^ 2 ≤
        G.val (is_term_eval_section (tensor_power_eval T A) fun p => y p.1 + k p.2)) :
    differential_order_condition G T y c := by
  intro A _ _ _ k
  have h0 : G.val (is_term_eval_section (tensor_power_eval T A) fun p => y p.1) ≤ G.val (is_term_eval_section T y) := by
    rw [weighted_flat_value_eq, flat_value_change_box]
    exact weighted_flat_value_antitone G _ fun p => Or.inr ⟨p.1, rfl, le_rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD : 0 < C * half_support_integral k ^ 2 + 1 := by positivity
  obtain ⟨τ, h_le_4907, hτ1, h_arg_5293⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ * (C * half_support_integral k ^ 2 + 1) ≤ ε :=
    ⟨_, lt_min one_pos (div_pos hε hD), min_le_left _ _, (le_div_iff₀ hD).1 (min_le_right _ _)⟩
  have h_le_1258 := (G.convex_on_evaluation (tensor_power_eval T A)).2 (Set.mem_univ fun p : V × A => y p.1)
    (Set.mem_univ fun p : V × A => y p.1 + k p.2) (sub_nonneg.2 hτ1) h_le_4907.le (sub_add_cancel 1 τ)
  have hy : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
      fun p => y p.1 + τ • k p.2 := by
    funext p; simp only [Pi.add_apply, Pi.smul_apply]; module
  simp only [hy, smul_eq_mul] at h_le_1258
  have hk := h A fun a => τ • k a
  rw [half_support_integral_smul k h_le_4907.le] at hk
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hτ1)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem axis_eval_le_influence (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (is_term_eval_section T (axis_configuration ξ L)) ≤ (L - 1) * coordinate_influence T (.inl true) + coordinate_influence T (.inl false) +
      tensor_weight T ξ + coordinate_influence T (.inl false) * Y ^ 2 / 4 := by
  have hy : Function.update (axis_configuration ξ 1) (.inl true) !₂[0, L] = axis_configuration ξ L := by
    funext v; rcases v with (_ | _) | e <;> simp [axis_configuration]
  classical
  have hm := G.move T (axis_configuration ξ 1) (.inl true) !₂[0, L]
    {a : X (.inl true) | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩
  have hd : dist (axis_configuration ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [axis_configuration, Fin.sum_univ_two]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [hy, G.distance_eq_dist, hd] at hm
  change _ ≤ _ + coordinate_influence T (.inl true) * (L - 1) at hm
  have combine_arithmetic_bounds := coordinate_influence_quadratic_bound h G one_pos
  norm_num at combine_arithmetic_bounds
  linarith

private theorem axis_configuration_midpoint_bound (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (is_term_eval_section T (axis_configuration ξ L)) ≤
      η * G.val (is_term_eval_section T (axis_configuration ξ (L / 2))) + L / 2 * G.val (is_term_eval_section T (axis_configuration ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by linarith
  have h_le_1258 := (G.convex_on_evaluation T).2 (Set.mem_univ (axis_configuration ξ (L / 2)))
    (Set.mem_univ (axis_configuration ξ (L + η))) (div_nonneg hη hs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ L / 2) hs.le) (by field_simp <;> ring)
  have hy : (η / (L / 2 + η)) • axis_configuration ξ (L / 2) +
      (L / 2 / (L / 2 + η)) • axis_configuration ξ (L + η) = axis_configuration ξ L := by
    funext v; ext i
    rcases v with (_ | _) | e <;> fin_cases i <;> simp [axis_configuration] <;> field_simp <;> ring
  simp only [hy, smul_eq_mul, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at h_le_1258
  linarith

section sum
variable (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (h_loc_3846 : coordinate_influence T (.inl false) ≤ coordinate_influence T (.inl true) + δ) (hQ : ∀ s, coordinate_influence T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * coordinate_influence T (.inl true) + tensor_weight T ξ - D ≤ G.val (is_term_eval_section T (axis_configuration ξ L)))
include h hL hQ hf

include h_loc_3846 in
private theorem axis_configuration_increment_lower_bound {η : ℝ} (hη : 0 ≤ η) :
    G.val (is_term_eval_section T (axis_configuration ξ L)) + (coordinate_influence T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (is_term_eval_section T (axis_configuration ξ (L + η))) := by
  have hc := axis_configuration_midpoint_bound (T := T) (ξ := ξ) (L := L) G (by linarith) hη
  have ho := axis_eval_le_influence h G (L := L / 2) (by linarith)
  have e : L / 2 * (2 * ((D + δ + Q / 4) / L)) * η = (D + δ + Q / 4) * η := by
    field_simp <;> ring
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < L / 2)
  nlinarith [hQ false]

private theorem coordinate_influence_true_le_false_add (h_ne_zero_368 : 0 ≤ Q) :
    coordinate_influence T (.inl true) - (D + Q / 8) / L ≤ coordinate_influence T (.inl false) := by
  have h_lt_325 : 0 < L := by linarith
  have hi := coordinate_influence_quadratic_bound h G h_lt_325
  have h1 : coordinate_influence T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [hQ false, mul_nonneg (sub_nonneg.2 hL) h_ne_zero_368]
  by_contra hc
  have := mul_lt_mul_of_pos_left (not_le.1 hc) h_lt_325
  linarith [div_mul_cancel₀ (D + Q / 8) h_lt_325.ne']

include h_loc_3846 in
private theorem axis_configuration_linear_lower_bound (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A]
    {k : A → double_block_equiv} {q : A} {ϖ : ℝ} (hk : AnchoredStrip k q ϖ) (hei_109 : ∃ a, k a 1 = 0) :
    G.val (is_term_eval_section T (axis_configuration ξ L)) + (coordinate_influence T (.inl true) - 4 * (D + δ + Q) / L) * half_support_integral k -
        coordinate_influence T (.inl true) / L * half_support_integral k ^ 2 ≤
      G.val (is_term_eval_section (tensor_power_eval T A) fun p => axis_configuration ξ L p.1 + k p.2) := by
  obtain ⟨a, ha⟩ := hei_109
  obtain ⟨b, hb⟩ := hk.left
  have h_lt_325 : 0 < L := by linarith
  have ho := coordinate_influence_nonneg T (.inl true)
  have h_ne_zero_368 := (mul_nonneg ho (sq_nonneg Y)).trans (hQ true)
  have hV := half_support_integral_nonneg k
  have hd : ∀ i j n, k i n - k j n ≤ half_support_integral k := fun i j n => by
    rw [half_support_integral_eq_range]
    exact (le_abs_self _).trans ((PiLp.dist_apply_le _ _ n).trans
      (dist_le_set_bound (Set.finite_range k).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩))
  have h_loc_23438 : k q 1 ≤ half_support_integral k := by linarith [hd q a 1]
  have h_le_2027 : ϖ ≤ half_support_integral k := by linarith [hd q b 0, hk.right]
  have hwV : configuration_size k ≤ half_support_integral k := by linarith [weight_add_size_eq_integral k, coordinate_le_configuration_weight k q, (hk.box q).2.2]
  have binary_cubic_value_1 : (configuration_weight_1 k + configuration_size k) * coordinate_influence T (.inl true) = half_support_integral k * coordinate_influence T (.inl true) := by
    rw [weight_add_size_eq_integral]
  have hY : (Y / L) ^ 2 * coordinate_influence T (.inl true) ≤ Q / L / 2 := by
    rw [div_div, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos h_lt_325 2) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (hQ true) (by linarith : (0 : ℝ) ≤ L * 2),
      mul_nonneg (mul_nonneg h_lt_325.le (sub_nonneg.2 hL)) h_ne_zero_368]
  linarith [support_integral_estimate h G hk h_lt_325, axis_configuration_increment_lower_bound h G hL h_loc_3846 hQ hf (hk.box q).2.2,
    mul_le_mul_of_nonneg_left (coordinate_influence_true_le_false_add h G hL hQ hf h_ne_zero_368) (by linarith [neg_coordinate_le_configuration_size k a] : 0 ≤ configuration_size k),
    mul_le_mul_of_nonneg_left hwV (div_nonneg (by linarith : 0 ≤ D + Q / 8) h_lt_325.le),
    mul_le_mul_of_nonneg_left h_loc_23438 (div_nonneg (by linarith : 0 ≤ D + δ + Q / 4) h_lt_325.le),
    mul_le_mul_of_nonneg_left hY hV,
    mul_le_mul_of_nonneg_left h_le_2027 (mul_nonneg (div_nonneg ho h_lt_325.le) hV),
    mul_nonneg (div_nonneg (by linarith : 0 ≤ D + 2 * δ + 23 * Q / 8) h_lt_325.le) hV,
    show half_support_integral k * (ϖ / L) * coordinate_influence T (.inl true) = coordinate_influence T (.inl true) / L * half_support_integral k * ϖ by ring,
    show 4 * (D + δ + Q) / L * half_support_integral k = 2 * ((D + δ + Q / 4) / L) * half_support_integral k + (D + Q / 8) / L * half_support_integral k +
      half_support_integral k * (Q / L / 2) + (D + 2 * δ + 23 * Q / 8) / L * half_support_integral k by ring]

include h_loc_3846 in
theorem axis_configuration_influence_lower_bound (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    differential_order_condition G T (axis_configuration ξ L) (coordinate_influence T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine uniform_stochastic_matrix_estimate (C := coordinate_influence T (.inl true) / L)
    (div_nonneg (coordinate_influence_nonneg _ _) (by linarith)) fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨m, hm⟩ := Finite.exists_min fun a => k a 1
  have hs := axis_configuration_linear_lower_bound h G hL h_loc_3846 hQ hf hD hδ (k := fun a => k a + !₂[-k q 0, -k m 1]) (q := q)
    (ϖ := k q 0 - k b 0) ⟨fun a => ⟨by simp; linarith [hb a], by simp; linarith [hq a],
      by simp; linarith [hm a]⟩, ⟨b, by simp; ring⟩, by simp⟩ ⟨m, by simp⟩
  have ht := G.base_estimate_of_norm_transform (is_term_eval_section (tensor_power_eval T A) fun p => axis_configuration ξ L p.1 + k p.2) !₂[-k q 0, -k m 1]
  change G.val (is_term_eval_section (tensor_power_eval T A) fun p => axis_configuration ξ L p.1 + k p.2 + _) = _ at ht
  simp only [add_assoc] at ht
  rwa [half_support_integral_translate, ht] at hs

end sum

end Ari_102.FiniteConfigurations.FiniteSetFamilies
