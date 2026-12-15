module

public import P.ExistsAlgClosedValuationExtension_M31302

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)

theorem uniform_stochastic_matrix_estimate {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)]
    {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → double_block_equiv} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → double_block_equiv),
      G.val (is_term_eval_section T y) + c * half_support_integral k - C * half_support_integral k ^ 2 ≤ G.val (is_term_eval_section (tensor_power_eval T A) fun p => y p.1 + k p.2)) :
    differential_order_condition G T y c := by
  intro A _ _ _ k
  have start : G.val (is_term_eval_section (tensor_power_eval T A) fun p => y p.1) ≤ G.val (is_term_eval_section T y) := by
    rw [weighted_flat_value_eq, flat_value_change_box]
    exact weighted_flat_value_antitone G _ fun p => .inr ⟨p.1, rfl, le_rfl⟩
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → G.val (is_term_eval_section T y) + c * half_support_integral k ≤
      G.val (is_term_eval_section (tensor_power_eval T A) fun p => y p.1 + k p.2) + τ * (C * half_support_integral k ^ 2) := fun τ h0 h1 => by
    have conv := (G.convex_on_evaluation (tensor_power_eval T A)).2 (Set.mem_univ fun p => y p.1) (Set.mem_univ fun p => y p.1 + k p.2)
      (sub_nonneg.2 h1) h0.le (sub_add_cancel 1 τ)
    have e : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
        fun p => y p.1 + τ • k p.2 := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    have small := h A fun a => τ • k a
    rw [half_support_integral_smul k h0.le] at small
    simp only [e, smul_eq_mul] at conv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left start (sub_nonneg.2 h1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < C * half_support_integral k ^ 2 + 1 := by positivity
  refine (key (min 1 (ε / (C * half_support_integral k ^ 2 + 1))) (lt_min one_pos (div_pos hε hpos)) (min_le_left ..)).trans ?_
  have h1 := (le_div_iff₀ hpos).1 (min_le_right 1 (ε / (C * half_support_integral k ^ 2 + 1)))
  linarith [lt_min one_pos (div_pos hε hpos)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem axis_eval_le_influence (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (is_term_eval_section T (axis_configuration ξ L)) ≤ (L - 1) * coordinate_influence T (.inl true) + coordinate_influence T (.inl false) + tensor_weight T ξ +
      coordinate_influence T (.inl false) * Y ^ 2 / 4 := by
  classical
  have move := G.move T (axis_configuration ξ 1) (.inl true) !₂[0, L] {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have e : Function.update (axis_configuration ξ 1) (.inl true) !₂[0, L] = axis_configuration ξ L := by
    funext v
    rcases v with (_ | _) | e <;> simp [axis_configuration]
  have hd : dist (axis_configuration ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    simp [axis_configuration, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hL)]
  rw [e, G.distance_eq_dist, hd] at move
  have combine_arithmetic_bounds := coordinate_influence_quadratic_bound h G one_pos
  unfold coordinate_influence at combine_arithmetic_bounds ⊢
  linarith

private theorem axis_configuration_midpoint_bound (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (is_term_eval_section T (axis_configuration ξ L)) ≤
      η * G.val (is_term_eval_section T (axis_configuration ξ (L / 2))) + L / 2 * G.val (is_term_eval_section T (axis_configuration ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by positivity
  have conv := (G.convex_on_evaluation T).2 (Set.mem_univ (axis_configuration ξ (L / 2))) (Set.mem_univ (axis_configuration ξ (L + η)))
    (div_nonneg hη hs.le) (div_nonneg (half_pos hL).le hs.le) (by field_simp; ring)
  have e : (η / (L / 2 + η)) • axis_configuration ξ (L / 2) + (L / 2 / (L / 2 + η)) • axis_configuration ξ (L + η) =
      axis_configuration ξ L := by
    ext ((_ | _) | e) i <;> fin_cases i <;> simp [axis_configuration] <;> field_simp <;> ring
  simp only [e, smul_eq_mul] at conv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at conv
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
  have h_lt_325 : 0 < L := by linarith
  have mat_110 : G.val (is_term_eval_section T (axis_configuration ξ (L / 2))) ≤
      G.val (is_term_eval_section T (axis_configuration ξ L)) - L / 2 * coordinate_influence T (.inl true) + L * ((D + δ + Q / 4) / L) := by
    rw [mul_div_cancel₀ _ h_lt_325.ne']
    linarith [axis_eval_le_influence h G (L := L / 2) (by linarith), hQ false]
  refine le_of_mul_le_mul_left ?_ (half_pos h_lt_325)
  linarith [axis_configuration_midpoint_bound (T := T) (ξ := ξ) G h_lt_325 hη, mul_le_mul_of_nonneg_left mat_110 hη]

private theorem coordinate_influence_true_le_false_add (h_ne_zero_368 : 0 ≤ Q) : coordinate_influence T (.inl true) - (D + Q / 8) / L ≤ coordinate_influence T (.inl false) := by
  have h_lt_325 : 0 < L := by linarith
  have h1 : coordinate_influence T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 :=
    div_le_div₀ h_ne_zero_368 (hQ false) (by norm_num) (by linarith)
  rw [sub_le_comm, le_div_iff₀ h_lt_325]
  linarith [coordinate_influence_quadratic_bound h G h_lt_325]

include h_loc_3846 in
private theorem axis_configuration_linear_lower_bound (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A] {k : A → double_block_equiv} {q : A}
    {ϖ : ℝ} (hk : AnchoredStrip k q ϖ) (hei_109 : ∃ a, k a 1 = 0) :
    G.val (is_term_eval_section T (axis_configuration ξ L)) + (coordinate_influence T (.inl true) - 4 * (D + δ + Q) / L) * half_support_integral k -
        coordinate_influence T (.inl true) / L * half_support_integral k ^ 2 ≤ G.val (is_term_eval_section (tensor_power_eval T A) fun p => axis_configuration ξ L p.1 + k p.2) := by
  have h_lt_325 : 0 < L := by linarith
  have hout := coordinate_influence_nonneg T (.inl true)
  have h_ne_zero_368 : 0 ≤ Q := (mul_nonneg hout (sq_nonneg Y)).trans (hQ true)
  have hη := (hk.box q).2.2
  have hsplit := weight_add_size_eq_integral k
  have height_linear_forms_le := coordinate_le_configuration_weight k q
  have hei_109 : 0 ≤ configuration_size k := by simpa [hei_109.choose_spec] using neg_coordinate_le_configuration_size k hei_109.choose
  have hV := half_support_integral_nonneg k
  have hϖ : ϖ ≤ half_support_integral k := by
    obtain ⟨a, ha⟩ := hk.left
    have h1 := PiLp.dist_apply_le (k q) (k a) 0
    rw [hk.right, ha, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hk.nonneg_of_invariant_approximation] at h1
    exact h1.trans (half_support_integral_eq_range k ▸ dist_le_set_bound (Set.finite_range k).isBounded ⟨q, rfl⟩ ⟨a, rfl⟩)
  have e1 : (D + δ + Q / 4) / L * k q 1 ≤ (D + δ + Q / 4) / L * half_support_integral k := by gcongr; linarith
  have e2 : (D + Q / 8) / L * configuration_size k ≤ (D + Q / 8) / L * half_support_integral k := by gcongr; linarith
  have spe_100 : half_support_integral k * (Y / L) ^ 2 * coordinate_influence T (.inl true) ≤ Q / 2 / L * half_support_integral k := by
    have : coordinate_influence T (.inl true) * Y ^ 2 / L / L ≤ Q / 2 / L := by gcongr; exact hQ true
    calc _ = coordinate_influence T (.inl true) * Y ^ 2 / L / L * half_support_integral k := by ring
      _ ≤ _ := by gcongr
  have finite_prime_condition_of_max_valuation_diff : half_support_integral k * (ϖ / L) * coordinate_influence T (.inl true) ≤ coordinate_influence T (.inl true) / L * half_support_integral k ^ 2 :=
    calc _ ≤ half_support_integral k * (half_support_integral k / L) * coordinate_influence T (.inl true) := by gcongr
      _ = _ := by ring
  have total : (2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L) * half_support_integral k ≤ 4 * (D + δ + Q) / L * half_support_integral k := by
    have : 2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L = (3 * D + 2 * δ + 9 * Q / 8) / L := by ring
    rw [this]
    gcongr
    linarith
  have h_loc_14867 : half_support_integral k * coordinate_influence T (.inl true) = (configuration_weight_1 k + configuration_size k) * coordinate_influence T (.inl true) := by rw [hsplit]
  linarith [support_integral_estimate h G hk h_lt_325, axis_configuration_increment_lower_bound h G hL h_loc_3846 hQ hf hη,
    mul_le_mul_of_nonneg_left (coordinate_influence_true_le_false_add h G hL hQ hf h_ne_zero_368) hei_109]

include h_loc_3846 in
theorem axis_configuration_influence_lower_bound (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    differential_order_condition G T (axis_configuration ξ L) (coordinate_influence T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine uniform_stochastic_matrix_estimate (C := coordinate_influence T (.inl true) / L) (div_nonneg (coordinate_influence_nonneg ..) (by linarith))
    fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨l, hl⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 1
  let c : double_block_equiv := !₂[-k q 0, -k b 1]
  have hk : AnchoredStrip (fun a => k a + c) q (k q 0 - k l 0) :=
    ⟨fun a => by simp [c, hq a, hl a, hb a], ⟨l, by simp [c]; ring⟩, by simp [c]⟩
  have h1 := axis_configuration_linear_lower_bound h G hL h_loc_3846 hQ hf hD hδ hk ⟨b, by simp [c]⟩
  have h2 := G.base_estimate_of_norm_transform (is_term_eval_section (tensor_power_eval T A) fun p => axis_configuration ξ L p.1 + k p.2) c
  simp only [half_support_integral_translate, ← add_assoc] at h1
  exact h1.trans h2.le

end sum

end Ari_102.FiniteConfigurations.FiniteSetFamilies
