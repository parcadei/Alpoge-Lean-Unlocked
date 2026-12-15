module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M50719

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : MonotoneTensorFunctional P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private theorem finite_exponential_sum_bound (hG : F.g y ≤ G) (hne_106 : 0 < G) {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hw : ∑ j, Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G) ≤ Real.exp (r / G)) {B : ℝ} {s : Finset (Fin J)}
    (hs : ∀ j ∈ s, m j ≤ B) (h0 : ∑ j ∈ s, t j ≠ 0) : F.val (is_term_eval_section (∑ j ∈ s, t j) y) ≤ r + B := by
  rw [← div_le_div_iff_of_pos_right hne_106, ← Real.exp_le_exp, add_div, Real.exp_add]
  refine (F.exp_value_sum_le s (nonempty_of_sum_ne_zero h0) t y hG hne_106).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((sum_le_univ_sum_of_nonneg (s := s) fun _ => (Real.exp_pos _).le).trans hw) (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by linarith [hs j hj]) hne_106.le

theorem tensor_functional_estimate_2.eventually_integral_polynomial_approximation (hG : F.g y ≤ G) (hne_106 : 0 < G) (h : tensor_functional_estimate_2 F ℓ G y S r) (hS : Integral S) (B : ℝ) :
    ∃ (b : ℕ) (U : (∀ v, X v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, S x - U x = ℓ ^ b * k) ∧ B ≤ b ∧
      (U ≠ 0 → F.val (is_term_eval_section U y) ≤ r + B) := by
  classical
  obtain ⟨J, t, m, hm, ht, hw⟩ := h
  rcases le_or_gt B 0 with hB | hB
  · exact ⟨0, 0, fun _ => ⟨0, rfl⟩, fun x => by simpa using hS x, by simpa using hB, fun h => absurd rfl h⟩
  set E := ∑ j with B ≤ m j, t j with h_loc_18443
  set R := ∑ j with ¬B ≤ m j, t j with h_loc_18331
  have hsplit : S = E + R := ht.trans (sum_filter_add_sum_filter_not _ _ _).symm
  have hE : rational_functional_condition ℓ ⌈B⌉₊ E := rational_functional_condition.pol_100 fun j hj => (hm j).mono <| by
    rw [Int.natCast_ceil_eq_ceil hB.le]
    exact Int.ceil_le.2 (mem_filter.1 hj).2
  have hR : rational_functional_condition ℓ 0 R := by
    rw [show R = S - E by rw [hsplit, add_sub_cancel_left]]
    exact (rational_functional_condition.regular_of_integral_fraction hS).fg_adjoin_and_is_transcendence_basis (hE.mono (Int.natCast_nonneg _))
  obtain ⟨M, hM, h_loc_3178⟩ := hR.exists_bounded_integral_multiplier ⌈B⌉₊
  refine ⟨⌈B⌉₊, (M : ℚ) • R, hM, rational_functional_condition.exists_bounded_integer_relation_2 (S := S - (M : ℚ) • R) ?_ fun x => ?_, Nat.le_ceil B, fun hU => ?_⟩
  · rw [hsplit, add_sub_assoc]
    exact hE.add h_loc_3178
  · obtain ⟨a, ha⟩ := hS x
    obtain ⟨b, hb⟩ := hM x
    exact ⟨a - b, by rw [Pi.sub_apply, ha, hb, Int.cast_sub]⟩
  · rw [F.smul (left_ne_zero_of_smul hU)]
    exact finite_exponential_sum_bound hG hne_106 hw (fun j hj => (not_le.1 (mem_filter.1 hj).2).le) (right_ne_zero_of_smul hU)

end Ari_102.FiniteConfigurations
