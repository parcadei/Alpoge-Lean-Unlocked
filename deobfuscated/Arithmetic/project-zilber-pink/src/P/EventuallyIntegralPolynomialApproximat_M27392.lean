module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M50719

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : MonotoneTensorFunctional P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private theorem finite_exponential_sum_bound (hG : F.g y ≤ G) (hne_106 : 0 < G) {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ}
    {m : Fin J → ℤ} (hw : ∑ j, Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G) ≤ Real.exp (r / G))
    {B : ℝ} {s : Finset (Fin J)} (hs : ∀ j ∈ s, m j ≤ B) (h0 : ∑ j ∈ s, t j ≠ 0) :
    F.val (is_term_eval_section (∑ j ∈ s, t j) y) ≤ r + B := by
  rw [← div_le_div_iff_of_pos_right hne_106, ← Real.exp_le_exp, add_div, Real.exp_add]
  calc Real.exp _ ≤ _ := F.exp_value_sum_le s (nonempty_of_sum_ne_zero h0) t y hG hne_106
    _ ≤ ∑ j ∈ s, Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G) * Real.exp (B / G) :=
      sum_le_sum fun j hj => by
        rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
        gcongr
        linarith [hs j hj]
    _ ≤ _ := by
      rw [← sum_mul]
      gcongr
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => by positivity).trans hw

theorem tensor_functional_estimate_2.eventually_integral_polynomial_approximation (hG : F.g y ≤ G) (hne_106 : 0 < G) (h : tensor_functional_estimate_2 F ℓ G y S r)
    (hS : Integral S) (B : ℝ) :
    ∃ (b : ℕ) (U : (∀ v, X v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, S x - U x = ℓ ^ b * k) ∧ B ≤ b ∧
      (U ≠ 0 → F.val (is_term_eval_section U y) ≤ r + B) := by
  rcases le_or_gt B 0 with hB | hB
  · exact ⟨0, 0, fun _ => ⟨0, by simp⟩, fun x => (hS x).imp fun n hn => by simp [hn], by simpa,
      fun h => (h rfl).elim⟩
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  let s := univ.filter fun j => (m j : ℝ) < B
  rw [← sum_add_sum_compl s] at hS ⊢
  have hE : rational_functional_condition ℓ ⌈B⌉₊ (∑ j ∈ sᶜ, t j) := rational_functional_condition.pol_100 fun j hj => (hm j).mono <|
    (Int.natCast_ceil_eq_ceil hB.le).trans_le (Int.ceil_le.2 (by simpa [s] using hj))
  have hR : rational_functional_condition ℓ 0 (∑ j ∈ s, t j) := by
    simpa using (rational_functional_condition.regular_of_integral_fraction hS).fg_adjoin_and_is_transcendence_basis (hE.mono (Nat.cast_nonneg _))
  obtain ⟨M, h_loc_12217, h_loc_14898⟩ := hR.exists_bounded_integral_multiplier ⌈B⌉₊
  refine ⟨_, _, h_loc_12217, rational_functional_condition.exists_bounded_integer_relation_2 (S := _ - _) (by rw [← sub_add_eq_add_sub]; exact h_loc_14898.add hE)
    fun x => ⟨_, by rw [Pi.sub_apply, (hS x).choose_spec, (h_loc_12217 x).choose_spec, ← Int.cast_sub]⟩,
    Nat.le_ceil B, fun hU => (F.smul (fun h => hU (by simp [h])) _ _).trans_le ?_⟩
  exact finite_exponential_sum_bound hG hne_106 hw (fun j hj => (mem_filter.1 hj).2.le) fun h => hU (by simp [h])

end Ari_102.FiniteConfigurations
