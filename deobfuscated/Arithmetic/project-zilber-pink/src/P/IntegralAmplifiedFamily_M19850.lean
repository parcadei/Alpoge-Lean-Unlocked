module

public import P.AffineRelationBifiltrationTransfer_M27731

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open LogarithmicSum

namespace Liouville

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]

abbrev edge_length_data (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) : Type :=
  Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊

noncomputable def weighted_tensor_functional_1 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ℓ : ∀ i, (∀ p, A i p) → ℚ)
    (a : ℕ) (ρ : ι → ℝ) : (∀ p, Σ i, (Fin a → A i p) × edge_length_data E len (ρ i)) → ℚ :=
  deriv_eq_sum_of_weighted_sum (X := fun i p => (Fin a → A i p) × edge_length_data E len (ρ i)) fun i =>
    exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic a (ℓ i)) (affine_relation_bifiltration_transfer E len (ρ i))

variable {ℓ : ∀ i, (∀ p, A i p) → ℚ} {a : ℕ} {ρ : ι → ℝ}

theorem integral_amplified_family (h : ∀ i, Integral (ℓ i)) : Integral (weighted_tensor_functional_1 E len ℓ a ρ) :=
  Integral.deriv_eq_sum_of_weighted_sum fun i => ((h i).exists_uniform_valuation_bound_of_is_algebraic a).exists_bounded_integer_kernel_generators integral_affine_transfer

theorem amplified_family_ne_zero [Nonempty Λ] (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    weighted_tensor_functional_1 E len ℓ a ρ ≠ 0 :=
  (tensor_comparison.tensor_comparison_component_sum _ i).exists_residue_specialization.local_factor_congruence (siegel_product_ne_zero (siegel_pow_ne_zero h a) (affine_transfer_ne_zero hE))

theorem abs_amplified_family_le_exp [Nonempty Λ] (z) :
    |(weighted_tensor_functional_1 E len ℓ a ρ z : ℝ)| ≤ Real.exp ((∑ i, exists_quartic_decomposition (ℓ i)) * a) := by
  by_cases hz : weighted_tensor_functional_1 E len ℓ a ρ z = 0
  · rw [hz, Rat.cast_zero, abs_zero]; positivity
  obtain ⟨i, x, rfl⟩ := exists_common_index_of_ne_zero hz
  rw [weighted_tensor_functional_1, dependent_family_evaluation, exists_bounded_integer_kernel_generators, Rat.cast_mul, abs_mul]
  calc _ ≤ exists_quartic_decomposition (exists_uniform_valuation_bound_of_is_algebraic a (ℓ i)) * 1 :=
        mul_le_mul (abs_eval_le_quartic_bound _ _) (abs_transfer_le_one _) (abs_nonneg _) (rational_family_bound_nonneg _)
    _ ≤ _ := (mul_one _).trans_le ((power_complexity_le_exp a _).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => rational_family_bound_nonneg (ℓ j)) (mem_univ i))
        a.cast_nonneg)))

omit [DecidableEq ι] in
theorem card_amplified_index_le {l₀ Γ : ℝ} (hl₀ : 0 < l₀) (hlen : ∀ e ∈ E, l₀ ≤ len e) (hΓ : 0 ≤ Γ)
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ Γ) (p : Λ) :
    Real.log (Fintype.card (Σ i, (Fin a → A i p) × edge_length_data E len (ρ i))) ≤
      Fintype.card ι + ((∑ i, (Fintype.card (A i p) : ℝ)) * a + (Real.log #E + Γ / l₀ + 1)) := by
  have hK : 0 ≤ Real.log #E + Γ / l₀ + 1 := by have := div_nonneg hΓ hl₀.le; positivity
  rcases (Nat.cast_nonneg (α := ℝ)
    (Fintype.card (Σ i, (Fin a → A i p) × edge_length_data E len (ρ i)))).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; positivity
  rw [Real.log_le_iff_le_exp h0, Real.exp_add, Fintype.card_sigma, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (Real.exp ((∑ i, (Fintype.card (A i p) : ℝ)) * a +
    (Real.log #E + Γ / l₀ + 1))) fun i _ => ?_).trans ?_
  · have hG : (Fintype.card (edge_length_data E len (ρ i)) : ℝ) ≤
        Real.exp (Real.log #E + Γ / l₀ + 1) := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (edge_length_data E len (ρ i)))).eq_or_lt
        with h1 | h1
      · rw [← h1]; positivity
      rw [← Real.log_le_iff_le_exp h1]
      refine (log_card_exp_index_le (hρ i).1 hl₀ hlen).trans ?_
      gcongr
      exact (hρ i).2
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    rw [Real.exp_add]
    refine mul_le_mul ((auxiliary_product_pow_le_exp (Nat.cast_nonneg _) a).trans (Real.exp_le_exp.2 ?_)) hG
      (Nat.cast_nonneg _) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j => (Fintype.card (A j p) : ℝ))
      (fun j _ => Nat.cast_nonneg _) (mem_univ i))
      a.cast_nonneg
  · rw [card_univ, nsmul_eq_mul]
    gcongr
    exact valuation_le_of_comap_le_pow _

theorem val_amplified_section_le (F : MonotoneTensorFunctional Λ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (hE : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e)
    (hρ : ∀ i, 0 ≤ ρ i ∧ a * F.val (is_term_eval_section (ℓ i) id) + ρ i ≤ Γ) :
    F.val (is_term_eval_section (weighted_tensor_functional_1 E len ℓ a ρ) id) ≤
      Γ + (L + F.g (id : Λ → Λ) * Real.log #E + F.g (id : Λ → Λ) * Real.log (Fintype.card ι)) := by
  have hg := mul_nonneg (F.g_nonneg_1 (id : Λ → Λ)) (Real.log_natCast_nonneg #E)
  refine (F.evaluation_sum_bound _ id (s := Γ + L + F.g id * Real.log #E) (by linarith)
    fun i => (F.mat_101 _ _ id).trans ?_).trans_eq (by ring)
  rw [F.pow]
  linarith [F.tensor_functional_log_card_bound (hρ i).1 hL hE, (hρ i).2]

theorem val_transfer_le_amplified (f : MonotoneTensorFunctional Λ) (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    a * f.val (is_term_eval_section (ℓ i) id) + f.val (is_term_eval_section (affine_relation_bifiltration_transfer E len (ρ i)) id) ≤
      f.val (is_term_eval_section (weighted_tensor_functional_1 E len ℓ a ρ) id) := by
  rw [← f.pow, ← f.mul _ _ id (siegel_pow_ne_zero h a) (affine_transfer_ne_zero hE)]
  exact f.valuation_le_section (fun i => exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic a (ℓ i)) (affine_relation_bifiltration_transfer E len (ρ i))) id i

theorem exists_uniform_amplification_constant [Nonempty Λ] (F : MonotoneTensorFunctional Λ) (hE : E.Nonempty) (hlen : ∀ e ∈ E, 0 < len e)
    (hF : ∀ e ∈ E, F.d e.1 e.2 ≤ len e) (hℓ : ∀ i, Integral (ℓ i)) {i₀ : ι} (h₀ : ℓ i₀ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : ℕ) (Γ : ℝ), (∀ i, a * F.val (is_term_eval_section (ℓ i) id) ≤ Γ) →
      ∃ (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), Integral b ∧ b ≠ 0 ∧
        ∑ p, Real.log (Fintype.card (Y p)) ≤ c * (Γ + a + 1) ∧
        (∀ z, |(b z : ℝ)| ≤ Real.exp (c * (Γ + a + 1))) ∧
        F.val (is_term_eval_section b id) ≤ Γ + c ∧
        ∀ f : MonotoneTensorFunctional Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ e ∈ E, f.d e.1 e.2 ≤ s * len e) ∧
          ∀ i, ℓ i ≠ 0 → a * f.val (is_term_eval_section (ℓ i) id) + (Γ - a * F.val (is_term_eval_section (ℓ i) id)) * s ≤
            f.val (is_term_eval_section b id) := by
  obtain ⟨e₀, he₀, stable_subspace_of_commuting_span⟩ := E.exists_min_image len hE
  have hl₀ := hlen e₀ he₀
  have hL : 0 ≤ ∑ e ∈ E, len e := sum_nonneg fun e he => (hlen e he).le
  have hg := F.g_nonneg_1 (id : Λ → Λ)
  have hc₀ : 0 ≤ ∑ e ∈ E, len e + F.g (id : Λ → Λ) * Real.log #E +
      F.g (id : Λ → Λ) * Real.log (Fintype.card ι) := by positivity
  have hc₁ : 0 ≤ ∑ i, exists_quartic_decomposition (ℓ i) := sum_nonneg fun i _ => rational_family_bound_nonneg (ℓ i)
  have hc₂ : 0 ≤ ∑ p, ∑ i, (Fintype.card (A i p) : ℝ) := by positivity
  have hc₃ : 0 ≤ Fintype.card Λ / len e₀ := div_nonneg (Nat.cast_nonneg _) hl₀.le
  have hc₄ : 0 ≤ Fintype.card Λ * (Fintype.card ι + Real.log #E + 1 : ℝ) := by positivity
  refine ⟨_, add_nonneg (add_nonneg (add_nonneg (add_nonneg hc₀ hc₁) hc₂) hc₃) hc₄,
    fun a Γ h_loc_25132 => ?_⟩
  have hΓ : 0 ≤ Γ := (mul_nonneg a.cast_nonneg (F.nonneg_of_invariant_approximation _)).trans (h_loc_25132 i₀)
  have hρ : ∀ i, 0 ≤ Γ - a * F.val (is_term_eval_section (ℓ i) id) ∧ Γ - a * F.val (is_term_eval_section (ℓ i) id) ≤ Γ := fun i =>
    ⟨by linarith [h_loc_25132 i], by linarith [mul_nonneg a.cast_nonneg (F.nonneg_of_invariant_approximation (is_term_eval_section (ℓ i) id))]⟩
  have ha := a.cast_nonneg (α := ℝ)
  refine ⟨_, fun _ => inferInstance, weighted_tensor_functional_1 E len ℓ a fun i => Γ - a * F.val (is_term_eval_section (ℓ i) id),
    integral_amplified_family hℓ, amplified_family_ne_zero hE h₀, ?_, fun z => (abs_amplified_family_le_exp z).trans ?_, ?_,
    fun f => ?_⟩
  · refine (sum_le_sum fun p _ => card_amplified_index_le hl₀ (fun e he => stable_subspace_of_commuting_span e he) hΓ hρ p).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    rw [mul_add, mul_add, ← mul_div_assoc, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    nlinarith
  · exact Real.exp_le_exp.2 (by nlinarith)
  · refine (val_amplified_section_le F hL hΓ (fun e he =>
      ⟨hlen e he, single_le_sum (fun e he => (hlen e he).le) he, hF e he⟩)
      fun i => ⟨(hρ i).1, by linarith⟩).trans ?_
    linarith
  · obtain ⟨s, hs, hd, wed_100⟩ := f.exists_period_endomorphism hlen
    exact ⟨s, hs, hd, fun i hi => by
      linarith [wed_100 _ (hρ i).1,
        val_transfer_le_amplified (len := len) (a := a) (ρ := fun i => Γ - a * F.val (is_term_eval_section (ℓ i) id)) f hE hi]⟩

end Liouville

end Ari_102
