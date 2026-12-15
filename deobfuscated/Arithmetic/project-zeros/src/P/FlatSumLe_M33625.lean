module

public import P.GaloisCountingBounds_M46463

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace ExtendedRiemannHypothesis_1.GaloisExtension_3

open ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {E : BlowupSequenceOpenCover L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

theorem flat_zero_of_empty_slice (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : E.real_slice j = ∅) :
    E.flat a₀ (S k) τ j = 0 := by
  simp [BlowupSequenceOpenCover.flat, hj]

theorem flat_le_log_profile (h : GaloisCountingBounds E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ E.real_slice j) : (E.flat a₀ (S k) τ j : ℝ) ≤ S k τ (Real.log (a₀ / μ)) := by
  have hb : BddBelow ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.real_slice j) :=
    ⟨0, by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _⟩
  have h0 : 0 ≤ sInf ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.real_slice j) :=
    Real.sInf_nonneg (by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _)
  exact (Nat.floor_le h0).trans (csInf_le hb ⟨μ, hμ, rfl⟩)

theorem flat_weight_le (h : GaloisCountingBounds E a₀ S n J) {M : ℝ} (first_period_eq : 0 ≤ M)
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.preserves_product_and_polynomial + 1), ∑ k, S k (E.DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : (E.flat a₀ (S k) τ j : ℝ) ≤ M := by
  rcases (E.real_slice j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · rw [flat_zero_of_empty_slice k τ j hj]
    simpa using first_period_eq
  · refine (flat_le_log_profile h k τ j hμ).trans ?_
    have hnn : ∀ (i : ℕ) (k' : κ), 0 ≤ S k' (E.DifferentialGeneratingSystem ^ i * τ) (Real.log (a₀ / μ) + i * Real.log E.P) :=
      fun i k' => h.nonneg _ _ _
    have h1 : S k τ (Real.log (a₀ / μ)) ≤
        ∑ k', S k' (E.DifferentialGeneratingSystem ^ (0 : ℕ) * τ) (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P) := by
      have := Finset.single_le_sum (f := fun k' => S k' (E.DifferentialGeneratingSystem ^ (0 : ℕ) * τ)
        (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P)) (fun k' _ => hnn 0 k') (Finset.mem_univ k)
      simpa using this
    have h2 := Finset.single_le_sum (f := fun i : ℕ => ∑ k', S k' (E.DifferentialGeneratingSystem ^ i * τ)
      (Real.log (a₀ / μ) + (i : ℝ) * Real.log E.P))
      (fun i _ => Finset.sum_nonneg fun k' _ => hnn i k') (Finset.mem_range.2 (Nat.succ_pos E.preserves_product_and_polynomial))
    exact h1.trans (h2.trans (hM τ _))

theorem flat_eq_zero_of_disjoint (h : GaloisCountingBounds E a₀ S n J) {k k' : κ} (hk : k ≠ k') (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : E.flat a₀ (S k) τ j ≠ 0) : E.flat a₀ (S k') τ j = 0 := by
  by_contra hf'
  rcases (E.real_slice j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · exact hf (flat_zero_of_empty_slice k τ j hj)
  · have h1 : (1 : ℝ) ≤ S k τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf) (flat_le_log_profile h k τ j hμ)
    have h_loc_21736 : (1 : ℝ) ≤ S k' τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf') (flat_le_log_profile h k' τ j hμ)
    rcases h.disjoint_span_image_1 k k' τ (Real.log (a₀ / μ)) hk with h0 | h0 <;> linarith

open Classical in
theorem flat_sum_le (h : GaloisCountingBounds E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.preserves_product_and_polynomial + 1), ∑ k, S k (E.DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (V : (L ≃ₐ[ℚ] L) × ℕ) : (E.conjugate_index_1 (fun τ j => ∑ k, E.flat a₀ (S k) τ j) V : ℝ) ≤ M := by
  have := BlowupSequenceOpenCover.sum_filtered_fibers_reindex h hM V
  unfold BlowupSequenceOpenCover.conjugate_index_1
  push_cast
  rw [Finset.sum_comm]
  exact this

theorem sum_filter_eq_sum_fiber {ι : Type} [DecidableEq ι] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (b : ι) {M : Type*} [AddCommMonoid M]
    (g : κ → M) : ∑ k ∈ Finset.univ.filter (fun k => eval_sum_elim_eq_algebra_map_mul k = b), g k = ∑ k : {k // eval_sum_elim_eq_algebra_map_mul k = b}, g k.1 :=
  Finset.sum_subtype _ (by simp) g

end ExtendedRiemannHypothesis_1.GaloisExtension_3
