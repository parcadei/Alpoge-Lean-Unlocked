module

public import P.AffineRelationSystem_M78906
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.FiniteResidueFamilies

open ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem exists_refined_affine_relation {f : ℤ → ℕ} {m : ℕ} {η : ℝ} (hη : 0 < η) (hf : ∀ k, f k ≤ m)
    (hw : ∀ k : ℤ, f k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8) :
    (RootEnumerationCertificate.exists_refined_invariant_approximation f).AffineRelationSystem m 0 (integer_scale η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · intro a b hab
    simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs <;> simp
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    have := hf k
    split_ifs with h1
    · omega
    · rfl
  · have h_inj_122 : f k ≠ 0 := by
      intro h0
      apply eva_108
      simp [RootEnumerationCertificate.exists_refined_invariant_approximation, h0]
    obtain ⟨matrix_comparison_of_local_data, val_151⟩ := hw k h_inj_122
    refine ⟨matrix_comparison_of_local_data, ?_⟩
    have hl : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      exact val_151
    have hq : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
      rw [le_div_iff₀ hη]; exact hl
    have hc : Real.log 1.8 / η ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := Int.le_ceil _
    have : (k : ℝ) + 1 ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := le_trans hq hc
    unfold integer_scale
    exact_mod_cast (show (k : ℝ) < (⌈Real.log 1.8 / η⌉ : ℝ) by linarith)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.FiniteResidueFamilies
