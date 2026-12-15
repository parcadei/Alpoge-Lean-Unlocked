module
public import P.SpecializationScale_M92761

@[expose] public section

noncomputable section
namespace com_125.ValuativeRankOneBounds

open com_125.RealMeasure_1

theorem auxiliary_parameters_succ_2 (γ e : ℝ) (N : ℕ) : exists_uniform_auxiliary_parameters γ e (N + 1) = exists_aeval_compatible_specialization γ e (exists_uniform_auxiliary_parameters γ e N) :=
  Function.iterate_succ_apply' (exists_aeval_compatible_specialization γ e) N 0

theorem auxiliary_parameters_zero (γ e : ℝ) : exists_uniform_auxiliary_parameters γ e 0 = 0 := rfl

theorem uniform_auxiliary_parameter_nonneg (γ e : ℝ) (N : ℕ) : 0 ≤ exists_uniform_auxiliary_parameters γ e N := by
  cases N with
  | zero => rw [auxiliary_parameters_zero]
  | succ N => rw [auxiliary_parameters_succ_2]; exact threshold_nonneg _ _ _

theorem monotone_auxiliary_parameter (e : ℝ) (N : ℕ) : Monotone fun γ : ℝ => exists_uniform_auxiliary_parameters γ e N := by
  intro γ γ' h
  dsimp only
  induction N with
  | zero => rw [auxiliary_parameters_zero, auxiliary_parameters_zero]
  | succ N ih => rw [auxiliary_parameters_succ_2, auxiliary_parameters_succ_2]; exact specialization_mono h ih

theorem auxiliary_parameters_eq_zero {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : exists_uniform_auxiliary_parameters γ e N = 0 := by
  have hm : max (-e) 0 = 0 := max_eq_right (by linarith)
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [auxiliary_parameters_succ_2, ih]
    funext i
    simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound, weighted_sequence_term, Pi.zero_apply, max_eq_right hγ]
    split_ifs <;> simp [hm]

theorem auxiliary_parameters_smul {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (N : ℕ) : exists_uniform_auxiliary_parameters (τ * γ) (τ * e) N = τ • exists_uniform_auxiliary_parameters γ e N := by
  induction N with
  | zero => rw [auxiliary_parameters_zero, auxiliary_parameters_zero, smul_zero]
  | succ N ih => rw [auxiliary_parameters_succ_2, auxiliary_parameters_succ_2, ih, specialization_scale hτ]

theorem uniform_parameter_step_bound (γ e : ℝ) (N i : ℕ) :
    0 ≤ exists_uniform_auxiliary_parameters γ e N i - exists_uniform_auxiliary_parameters γ e N (i + 1) ∧ exists_uniform_auxiliary_parameters γ e N i - exists_uniform_auxiliary_parameters γ e N (i + 1) ≤ max γ 0 := by
  induction N generalizing i with
  | zero => rw [auxiliary_parameters_zero]; exact ⟨by simp, by simp⟩
  | succ N ih => rw [auxiliary_parameters_succ_2]; exact specialization_step_bound ih i

theorem antitone_auxiliary_index (γ e : ℝ) (N : ℕ) : Antitone (exists_uniform_auxiliary_parameters γ e N) :=
  antitone_nat_of_succ_le fun i => by linarith [(uniform_parameter_step_bound γ e N i).1]

theorem auxiliary_parameters_continuous (e : ℝ) (N i : ℕ) : Continuous fun γ : ℝ => exists_uniform_auxiliary_parameters γ e N i := by
  induction N generalizing i with
  | zero => simp only [auxiliary_parameters_zero, Pi.zero_apply]; exact continuous_const
  | succ N ih =>
    simp only [auxiliary_parameters_succ_2, exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound, weighted_sequence_term]
    rcases i with _ | i
    · have h0 := ih 0
      have h1 := ih (0 + 1)
      simp only [↓reduceIte]
      fun_prop
    · have h0 := ih i
      have h1 := ih (i + 1)
      have h2 := ih (i + 1 + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      fun_prop

end com_125.ValuativeRankOneBounds
