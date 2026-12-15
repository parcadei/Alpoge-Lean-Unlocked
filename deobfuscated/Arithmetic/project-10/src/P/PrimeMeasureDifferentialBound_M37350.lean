module
public import P.ConjugateOffDiagonalDivisibility_M21722
public import P.SlashPrimeMatrixInvariant_M06415
public import P.SumSlashScalingTranslationEqZero_M17117
public import P.FirstCoeffZeroOfSlashPeriodicity_M79350

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem prime_measure_differential_bound : continuous_map_condition_2 := by
  intro h_loc_8922 h_loc_9444 M p f a hp hf harnack_imaginary_part hap
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨N, rfl⟩ : p ∣ M := h_loc_9444 M p f a 0 hp hf harnack_imaginary_part (by simpa using hap)
  by_cases h_loc_6042 : p ∣ N
  · obtain ⟨K, rfl⟩ := h_loc_6042
    exact ⟨K, by ring⟩
  exfalso
  obtain ⟨y, x, hxy⟩ : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr h_loc_6042)
  let β : SL(2, ℤ) := ⟨!![1, x; -(N : ℤ), p * y], by simp [Matrix.det_fin_two]; linarith⟩
  have h_ne_zero_1056 : β 0 0 = 1 := rfl
  have h_le_1699 : β 1 0 = -N := rfl
  have h_loc_18879 : (p : ℤ) ∣ β 1 1 := ⟨y, rfl⟩
  have h_le_5552 : (N : ℤ) ∣ β 1 0 := ⟨-1, by rw [h_le_1699]; ring⟩
  set h : ℍ → ℂ := ⇑f ∣[(2 : ℤ)] level_matrix p with hh
  set g : ℍ → ℂ := h ∣[(2 : ℤ)] β⁻¹ with hg
  have h_loc_12530 : ∀ γ ∈ Gamma0 (p * N), (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] γ = ⇑f := fun γ hγ =>
    SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have h_le_4874 : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := conjugate_off_diagonal_divisibility β h_le_5552 h_loc_18879 hγ
    have e : g ∣[(2 : ℤ)] γ = (h ∣[(2 : ℤ)] (β⁻¹ * γ * β)) ∣[(2 : ℤ)] β⁻¹ := by
      simp only [hg, ← SlashAction.slash_mul]
      group
    rw [e, hh, slash_prime_matrix_invariant _ h_loc_12530 h1 h2]
  have hsum : ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = 0 := by
    simp only [hg, ← SlashAction.slash_mul, inv_mul_cancel_left]
    exact sum_slash_scaling_translation_eq_zero hp f a hf hap
  have h_loc_6071 := h_loc_8922 N p g β hp h_ne_zero_1056 h_le_1699 h_loc_18879 h_le_4874
  simp only [hsum, add_zero] at h_loc_6071
  have h_lt_389 : g ∣[(2 : ℤ)] β = h := by
    rw [hg, ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one]
  have h_mem_1065 : β ∈ Gamma0 N := by
    rw [Gamma0_mem, h_le_1699]
    simp
  have h_loc_11827 : ModularGroup.T ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  have hT : h ∣[(2 : ℤ)] ModularGroup.T = h := by
    calc h ∣[(2 : ℤ)] ModularGroup.T = g ∣[(2 : ℤ)] (β * ModularGroup.T) := by
          rw [← h_lt_389, SlashAction.slash_mul]
      _ = g := h_loc_6071 _ (Subgroup.mul_mem _ h_mem_1065 h_loc_11827)
      _ = h := by rw [← h_lt_389, h_loc_6071 _ h_mem_1065]
  exact harnack_imaginary_part (first_coeff_zero_of_slash_periodicity hp f a hf hT)

end Corollaries_1
