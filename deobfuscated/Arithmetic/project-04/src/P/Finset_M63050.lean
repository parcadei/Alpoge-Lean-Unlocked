module
public import P.FourierExpansionShift_M57610
public import P.FgAdjoinAndIsTranscendenceBasis_M91553

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane

variable {N : ℕ} {I J K : AddSubgroup ℂ} {f g : ℍ → ℂ}

theorem modular_function_condition.mul (hN : 0 < N) (hIJ : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K) (hf : modular_function_condition N I f)
    (hg : modular_function_condition N J g) : modular_function_condition N K fun τ => f τ * g τ := by
  obtain ⟨A, β, hβ, hfd, pairing_sub_left⟩ := hf
  obtain ⟨B, γ, hγ, hgd, hgs⟩ := hg
  refine ⟨A + B,
    fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2,
    fun n => K.sum_mem fun kl _ => hIJ _ (hβ _) _ (hγ _), hfd.mul hgd, fun τ => ?_⟩
  have hsa := fourier_expansion_condition.summable_norm_q_expansion hN ⟨hfd, pairing_sub_left⟩ τ
  have qua_113 := fourier_expansion_condition.summable_norm_q_expansion hN ⟨hgd, hgs⟩ τ
  set q := Function.Periodic.qParam N τ
  have key :
      (fun n => (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2) * q ^ n) =
        fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
          β kl.1 * q ^ kl.1 * (γ kl.2 * q ^ kl.2) := by
    funext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl exists_compatible_local_transform => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_local_transform
    rw [← exists_compatible_local_transform, pow_add]
    ring
  rw [key]
  convert (summable_norm_sum_mul_antidiagonal_of_summable_norm hsa qua_113).of_norm.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa qua_113, (pairing_sub_left τ).tsum_eq,
    (hgs τ).tsum_eq, pow_add]
  ring


theorem modular_function_condition.pow (hN : 0 < N) {S : Subring ℂ} (hf : modular_function_condition N S.toAddSubgroup f) (n : ℕ) :
    modular_function_condition N S.toAddSubgroup fun τ => f τ ^ n := by
  induction n with
  | zero => simpa using modular_function_condition.const (N := N) (I := S.toAddSubgroup) (c := 1) S.one_mem
  | succ n ih =>
    simp only [pow_succ]
    exact modular_function_condition.mul hN (fun x hx y hy => S.mul_mem hx hy) ih hf

end Corollaries_1
