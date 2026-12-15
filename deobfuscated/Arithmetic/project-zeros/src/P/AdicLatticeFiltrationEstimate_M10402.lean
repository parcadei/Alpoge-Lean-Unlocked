import Mathlib
import P.LatticeNormAntitone_M16619

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private theorem galois_lattice_approximation (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ exists_kernel_vector_or_bounded_multiplier K M v α i → y ∈ exists_kernel_vector_or_bounded_multiplier K M v α j →
      x * y ∈ exists_kernel_vector_or_bounded_multiplier K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (a : Gal(M/K) → (v.adicCompletion K ⊗[K] M))
    (ha : ∀ τ, a τ ∈ exists_kernel_vector_or_bounded_multiplier K M v α i) (s : Finset Gal(M/K)) :
    (∏ τ ∈ s, (1 + a τ)) - (1 + ∑ τ ∈ s, a τ) ∈ exists_kernel_vector_or_bounded_multiplier K M v α (2 * i - c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert τ s hτ ih =>
    rw [Finset.prod_insert hτ, Finset.sum_insert hτ]
    have hS : (∑ σ ∈ s, a σ) ∈ exists_kernel_vector_or_bounded_multiplier K M v α i := AddSubgroup.sum_mem _ (fun σ _ => ha σ)
    have key : (1 + a τ) * (∏ σ ∈ s, (1 + a σ)) - (1 + (a τ + ∑ σ ∈ s, a σ)) =
        ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) + a τ * (∑ σ ∈ s, a σ) +
          a τ * ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) := by ring
    rw [key]
    refine add_mem (add_mem ih ?_) ?_
    · have h1 := hmul i i _ _ (ha τ) hS
      rw [show (2 : ℤ) * i - c = i + i - c by ring]
      exact h1
    · have h2 := hmul i (2 * i - c) _ _ (ha τ) ih
      exact lattice_norm_antitone α (by omega) h2

theorem adic_lattice_filtration_estimate (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ exists_kernel_vector_or_bounded_multiplier K M v α i → y ∈ exists_kernel_vector_or_bounded_multiplier K M v α j →
      x * y ∈ exists_kernel_vector_or_bounded_multiplier K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ exists_kernel_vector_or_bounded_multiplier K M v α i) :
    isi_100 K M (v.adicCompletion K) (1 + x) - (1 + ∑ τ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) τ x) ∈
      exists_kernel_vector_or_bounded_multiplier K M v α (i + 1) := by
  have h := galois_lattice_approximation α c hmul i hi (fun τ => arithmeticAction_1 K M (v.adicCompletion K) τ x)
    (fun τ => arithmetic_action_mem_lattice α τ i x hx) Finset.univ
  have hn : isi_100 K M (v.adicCompletion K) (1 + x) =
      ∏ τ : Gal(M/K), (1 + arithmeticAction_1 K M (v.adicCompletion K) τ x) := by
    simp only [isi_100, map_add, map_one]
  rw [hn]
  exact lattice_norm_antitone α (by omega) h

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
