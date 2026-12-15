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

theorem lattice_embedding_trace_bound (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ exists_kernel_vector_or_bounded_multiplier K M v α i)
    (trace_bound_of_entry_bounds : ∑ τ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) τ x ∈ exists_kernel_vector_or_bounded_multiplier K M v α (i + 1)) :
    ∃ y ∈ exists_kernel_vector_or_bounded_multiplier K M v α i, x - (y - arithmeticAction_1 K M (v.adicCompletion K) σ y) ∈ exists_kernel_vector_or_bounded_multiplier K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, h_loc_3002⟩ := exists_galois_tensor_basis (v := v) α hα
  have hact : ∀ ρ τ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, arithmetic_action_on_smul, AlgEquiv.mul_apply]
  have hxi : ∀ τ, Valued.v (B.repr x τ) ≤ int_valuation_value i := (h_loc_3002 i x).1 hx
  set S : v.adicCompletion K := ∑ τ, B.repr x τ with hS
  have hsum : ∑ ρ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) ρ x = S • ∑ μ, B μ := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [map_sum, map_smul, hact]
    rw [Finset.sum_comm, hS, Finset.sum_smul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  have h_loc_24510 : Valued.v S ≤ int_valuation_value (i + 1) := by
    have h1 := (h_loc_3002 (i + 1) _).1 trace_bound_of_entry_bounds 1
    rw [hsum] at h1
    simpa [Finsupp.single_apply] using h1
  have hk : ∀ τ : Gal(M/K), ∃ k : ℕ, σ ^ k = τ := fun τ =>
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hσ τ))
  choose k hk using hk
  set Y := ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) with h_loc_21456
  have hY : arithmeticAction_1 K M (v.adicCompletion K) σ Y =
      ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) := by
    simp only [h_loc_21456, map_sum, map_smul, hact, pow_succ']
  have exists_square_parameter_configuration : ∀ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) -
      ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) =
      B.repr x τ • B 1 - B.repr x τ • B τ := by
    intro τ
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j => B.repr x τ • B (σ ^ j)),
      pow_zero, hk τ]
  have key : x - (-Y - arithmeticAction_1 K M (v.adicCompletion K) σ (-Y)) = S • B 1 := by
    rw [map_neg, hY]
    calc x - (-Y - -∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)))
        = x + (Y - ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1))) := by abel
      _ = x + ∑ τ, (B.repr x τ • B 1 - B.repr x τ • B τ) := by
        rw [h_loc_21456, ← Finset.sum_sub_distrib]
        simp only [exists_square_parameter_configuration]
      _ = S • B 1 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hS, B.sum_repr]
        abel
  refine ⟨-Y, ?_, ?_⟩
  · refine neg_mem (sum_mem fun τ _ => sum_mem fun j _ => ?_)
    apply AddSubgroup.subset_closure
    refine ⟨B.repr x τ, σ ^ j, hxi τ, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · rw [key]
    apply AddSubgroup.subset_closure
    refine ⟨S, 1, h_loc_24510, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
