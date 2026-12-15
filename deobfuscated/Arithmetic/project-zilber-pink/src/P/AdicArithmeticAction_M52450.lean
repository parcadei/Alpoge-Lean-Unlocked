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

theorem adic_arithmetic_action (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ exists_kernel_vector_or_bounded_multiplier K M v α i) (h_loc_12867 : arithmeticAction_1 K M (v.adicCompletion K) σ x - x ∈ exists_kernel_vector_or_bounded_multiplier K M v α (i + 1)) :
    ∃ y ∈ exists_kernel_vector_or_bounded_multiplier K M v α i, x - ∑ τ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) τ y ∈ exists_kernel_vector_or_bounded_multiplier K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, h_loc_3002⟩ := exists_galois_tensor_basis (v := v) α hα
  set c := B.repr x with hc
  have h_loc_6436 : ∀ ρ τ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, arithmetic_action_on_smul, AlgEquiv.mul_apply]
  have hact : arithmeticAction_1 K M (v.adicCompletion K) σ x = ∑ ρ : Gal(M/K), c (σ⁻¹ * ρ) • B ρ := by
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun ρ => c (σ⁻¹ * ρ) • B ρ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, h_loc_6436]
    simp [Equiv.coe_mulLeft, inv_mul_cancel_left, hc]
  have h_loc_10914 : ∀ ρ : Gal(M/K), B.repr (arithmeticAction_1 K M (v.adicCompletion K) σ x) (σ * ρ) = c ρ := by
    intro ρ
    rw [hact, B.repr_sum_self]
    simp
  have h1 : ∀ ρ : Gal(M/K), Valued.v (c ρ - c (σ * ρ)) ≤ int_valuation_value (i + 1) := by
    intro ρ
    have := (h_loc_3002 (i + 1) _).1 h_loc_12867 (σ * ρ)
    rw [map_sub, Finsupp.sub_apply, h_loc_10914] at this
    exact this
  have ten_101 : ∀ k : ℕ, Valued.v (c (σ ^ k) - c 1) ≤ int_valuation_value (i + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : c (σ ^ (k + 1)) - c 1 = -(c (σ ^ k) - c (σ * σ ^ k)) + (c (σ ^ k) - c 1) := by
        rw [pow_succ']; ring
      rw [e1]
      refine Valuation.map_add_le _ ?_ ih
      rw [Valuation.map_neg]
      exact h1 _
  have szp_100 : ∀ τ : Gal(M/K), Valued.v (c τ - c 1) ≤ int_valuation_value (i + 1) := by
    intro τ
    have hτ : τ ∈ Submonoid.powers σ := (mem_powers_iff_mem_zpowers).2 (hσ τ)
    obtain ⟨k, rfl⟩ := hτ
    exact ten_101 k
  have hsum : ∑ τ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) τ (c 1 • B 1) =
      ∑ τ : Gal(M/K), (fun _ => c 1) τ • B τ := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, h_loc_6436, mul_one]
  refine ⟨c 1 • B 1, ?_, ?_⟩
  · rw [h_loc_3002]
    intro τ
    rw [map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact (h_loc_3002 i x).1 hx 1
    · simp
  · rw [hsum, h_loc_3002]
    intro τ
    rw [map_sub, Finsupp.sub_apply, B.repr_sum_self]
    exact szp_100 τ

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
