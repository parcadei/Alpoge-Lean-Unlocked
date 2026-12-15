import Mathlib
import P.LatticeNormAntitone_M16619
import P.ExistsLatticeLimit_M61628

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private lemma adic_tensor_valuation_bound (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ exists_kernel_vector_or_bounded_multiplier K M v α i → y ∈ exists_kernel_vector_or_bounded_multiplier K M v α j →
      x * y ∈ exists_kernel_vector_or_bounded_multiplier K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ exists_kernel_vector_or_bounded_multiplier K M v α j) :
    ∀ n : ℕ, (-x) ^ (n + 1) ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + n) := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h1 := hmul _ _ _ _ ih ((exists_kernel_vector_or_bounded_multiplier K M v α j).neg_mem hx)
    rw [pow_succ]
    refine lattice_norm_antitone (K := K) (M := M) (v := v) α ?_ h1
    push_cast
    omega

private lemma lattice_filtration_mul_bound (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ exists_kernel_vector_or_bounded_multiplier K M v α i → y ∈ exists_kernel_vector_or_bounded_multiplier K M v α j →
      x * y ∈ exists_kernel_vector_or_bounded_multiplier K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ exists_kernel_vector_or_bounded_multiplier K M v α j) :
    ∃ s : (v.adicCompletion K ⊗[K] M), (1 + x) * s = 1 ∧ s - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α j := by
  have hp := adic_tensor_valuation_bound α c hmul j hj x hx
  have hdiff : ∀ r : ℕ, (∑ i ∈ Finset.range (r + 1 + 1), (-x) ^ i) -
      (∑ i ∈ Finset.range (r + 1), (-x) ^ i) ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r) := by
    intro r
    rw [Finset.sum_range_succ _ (r + 1)]
    simpa using hp r
  obtain ⟨s, hs⟩ := exists_lattice_limit α hα j (fun r => ∑ i ∈ Finset.range (r + 1), (-x) ^ i) hdiff
  refine ⟨s, ?_, ?_⟩
  · have key : ∀ r : ℕ, (1 + x) * s - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r) := by
      intro r
      have hsr := hs r
      have h_loc_24468 := mul_neg_geom_sum (-x) (r + 1)
      rw [sub_neg_eq_add] at h_loc_24468
      have hsplit : (1 + x) * s - 1 =
          ((s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i) +
            x * (s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i)) + -((-x) ^ (r + 1)) := by
        have e : (1 + x) * s - 1 = (1 + x) * (s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i) +
            ((1 + x) * ∑ i ∈ Finset.range (r + 1), (-x) ^ i - 1) := by ring
        rw [e, h_loc_24468]
        ring
      rw [hsplit]
      refine add_mem (add_mem hsr ?_) ((exists_kernel_vector_or_bounded_multiplier K M v α (j + r)).neg_mem (hp r))
      have h2 := hmul _ _ _ _ hx hsr
      refine lattice_norm_antitone (K := K) (M := M) (v := v) α ?_ h2
      omega
    have h0 : (1 + x) * s - 1 = 0 := by
      refine eq_zero_of_mem_all_adic_lattices α hα _ ?_
      intro k
      refine lattice_norm_antitone (K := K) (M := M) (v := v) α ?_ (key (k - j).toNat)
      omega
    exact sub_eq_zero.mp h0
  · simpa using hs 0

theorem lattice_embedding_product_bound (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ exists_kernel_vector_or_bounded_multiplier K M v α i → y ∈ exists_kernel_vector_or_bounded_multiplier K M v α j →
      x * y ∈ exists_kernel_vector_or_bounded_multiplier K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (u : (v.adicCompletion K ⊗[K] M)ˣ) :
    u ∈ adic_unit_subgroup K M v α j ↔ (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α j := by
  let H : Subgroup (v.adicCompletion K ⊗[K] M)ˣ :=
    { carrier := {u | (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α j}
      mul_mem' := by
        intro a b ha hb
        change ((a : (v.adicCompletion K ⊗[K] M)) - 1) ∈ exists_kernel_vector_or_bounded_multiplier K M v α j at ha
        change ((b : (v.adicCompletion K ⊗[K] M)) - 1) ∈ exists_kernel_vector_or_bounded_multiplier K M v α j at hb
        change (((a * b : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          exists_kernel_vector_or_bounded_multiplier K M v α j
        have h := hmul _ _ _ _ ha hb
        have e : (((a * b : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) =
            ((a : (v.adicCompletion K ⊗[K] M)) - 1) * ((b : (v.adicCompletion K ⊗[K] M)) - 1) +
              ((a : (v.adicCompletion K ⊗[K] M)) - 1) + ((b : (v.adicCompletion K ⊗[K] M)) - 1) := by
          rw [Units.val_mul]
          ring
        rw [e]
        refine add_mem (add_mem (lattice_norm_antitone (K := K) (M := M) (v := v) α ?_ h) ha) hb
        omega
      one_mem' := by
        change (((1 : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          exists_kernel_vector_or_bounded_multiplier K M v α j
        simp
      inv_mem' := by
        intro w hw
        change ((w : (v.adicCompletion K ⊗[K] M)) - 1) ∈ exists_kernel_vector_or_bounded_multiplier K M v α j at hw
        change (((w⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          exists_kernel_vector_or_bounded_multiplier K M v α j
        obtain ⟨s, hs, hs1⟩ := lattice_filtration_mul_bound α hα c hmul j hj _ hw
        have finite_family_of_valuation_bound : (w : (v.adicCompletion K ⊗[K] M)) * s = 1 := by simpa using hs
        rw [Units.inv_eq_of_mul_eq_one_right finite_family_of_valuation_bound]
        exact hs1 }
  constructor
  · intro h
    have hle : adic_unit_subgroup K M v α j ≤ H := (Subgroup.closure_le H).mpr (fun w hw => hw)
    exact hle h
  · intro h
    exact Subgroup.subset_closure h

theorem lattice_filtration_convergence (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ exists_kernel_vector_or_bounded_multiplier K M v α i → y ∈ exists_kernel_vector_or_bounded_multiplier K M v α j →
      x * y ∈ exists_kernel_vector_or_bounded_multiplier K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ exists_kernel_vector_or_bounded_multiplier K M v α j) : IsUnit (1 + x) := by
  obtain ⟨s, hs, -⟩ := lattice_filtration_mul_bound α hα c hmul j hj x hx
  exact ⟨⟨1 + x, s, hs, by rw [mul_comm]; exact hs⟩, rfl⟩

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
