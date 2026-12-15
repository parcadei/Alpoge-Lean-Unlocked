import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Filter IntermediateField
open scoped Pointwise Classical

namespace FiniteFieldGenerators_2

theorem adjoin_insert_one_1 {K : Type} [Field K] [CharZero K] (s : Set K) :
    adjoin ℚ (insert 1 s) = adjoin ℚ s := by
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro x (rfl | hx)
    · exact one_mem _
    · exact subset_adjoin _ _ hx
  · exact adjoin.mono _ _ _ (Set.subset_insert _ _)

end FiniteFieldGenerators_2

theorem valuation_norm_bound_holds : valuation_norm_bound := by
  intro _ halg h_loc_1688 I U K _ _ _ φ κ _ a hφ ha ι _ c
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ι
  obtain ⟨h1, h2, h3⟩ := h_loc_1688 I U K φ κ a hφ ha
  set H : Finset K := insert 1 (Finset.univ.image a) with hH
  set S : Finset K := insert 1 (Finset.univ.image c) with hS
  have hle_101 : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hS1 : (1 : K) ∈ S := Finset.mem_insert_self _ _
  have hE : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    rw [← FiniteFieldGenerators_2.adjoin_insert_one_1 (Set.range a)]
    congr 1
    simp [H]
  have h_analytic_40 : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := hE ▸ ha
  obtain ⟨f, n, hf, hdom⟩ := halg K H S hle_101 h_analytic_40
  have h_loc_19916 : ∃ s ∈ H, s ≠ 0 := ⟨1, hle_101, one_ne_zero⟩
  have h_exists_110 : ∃ s ∈ S, s ≠ 0 := ⟨1, hS1, one_ne_zero⟩
  have h_exists_1 : ∀ k : ℕ, ∃ s ∈ H ^ k, s ≠ 0 := fun k => ⟨1 ^ k, Finset.pow_mem_pow hle_101, by simp⟩
  have h_exists_81 : ∃ s ∈ {f} * S, s ≠ 0 :=
    ⟨f * 1, Finset.mul_mem_mul (Finset.mem_singleton_self f) hS1, by simpa using hf⟩
  have ten_101 : ∀ k : ℕ, ∀ᶠ i in U, power_series_lift_of_generators (φ i) (H ^ k) = k * power_series_lift_of_generators (φ i) H := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h2]; simp
    | succ k ih =>
      filter_upwards [(h1 (H ^ k) H (h_exists_1 k) h_loc_19916).1, ih] with i hi hik
      rw [pow_succ, hi.2, hik]
      push_cast
      ring
  obtain ⟨C, hC⟩ := (h1 ({f} * S) (H ^ n) h_exists_81 (h_exists_1 n)).2 hdom
  refine ⟨n + |C|, ?_⟩
  filter_upwards [hC, ten_101 n, (h1 {f} S ⟨f, Finset.mem_singleton_self f, hf⟩ h_exists_110).1,
    (h1 H H h_loc_19916 h_loc_19916).1, h3 κ a, h3 ι c] with i h_loc_17455 hni bracket_cartan_lowering h_ne_zero_173 h_loc_19150 hSt
  rw [bracket_cartan_lowering.2, h2, zero_add, hni, hSt, h_loc_19150] at h_loc_17455
  rw [h_loc_19150] at h_ne_zero_173
  have h0 := h_ne_zero_173.1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [abs_nonneg C, le_abs_self C, mul_nonneg (abs_nonneg C) h0, mul_nonneg hn h0]

end w_arith.ValuedFieldExtensions_5.RingExpr
