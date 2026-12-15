import P.LocalMatrixCriteria_M63273

set_option autoImplicit false
open Module

namespace ProjectiveVarieties_1.K

theorem submodule_group_condition_1 : absolute_value_valuation_condition := by
  intro E V _ _ _ _ δ norm_sq_mul_pow_le_sum_of_squares cont_diff_at_smul_fderiv_apply
  classical
  obtain ⟨M, hM⟩ : ∃ M, IsLUB (Set.range δ) M := Real.exists_isLUB ⟨_, ⊥, rfl⟩ norm_sq_mul_pow_le_sum_of_squares
  have le : ∀ U, δ U ≤ M := fun U => hM.1 ⟨U, rfl⟩
  let P : ℕ → Prop := fun s => ∀ ε > 0, ∃ U : Submodule E V, s ≤ finrank E U ∧ M < δ U + ε
  have P0 : P 0 := fun ε e0 => by
    obtain ⟨_, ⟨U, rfl⟩, h, -⟩ := hM.exists_between (sub_lt_self M e0)
    exact ⟨U, Nat.zero_le _, by linarith⟩
  have Ps : P (Nat.findGreatest P (finrank E V)) := Nat.findGreatest_spec (Nat.zero_le _) P0
  have ModularBranchData : ¬ P (Nat.findGreatest P (finrank E V) + 1) := fun h => by
    obtain ⟨U, a, -⟩ := h 1 one_pos
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (a.trans U.finrank_le) h
  generalize Nat.findGreatest P (finrank E V) = s at Ps ModularBranchData
  simp only [P, not_forall, not_exists, not_and, not_lt] at ModularBranchData
  obtain ⟨ε, e0, field_tower_derivation_property_of_uniformity⟩ := ModularBranchData
  obtain ⟨N, finite_sequence_average, hN⟩ := Ps (ε / 3) (by positivity)
  have out : ∀ U, ¬ U ≤ N → δ U + δ N + ε ≤ M + M := fun U h => by
    have := field_tower_derivation_property_of_uniformity (U ⊔ N) (finite_sequence_average.trans_lt (Submodule.finrank_lt_finrank_of_lt (right_lt_sup.2 h)))
    linarith [cont_diff_at_smul_fderiv_apply U N, le (U ⊓ N)]
  have top : M ≤ δ N := le_of_forall_pos_lt_add fun η h0 => by
    obtain ⟨U, sU, hU⟩ := Ps (min η (ε / 3)) (by positivity)
    have a : U ≤ N := by_contra fun h => by linarith [out U h, min_le_right η (ε / 3)]
    have b : finrank E N ≤ s := by_contra fun h => by linarith [field_tower_derivation_property_of_uniformity N (not_le.1 h)]
    rw [← Submodule.eq_of_le_of_finrank_le a (b.trans sU)]
    linarith [min_le_left η (ε / 3)]
  exact ⟨N, ε, e0, fun U => ⟨(le U).trans top, fun h => by linarith [out U h]⟩⟩

end ProjectiveVarieties_1.K
