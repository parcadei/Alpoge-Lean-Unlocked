import Mathlib
import P.NumberFieldCoordinateConditions_M11339
import P.RootPairingCases_M26999

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.FiniteCombinatorics

open Metric

theorem analytic_growth_of_finite_family {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ : ℝ) (h_loc_1633 : ℂ) (hρ : 0 < ρ)
    (differential_condition : ∀ a α, P a α → complex_function_growth_condition μ κ ρ (fun z => c a z α) h_loc_1633) (hθ : 0 < exists_aeval_compatible_specialization μ κ) :
    ∃ Z : Finset ℂ, h_loc_1633 ∈ Z ∧ (∀ z ∈ Z, z ∈ ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ)) ∧
      (Z.card : ℝ) ≤ 1 + (Fintype.card (Σ a, J a) : ℝ) * μ ∧
      ∀ a α z, P a α → z ∈ ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ) → c a z α = 0 → z ∈ Z := by
  let h_loc_6256 : (Σ a, J a) → Set ℂ := fun x =>
    {z | z ∈ ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ) ∧ P x.1 x.2 ∧ c x.1 z x.2 = 0}
  have h_le_2274 : ∀ x, (h_loc_6256 x).encard ≤ μ := by
    intro x
    by_cases hP : P x.1 x.2
    · have hsub : h_loc_6256 x ⊆ {z | z ∈ ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ) ∧ (fun z => c x.1 z x.2) z = 0} :=
        fun z hz => ⟨hz.1, hz.2.2⟩
      refine (Set.encard_le_encard hsub).trans ?_
      exact root_pairing_cases μ κ ρ _ h_loc_1633 hρ (differential_condition _ _ hP)
    · have : h_loc_6256 x = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hP hz.2.1
      rw [this, Set.encard_empty]
      simp
  have hfin : ∀ x, (h_loc_6256 x).Finite := fun x => Set.finite_of_encard_le_coe (h_le_2274 x)
  refine ⟨insert h_loc_1633 (Finset.univ.biUnion fun x => (hfin x).toFinset), Finset.mem_insert_self _ _,
    ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact mem_ball_self (mul_pos hθ hρ)
    · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.1 hz
      exact ((hfin x).mem_toFinset.1 hx).1
  · have hcard : ∀ x, (hfin x).toFinset.card ≤ μ := by
      intro x
      have h := h_le_2274 x
      rw [(hfin x).encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    have h1 := Finset.card_insert_le h_loc_1633 (Finset.univ.biUnion fun x => (hfin x).toFinset)
    have h2 : (Finset.univ.biUnion fun x => (hfin x).toFinset).card ≤
        Fintype.card (Σ a, J a) * μ := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ x, (hfin x).toFinset.card ≤ ∑ _x : (Σ a, J a), μ := Finset.sum_le_sum fun x _ => hcard x
        _ = Fintype.card (Σ a, J a) * μ := by simp
    have h3 : (insert h_loc_1633 (Finset.univ.biUnion fun x => (hfin x).toFinset)).card ≤
        1 + Fintype.card (Σ a, J a) * μ := by omega
    exact_mod_cast h3
  · intro a α z hP hz h0
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨⟨a, α⟩, Finset.mem_univ _, (hfin _).mem_toFinset.2 ⟨hz, hP, h0⟩⟩)

theorem one_le_log_reciprocal {η : ℝ} (hη : 0 < η) (h_loc_23530 : η ≤ 1 / 4) : 1 ≤ Real.log (1 / η) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h4 : 4 ≤ 1 / η := by
    rw [le_div_iff₀ hη]
    linarith
  linarith [Real.exp_one_lt_d9]

theorem sixteen_le_inv_sq {r : ℝ} (hr : 0 < r) (h_loc_20398 : r ≤ 1 / 4) : 16 ≤ r⁻¹ ^ 2 := by
  have h4 : 4 ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hr]
    linarith
  nlinarith

end EllipticFunctionArithmetic.A.FiniteCombinatorics
