import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.AnalyticOrderNeTop_M08201

namespace Deduction_1
namespace Core
namespace is_admissible_height_set

open Complex Filter Topology Metric

private theorem exists_factor_at_zero (G : ℂ → ℂ) (hG : Differentiable ℂ G) (ρ : ℂ) (n : ℕ)
    (hn : analyticOrderAt G ρ = n) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ z, G z = (z - ρ) ^ n * q z) ∧ q ρ ≠ 0 := by
  classical
  obtain ⟨g₀, h_arg_9796, h_arg_12474, exi_115⟩ := ((hG.analyticAt ρ).analyticOrderAt_eq_natCast).1 hn
  let q : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else G z / (z - ρ) ^ n
  have h_lt_1147 : q ρ = g₀ ρ := by simp [q]
  have h_ne_zero_80 : ∀ z, z ≠ ρ → q z = G z / (z - ρ) ^ n := fun z hz => by simp [q, hz]
  have heq : q =ᶠ[𝓝 ρ] g₀ := by
    filter_upwards [exi_115] with z hz
    by_cases h : z = ρ
    · rw [h]; exact h_lt_1147
    · rw [h_ne_zero_80 z h, hz, smul_eq_mul]
      have : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
      field_simp
  refine ⟨q, ?_, ?_, ?_⟩
  · intro z
    by_cases h : z = ρ
    · rw [h]
      exact (heq.differentiableAt_iff).2 h_arg_9796.differentiableAt
    · have h_loc_17698 : q =ᶠ[𝓝 z] fun w => G w / (w - ρ) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds h] with w hw
        exact h_ne_zero_80 w hw
      rw [h_loc_17698.differentiableAt_iff]
      exact (hG z).div ((differentiableAt_id.sub_const ρ).pow n)
        (pow_ne_zero _ (sub_ne_zero.mpr h))
  · intro z
    by_cases h : z = ρ
    · rw [h, h_lt_1147]
      have := exi_115.self_of_nhds
      rw [smul_eq_mul] at this
      exact this
    · rw [h_ne_zero_80 z h]
      have : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
      field_simp
  · rw [h_lt_1147]; exact h_arg_12474

theorem exists_local_quotient_1 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (Z : Finset ℂ) (int_109 : ∀ ρ ∈ Z, F ρ = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, F s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g s) ∧
      ∀ s : ℂ, g s = 0 → F s = 0 ∧ s ∉ Z := by
  classical
  have key : ∀ Z : Finset ℂ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, F s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g s) ∧
      ∀ s : ℂ, g s = 0 → F s = 0 ∧ s ∉ Z := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => exact ⟨F, hF, fun s => by simp, fun s hs => ⟨hs, by simp⟩⟩
    | insert σ Z hσ ih =>
      obtain ⟨g, hg, hFg, hg0⟩ := ih
      have h_loc_13041 : Differentiable ℂ (fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) := by
        fun_prop
      have h_loc_9292 : (∏ ρ ∈ Z, (σ - ρ) ^ analyticOrderNatAt F ρ) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro ρ hρ
        exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hσ (h ▸ hρ)))
      have h_lt_1145 : F = (fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g :=
        funext fun s => hFg s
      have h_loc_11950 : analyticOrderAt g σ = (analyticOrderNatAt F σ : ℕ∞) := by
        rw [coe_analytic_order_nat_eq_order F hF s₀ h₀ σ]
        conv_rhs => rw [h_lt_1145]
        rw [analyticOrderAt_mul (h_loc_13041.analyticAt σ) (hg.analyticAt σ),
          ((h_loc_13041.analyticAt σ).analyticOrderAt_eq_zero).2 h_loc_9292, zero_add]
      obtain ⟨q, hq, hgq, h_arg_8451⟩ := exists_factor_at_zero g hg σ _ h_loc_11950
      refine ⟨q, hq, fun s => ?_, fun s hs => ?_⟩
      · rw [Finset.prod_insert hσ, hFg s, hgq s]; ring
      · have hgs : g s = 0 := by rw [hgq s, hs, mul_zero]
        obtain ⟨h1, h2⟩ := hg0 s hgs
        refine ⟨h1, ?_⟩
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => h_arg_8451 (h ▸ hs), h2⟩
  exact key Z

end is_admissible_height_set
end Core
end Deduction_1
