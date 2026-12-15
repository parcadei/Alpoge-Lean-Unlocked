module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Real.Archimedean

@[expose] public section

noncomputable section
namespace com_125.Field.GaloisAction_3

theorem exists_adjoint_orbit_approximation {X : Type*} [PseudoMetricSpace X] (C : Set X) (f : X → ℝ)
    (hf : ∀ u ∈ C, 0 ≤ f u) {S₀ : X} (h_loc_5334 : S₀ ∈ C) {B s : ℝ} (hB : f S₀ ≤ B) (hs : 0 < s) :
    ∃ Adj_101 ∈ C, f Adj_101 ≤ B + 1 ∧ s * dist Adj_101 S₀ ≤ B + 1 ∧ ∀ u ∈ C, f Adj_101 - 1 - s * dist u Adj_101 ≤ f u := by
  have eva_108 : ((fun u => f u + s * dist u S₀) '' C).Nonempty := ⟨_, S₀, h_loc_5334, rfl⟩
  have hbdd : BddBelow ((fun u => f u + s * dist u S₀) '' C) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact add_nonneg (hf u hu) (mul_nonneg hs.le dist_nonneg)
  obtain ⟨_, ⟨Adj_101, h_mem_2392, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt eva_108 (lt_add_one _)
  beta_reduce at hlt
  have hinf : ∀ u ∈ C, sInf ((fun u => f u + s * dist u S₀) '' C) ≤ f u + s * dist u S₀ :=
    fun u hu => csInf_le hbdd ⟨u, hu, rfl⟩
  have h0 := hinf S₀ h_loc_5334
  rw [dist_self, mul_zero, add_zero] at h0
  have hd : 0 ≤ s * dist Adj_101 S₀ := mul_nonneg hs.le dist_nonneg
  have bracket_cartan_lowering := hf Adj_101 h_mem_2392
  refine ⟨Adj_101, h_mem_2392, by linarith, by linarith, fun u hu => ?_⟩
  have hu' := hinf u hu
  have exi_200 : dist u S₀ ≤ dist u Adj_101 + dist Adj_101 S₀ := dist_triangle u Adj_101 S₀
  have := mul_le_mul_of_nonneg_left exi_200 hs.le
  linarith

end com_125.Field.GaloisAction_3
