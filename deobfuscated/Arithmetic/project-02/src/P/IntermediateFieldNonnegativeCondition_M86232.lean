import P.TendstoOfFlatValuationTransfer_M08963
import P.UniformBoundOfProjectiveGenerators_M08551

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal Classical

theorem intermediate_field_nonnegative_condition : meromorphic_continuity_of_radial_contraction := by
  intro G _ C valuation_subring_tuple_condition r l X w P hP N hN c hc he
  have co := w.toAnalyticFamilyOnDomain
  let S : Set ℝ := {x | ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ valuation_subring_tuple_condition ∧ x = l A A / k ^ (r + 1)}
  have hb : BddAbove S := ⟨l P P, by
    rintro _ ⟨A, hA, k, hk, h, rfl⟩
    have h1 : k • P - A ∈ valuation_subring_tuple_condition := by convert co.add_mem_1 _ h _ (co.valuation_tuple_nsmul (co.sub hN) k) using 1; module
    have h2 := w.mono A hA _ (co.nsmul_mem_of_mem_kernel hP hk) A hA _ (co.nsmul_mem_of_mem_kernel hP hk) h1 h1
    rwa [w.hom P hP P hP k k hk hk, ← pow_succ, ← div_le_iff₀' (by positivity)] at h2⟩
  have hX : l X X / c ^ (r + 1) ∈ S := ⟨X, w.mem, c, hc, he, rfl⟩
  have h0 : 0 < sSup S := (div_pos (w.pos X w.mem X w.mem) (by positivity)).trans_le (le_csSup hb hX)
  refine ⟨sSup S, h0, fun η hη => ?_, fun A hA B hB k hk h => ?_⟩
  · obtain ⟨_, ⟨A, hA, k, hk, h, rfl⟩, h1⟩ := exists_lt_of_lt_csSup ⟨_, hX⟩ (sub_lt_self (sSup S) hη)
    exact ⟨A, hA, k, hk, h, (le_div_iff₀ (by positivity)).1 h1.le⟩
  by_contra! wed_100
  obtain ⟨θ, h1, h2⟩ := exists_between wed_100
  obtain ⟨n₀, h3⟩ := h_arg_10445.uniform_bound_of_projective_generators (f := fun x => sSup S * (k + c * x) ^ (r + 1)) (by fun_prop) (θ := θ) (by simpa)
  obtain ⟨n, hn, -, A', hA', h4, h5⟩ := w.compact_chart_density_gluing A hA B hB θ (le_trans (by positivity) h1.le) h2 n₀
  obtain ⟨abv_100, h7⟩ := h3 n hn
  have h_loc_9582 := le_csSup hb ⟨A', hA', n * k + c, by omega,
    by convert co.add_mem_1 _ (co.add_mem_1 _ (co.valuation_tuple_nsmul h n) _ he) _ h4 using 1; module, rfl⟩
  have h_loc_102 : (k + c * (n : ℝ)⁻¹) = (n * k + c) / n := by field_simp
  rw [h_loc_102, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos abv_100 _)] at h7
  rw [div_le_iff₀ (by positivity)] at h_loc_9582
  push_cast at h_loc_9582
  linarith

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
