module
public import P.IterationBound_M55102
public import P.PeriodHomApply_M24509

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem weierstrass_measure_estimate : curve_measure_bound := by
  intro C hC h_arg_10499 h_arg_7671 W L M f a hΔ hL hM h_mem_2554 h_loc_12962
  obtain ⟨m, hm1, h_le_1337, hm⟩ := h_arg_10499 W M f a hM h_mem_2554 h_loc_12962
  have hconst := (h_arg_7671 M f a hM h_loc_12962).2.2.1
  obtain ⟨t, mem_base_of_mem_dvr_localizations, h_loc_9423, ht⟩ := weierstrass_meromorphicity_2.exists_maximal_period_family (integral_fourier_series a) (Gamma1 M) L.lattice
    (fun γ hγ => hconst γ (Gamma1_in_Gamma0 M hγ)) (C * log (2 * M))
    (fun t δ hδ hinj => hC W L M M f a hΔ hL hM dvd_rfl h_mem_2554 h_loc_12962 t δ hδ hinj)
  refine ⟨m * t, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
  · have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast h_le_1337
    have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro γ hγ τ
    obtain ⟨γ', hγ', h⟩ := hm γ hγ
    have key := ht γ' hγ' τ
    rw [← h] at key
    push_cast
    convert key using 1
    ring

end Corollaries_1
