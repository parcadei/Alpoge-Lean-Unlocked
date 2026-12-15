module

public import P.InducedFunctionCondition_M41277
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Module

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module LinearMap

theorem trace_finset_property : place_transport_fixing_four_places := by
  intro G _ _ V _ _ _ ρ c hc
  obtain ⟨T, hT⟩ : ∃ T : Module.End ℂ V, T = ρ c := ⟨_, rfl⟩
  have h_loc_10516 : ∀ v : V, T (T v) = v := by
    intro v
    have h : ρ (c * c) v = v := by rw [hc, map_one, Module.End.one_apply]
    rwa [map_mul, Module.End.mul_apply, ← hT] at h
  obtain ⟨P, hP⟩ : ∃ P : Module.End ℂ V, P = (2 : ℂ)⁻¹ • (1 + T) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Module.End ℂ V, Q = (2 : ℂ)⁻¹ • (1 - T) := ⟨_, rfl⟩
  have h_mem_1051 : ∀ v : V, P v = (2 : ℂ)⁻¹ • (v + T v) := by
    intro v; rw [hP]; rfl
  have h_loc_18077 : ∀ v : V, Q v = (2 : ℂ)⁻¹ • (v - T v) := by
    intro v; rw [hQ]; rfl
  have hPi : IsIdempotentElem P := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, h_mem_1051, h_mem_1051, map_smul, map_add, h_loc_10516]
    module
  have hQi : IsIdempotentElem Q := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, h_loc_18077, h_loc_18077, map_smul, map_sub, h_loc_10516]
    module
  have hsum : (1 : Module.End ℂ V) = P + Q := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.one_apply, LinearMap.add_apply, h_mem_1051, h_loc_18077]
    module
  have hdiff : T = P - Q := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sub_apply, h_mem_1051, h_loc_18077]
    module
  have h_loc_12945 : trace ℂ V P = (finrank ℂ (range P) : ℂ) := hPi.isProj_range.trace
  have h_loc_22787 : trace ℂ V Q = (finrank ℂ (range Q) : ℂ) := hQi.isProj_range.trace
  refine ⟨finrank ℂ (range P), finrank ℂ (range Q), ?_, ?_, ?_⟩
  · rw [Representation.char_one, ← LinearMap.trace_one, hsum, map_add, h_loc_12945, h_loc_22787]
  · change trace ℂ V (ρ c) = _
    rw [← hT, hdiff, map_sub, h_loc_12945, h_loc_22787]
  · refine Submodule.finrank_mono fun v wed_100 => ⟨v, ?_⟩
    have hv' : T v = v := by rw [hT]; exact (Representation.mem_invariants ρ v).1 wed_100 c
    rw [h_mem_1051, hv']
    module

end ExtendedRiemannHypothesis_1
