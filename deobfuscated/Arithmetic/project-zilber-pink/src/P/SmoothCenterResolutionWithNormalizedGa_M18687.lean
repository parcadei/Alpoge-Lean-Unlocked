module
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

structure SmoothCenterResolutionWithNormalizedGap : Prop where
  arith : ∃ A : DenseRationalPlaceSystem, prime_component_map_sup A
  degree : ∀ A : DenseRationalPlaceSystem, Nonempty (SubspaceDegree A)
  exists_bihomogeneous_coordinates : ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A), d.UniformBoxBounds 2000
  exists_int_of_linear_tests : pri_102

theorem nonempty_flat_ultrafilter (h : SmoothCenterResolutionWithNormalizedGap) : Nonempty FlatUltrafilterModel := by
  classical
  obtain ⟨A, hA⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  have hK : ∀ P : Nat.Primes, ∃ α : prime_field_alg_closure P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (prime_field_alg_closure P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (A.res P) := fun P => (degree_bound_of_fiberwise_lifting (hK P) (A.res P)).some
  let digits : ∀ P : Nat.Primes, CommonMeasureFamily (p := (P : ℕ)) (core P).W' := fun P =>
    (exists_indep_uniform_split (W := (core P).W')).some
  exact ⟨⟨A, d, h.exists_bihomogeneous_coordinates A d, hA, h.exists_int_of_linear_tests, core, digits, fun P hP => (Ari_102.Pri_101.bound_of_linear_weight (digits P) hP).some⟩⟩

end com_125
