module
public import P.SmoothCenterResolutionWithNormalizedGa_M18687
public import P.ExistsMaskedCoefficientBounds_M05540
public import P.ExistsRadialContraction_M94723
public import P.DistLeOfRareResidueError_M33057

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

structure ArithmeticPlaceHypotheses : Prop where
  arith : ∃ A : DenseRationalPlaceSystem, prime_component_map_sup A ∧ dense_rational_place_system_condition A
  degree : ∀ A : DenseRationalPlaceSystem, Nonempty (SubspaceDegree A)
  exists_bihomogeneous_coordinates : ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A), d.UniformBoxBounds 2000
  exists_int_of_linear_tests : pri_102
  baseChange : galois_compatibility

def galois_number_field_condition_1 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₀ : ℝ, ∃ w : FlatUltrafilterModel L, c₀ ≤ w.extension_set_of_finset

theorem galois_field_of_place_hypotheses (h : ArithmeticPlaceHypotheses) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : galois_number_field_condition_1 L := by
  classical
  intro c₀
  obtain ⟨A, hA, hF⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  obtain ⟨H, -, -⟩ := exists_masked_coefficient_bounds L A d (h.exists_bihomogeneous_coordinates A d) hA hF h.baseChange
  obtain ⟨extension_set_of_finset, m0, hle, h_loc_23921⟩ := H.exists_radial_contraction c₀
  have hK : ∀ P : Nat.Primes, ∃ α : prime_field_alg_closure P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (prime_field_alg_closure P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (H.A.res P) := fun P => (degree_bound_of_fiberwise_lifting (hK P) (H.A.res P)).some
  let digits : ∀ P : Nat.Primes, CommonMeasureFamily (p := (P : ℕ)) (core P).W' := fun P =>
    (exists_indep_uniform_split (W := (core P).W')).some
  have hE : ∀ P : Nat.Primes, P ∉ (∅ : Set Nat.Primes) := fun P hP => hP
  refine ⟨
    { toMaskedCoefficientBounds := H
      extension_set_of_finset := extension_set_of_finset
      m0 := m0
      radial_contraction := h_loc_23921
      exists_int_of_linear_tests := h.exists_int_of_linear_tests
      core := core
      digits := digits
      sys := fun P hP => (Ari_102.Pri_101.bound_of_linear_weight (digits P) hP).some
      GermExpressionBound := ∅
      prime_power_window_2 := fun P hP => absurd hP (hE P)
      ι := fun P hP => absurd hP (hE P)
      prime_power_reduction := fun P hP => absurd hP (hE P)
      prime_power_residue_data := fun P hP => absurd hP (hE P)
      residue_embedding_eq_cast_1 := fun P hP => absurd hP (hE P) }, hle⟩

end com_125.Field.Quantitative_1
