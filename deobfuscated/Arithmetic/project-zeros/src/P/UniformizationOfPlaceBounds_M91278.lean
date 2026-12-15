module

public import P.SmallRangeSequence_M22798
public import P.UniformizationRowSum_M31066

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.NumberFieldVolume_6
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {D : Type} [Fintype D] [DecidableEq D]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L}

theorem uniformization_of_place_bounds {q : ℕ} [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension w.D q) {Δ : Type} [Fintype Δ] (Z : characteristic_locus → Δ)
    (hXZ : siegel_uniformization_1 (exi_114 X Z)) (infinite_place_bounds_1 : Δ → 𝓞 L) {recursive_degree_bound_1 : ℕ} (hB : ∀ δ, basis_coordinate_size (w.is_transcendence_basis_sum_elim 1) (infinite_place_bounds_1 δ) ≤ recursive_degree_bound_1) :
    siegel_uniformization_1 (exi_114 (w.galois_translate 1 X (infinite_place_bounds_1 ∘ Z)) Z) ∧
      thi_100 (fun o => w.conjugate_integer_family 1 (w.galois_translate 1 X (infinite_place_bounds_1 ∘ Z)) o ≠ w.conjugate_integer_family 1 X o + infinite_place_bounds_1 (Z o)) ≤ Fintype.card w.D * recursive_degree_bound_1 / q := by
  obtain ⟨hX, int_109, h_loc_16556⟩ := uniform_pair_iff.mp hXZ
  have hs := Indep.finite_polynomial_system_estimate hX h_loc_16556 fun δ => Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) q (infinite_place_bounds_1 δ))
  refine ⟨uniform_pair_iff.mpr ⟨hs.1, int_109, hs.2⟩, ?_⟩
  exact modular_shift_error_bound (w.is_transcendence_basis_sum_elim 1) hX (t := fun o => infinite_place_bounds_1 (Z o))
    (h_loc_16556.mono (FiniteMeasureModels.random_variable_relation_refl X) fun _ _ h => congrArg infinite_place_bounds_1 h) fun o => hB (Z o)

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.NumberFieldVolume_6

end
