module
public import P.TraceBoundObservableOfProjection_M48425
public import P.CardCoordinateExtension_M32419

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.FieldMeasureNormalization_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}

theorem coordinate_difference_mem_ideal (T : w.PrimeIndexedIdealData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : characteristic_locus) :
    T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
  ((T.smooth_chart_lift β N').choose_spec (exists_geometric_bound_of_generators Y 0 o) (exists_geometric_bound_of_generators Y 0 o) (exists_geometric_bound_of_generators (w.integral_size_bound Y N') 2 o)
    (exists_geometric_bound_of_generators (w.integral_size_bound Y N') 1 o)).mpr rfl

theorem scaled_quadruple_eq_sub (T : w.PrimeIndexedIdealData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : characteristic_locus) :
    T.H * T.upper_half_plane_quadruple β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hd := T.dvd _ (coordinate_difference_mem_ideal T β (N' := N') o)
  rw [show T.upper_half_plane_quadruple β N' o = hd.choose from dif_pos hd]
  exact hd.choose_spec.symm

theorem galois_integral_coordinate_eq (T : w.PrimeIndexedIdealData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ ω.S) (u : 𝓞 L) {o o' : characteristic_locus}
    (h₁ : T.galois_integral_coordinate β N' (false, u) o = T.galois_integral_coordinate β N' (false, u) o')
    (h₂ : T.galois_integral_coordinate β N' (true, u + T.u P) o = T.galois_integral_coordinate β N' (true, u + T.u P) o') :
    fin_110 (w.prime_index_window_1 Y N') o = fin_110 (w.prime_index_window_1 Y N') o' := by
  change T.U β N' o + u * T.upper_half_plane_quadruple β N' o = T.U β N' o' + u * T.upper_half_plane_quadruple β N' o' at h₁
  change T.U' β N' o + (u + T.u P) * T.upper_half_plane_quadruple β N' o = T.U' β N' o' + (u + T.u P) * T.upper_half_plane_quadruple β N' o' at h₂
  have hH : T.H ≠ 0 := fun h => T.unit P hP (by rw [h, map_zero])
  have hπ : T.H + (T.m₀ : 𝓞 L) * T.u P ≠ 0 := fun h => T.eq_zero_of_derivative_relation P hP (by rw [h, map_zero])
  have e₁ := scaled_quadruple_eq_sub T β (N' := N') o
  have e₂ := scaled_quadruple_eq_sub T β (N' := N') o'
  have key : (T.H + (T.m₀ : 𝓞 L) * T.u P) *
      ((T.U' β N' o - T.U β N' o) - (T.U' β N' o' - T.U β N' o')) = 0 := by
    linear_combination T.H * (h₂ - h₁) - T.u P * e₁ + T.u P * e₂
  have hD : T.U' β N' o - T.U β N' o = T.U' β N' o' - T.U β N' o' :=
    sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hπ)
  have hy : T.upper_half_plane_quadruple β N' o = T.upper_half_plane_quadruple β N' o' := mul_left_cancel₀ hH (by rw [e₁, e₂, hD])
  have ha : T.U β N' o = T.U β N' o' := by
    rw [hy] at h₁
    exact add_right_cancel h₁
  have hb : T.U' β N' o = T.U' β N' o' := by linear_combination hD + ha
  have hU : T.galois_coordinate_lift β N' o = T.galois_coordinate_lift β N' o' := w.adjoint_residual_coordinate_eq β ha
  have hU' : T.galois_residue_coordinates β N' o = T.galois_residue_coordinates β N' o' := w.adjoint_residual_coordinate_eq β hb
  exact T.trace_bound_observable_of_projection β hY hN o o' (by rw [exi_114, hU, hU'])

end com_125.Field.Quantitative_1.FieldMeasureNormalization_1
