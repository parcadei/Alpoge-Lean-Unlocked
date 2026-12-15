module
public import P.ExistsCoordinateFamily_M91323

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PlaceVolume
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem conjugate_family_eq_of_heq {q q' : ℕ} (h : q = q') {A : characteristic_locus → mem_of_coordinate_extension w.D q} {B : characteristic_locus → mem_of_coordinate_extension w.D q'} (hAB : HEq A B) :
    w.conjugate_integer_family 1 A = w.conjugate_integer_family 1 B := by
  subst h
  rw [eq_of_heq hAB]

open com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2 in
theorem galois_profile_family_bound {ν : Type} [Fintype ν] [DecidableEq ν] {c₂ : ℕ} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.galois_profile_condition Alg_100 a)
    {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 fun o γ => X γ o) {x y : ν} {hxy : x ≠ y} {τ : L ≃ₐ[ℚ] L}
    {fin_100 : ℝ} {integer_index_set : NumberFieldScaleData w sc g c (FiniteSystemHypotheses x y) Unit (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y)}
    (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) {h_loc_18711 : ν → ℕ} [∀ γ, NeZero (h_loc_18711 γ)] (hK' : K.galois_profile_condition h_loc_18711 a)
    (hQ : ∀ γ, γ ≠ x → h_loc_18711 γ = Alg_100 γ) {o : ℝ} (Λ' : w.Inv_100 sc ν h_loc_18711 a o) (X' : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (h_loc_18711 γ))
    (hX' : ∀ γ, siegel_uniformization_1 (X' γ)) (h_loc_12064 : ∀ γ, γ ≠ x → HEq (X' γ) (X γ)) :
    w.galois_approximation_condition sc integer_index_set.a (fun α => α.elim (w.conjugate_integer_family 1 (X' x)) fun γ => w.conjugate_integer_family 1 (integer_index_set.U γ)) (Λ'.field_range_le_of_ratios_generate X') := by
  have hω : w.GeneratedFunctionAlgebra sc.ω := K.log_terms_le_fractional_powers.2.2.1.2.1
  have h := FlatUltrafilterModel.galois_approximation_condition.exists_integral_reindexing w hω (split_two_indices x y hxy).symm (fun i => (hK'.1 i).1) (Λ'.conjugate_family_bound hX')
  obtain ⟨-, -, -, -, -, hUy, h_loc_9624, ha⟩ := h_loc_22387
  have ha' : integer_index_set.a = fun i => a ((split_two_indices x y hxy).symm.symm i.1, i.2) := funext ha
  have hV : (fun α : Option (FiniteSystemHypotheses x y ⊕ Unit) => α.elim (w.conjugate_integer_family 1 (X' x)) fun γ => w.conjugate_integer_family 1 (integer_index_set.U γ)) =
      fun β => w.conjugate_integer_family 1 (X' ((split_two_indices x y hxy).symm.symm β)) := by
    funext β
    rcases β with _ | (γ | ⟨⟩)
    · rfl
    · show w.conjugate_integer_family 1 (integer_index_set.U (.inl γ)) = w.conjugate_integer_family 1 (X' γ.1)
      rw [h_loc_9624]
      exact (conjugate_family_eq_of_heq (hQ γ.1 γ.2.1) (h_loc_12064 γ.1 γ.2.1)).symm
    · show w.conjugate_integer_family 1 (integer_index_set.U (.inr ())) = w.conjugate_integer_family 1 (X' y)
      rw [hUy]
      exact (conjugate_family_eq_of_heq (hQ y hxy.symm) (h_loc_12064 y hxy.symm)).symm
  rw [ha', hV]
  exact h

end com_125.Field.Quantitative_1.subspace_bound_condition.PlaceVolume
