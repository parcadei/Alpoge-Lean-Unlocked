module
public import P.FiniteSystemHypotheses_M70976
public import P.DistinctCoordinateModuliAux_M68041
public import P.ExistsCoordinateExtension_M13811
public import P.MeasurableIntervalConcatenation_M74815

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]

variable {c₂ cF : ℕ} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem exists_coordinate_family (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.galois_profile_condition Alg_100 a) (hν : (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4 + 2)
    {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (Alg_100 y : ℝ) * sc.T ^ c ≤ Alg_100 x) (τ : L ≃ₐ[ℚ] L) {fin_100 : ℝ} (h_measurable_7 : g.β ≤ fin_100) (h_loc_14421 : fin_100 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (weight_difference_bound : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ fin_100 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ fin_100 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ integer_index_set : NumberFieldScaleData w sc g c (FiniteSystemHypotheses x y) Unit (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y),
      pair_scale_construction x y hxy X a τ fin_100 integer_index_set := by
  exact PlaceIntegration_1.exists_coordinate_family K hc hc₂ hK hν hX hxy hQ τ h_measurable_7 h_loc_14421 hint weight_difference_bound heq

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {fin_100 : ℝ}
  {integer_index_set : NumberFieldScaleData w sc g c (FiniteSystemHypotheses x y) Unit (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y)}

theorem exists_coordinate_extension (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) (hK : K.galois_profile_condition Alg_100 a) (hX : siegel_uniformization_1 fun o γ => X γ o)
    (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) {o : ℝ} (Λ : w.Inv_100 sc ν Alg_100 a o) (X' : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 x)) (hX' : siegel_uniformization_1 X') :
    w.galois_approximation_condition sc integer_index_set.a (fun α => α.elim (w.conjugate_integer_family 1 X') fun γ => w.conjugate_integer_family 1 (integer_index_set.U γ))
      (Λ.field_range_le_of_ratios_generate (Function.update X x X')) := by
  exact period_derivation_condition.exists_coordinate_extension K hK hX h_loc_22387 Λ X' hX'

open scoped Classical in
theorem ultrascale_weight_swap (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) (hK : K.galois_profile_condition Alg_100 a) (hX : siegel_uniformization_1 fun o γ => X γ o)
    (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.Inv_100 sc ν Alg_100 a' o') :
    w.galois_approximation_condition sc (integer_index_set.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) integer_index_set.V (Λ'.field_range_le_of_ratios_generate X) := by
  exact period_derivation_condition.ultrascale_weight_swap K hK hX h_loc_22387 ha' Λ'

theorem weight_integral_none (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) :
    ∑ τ', weight_family_integral sc.n (integer_index_set.a (none, τ')) = FlatUltrafilterModel.ultrascale_orbit_weight sc a x := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_loc_22387
  simp [hA, split_two_indices, FlatUltrafilterModel.ultrascale_orbit_weight]

theorem orbit_weight_eq_right (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) :
    ∑ τ', weight_family_integral sc.n (integer_index_set.a (some (.inr ()), τ')) = FlatUltrafilterModel.ultrascale_orbit_weight sc a y := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_loc_22387
  simp [hA, split_two_indices, FlatUltrafilterModel.ultrascale_orbit_weight]

theorem orbit_weight_sum_erase_pair (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) :
    ∑ γ : FiniteSystemHypotheses x y, ∑ τ', weight_family_integral sc.n (integer_index_set.a (some (.inl γ), τ')) =
      ∑ γ ∈ (Finset.univ.erase x).erase y, FlatUltrafilterModel.ultrascale_orbit_weight sc a γ := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_loc_22387
  rw [Finset.sum_subtype ((Finset.univ.erase x).erase y) (p := fun γ => γ ≠ x ∧ γ ≠ y)
    (by intro γ; simp [and_comm])]
  · simp [hA, split_two_indices, FlatUltrafilterModel.ultrascale_orbit_weight]
  · infer_instance

variable {lo hi : ℝ}

theorem galois_interval_comparison_left (h : galois_interval_comparison (g := g) a x y τ lo hi) :
    ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ := by
  obtain ⟨A, B, hA, hB, -, -, hM⟩ := h
  intro m μ
  rw [hA, hB]
  simp only [ValuativeRankOneBounds.concatenate_intervals]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, hle, -, -⟩ := hM i
    by_cases h1 : m < (B τ).f i
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hle), hφ]
    · rw [if_neg h1]; exact bot_le
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, -, hle', -⟩ := hM i
    by_cases h1 : m + 1 < (A τ).f i
    · rw [if_pos h1, if_pos (by omega), hφ]
    · rw [if_neg h1]; exact bot_le

theorem galois_interval_comparison_right (h : galois_interval_comparison (g := g) a x y τ lo hi) : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ') := by
  obtain ⟨A, B, hA, hB, hBA, -, -⟩ := h
  intro τ' hτ'
  rw [hA, hB, hBA τ' hτ']

theorem galois_interval_bound (h : galois_interval_comparison (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (h_measurable_7 : g.β ≤ fin_100)
    (h_loc_14421 : fin_100 ≤ lo ∨ fin_100 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ fin_100 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ fin_100 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  exact GlobalMass.galois_interval_bound h hT hlo h_measurable_7 h_loc_14421

theorem galois_interval_comparison_estimate (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) (h : galois_interval_comparison (g := g) a x y τ lo hi) : integer_index_set.NumberFieldApproximationData lo hi := by
  exact GlobalMass.galois_interval_comparison_estimate h_loc_22387 h

theorem measure_estimate_of_compatibility (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) (h : galois_interval_comparison (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : integer_index_set.D₁ ≤ integer_index_set.fin_100 * hi := by
  exact GlobalMass.measure_estimate_of_compatibility h_loc_22387 h hlo

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2
