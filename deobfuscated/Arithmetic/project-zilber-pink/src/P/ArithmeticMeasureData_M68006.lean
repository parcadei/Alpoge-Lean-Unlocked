module
public import P.RelativeDifferentialPointData_M26888
public import P.ExistsCoordinateFamily_M91323
public import P.SquareCornerBounds_M37104

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure PadicUltrascaleConfiguration {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) {ν : Type} [Fintype ν] [DecidableEq ν]
    (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind)
    (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) : Prop where
  self_le : uniform_polynomial_criterion_bind ≤ (sc.T ^ 5)⁻¹
  ok : K.galois_profile_condition Alg_100 a
  card : (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 (fun o γ => X γ o)
  dyadic_tail_sum_le_sq : isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 ≤ measure_eq_2 ^ 6
  hxy : x ≠ y
  hσ : σ ≠ 1
  lower_scale_ge : g.β ≤ lo
  lo_le : lo ≤ hi
  exp_factor_le_scale_sq : hi ≤ g.β * measure_eq_2 ^ 2
  differential_point_data : K.RelativeDifferentialPointData (Alg_100 x)
  differential_point : K.RelativeDifferentialPointData (Alg_100 y)
  ratio : (Alg_100 y : ℝ) * K.Γ ≤ Alg_100 x
  indicator_injective_1 : Function.Injective pos
  family_differential_data : ∀ α, K.RelativeDifferentialPointData (Alg_100 (pos α))
  pos_base_eq : pos α₀ = x
  not_mem_range_pos : y ∉ Set.range pos
  support_subset_interval : ∀ m μ, (scaled_ball_weight g (K.iA α₀) (padic_place_weight p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi'

abbrev model_weight_family {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) : κ → ℕ → ℝ → ℝ≥0 :=
  fun α => scaled_ball_weight g (K.iA α) (padic_place_weight p)

structure ArithmeticMeasureData {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind}
    {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
    (I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi') (h_arg_11765 : L ≃ₐ[ℚ] L) where
  C : Type
  [definable_polynomial_system : Fintype C]
  [bounded_relation_complexity_of_projection : DecidableEq C]
  parameter_bound_4 : Fintype.card C = place_index p ^ polynomial_size_2 p
  D : ResidueMeasureParameters w sc g c (FiniteSystemHypotheses x y) (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y) C p
  hD : pair_scale_construction x y I.hxy X a h_arg_11765 g.β D.integer_index_set
  E : ResidueMeasureParameters w sc g c (FiniteSystemHypotheses x y) (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y) C p
  hE : pair_scale_construction x y I.hxy X (FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K)) σ lo E.integer_index_set
  arithmetic_measure_identity : E.c₀ = D.c₀
  measure_identity_1 : E.ul = D.ul
  number_field_identity : w.Inv_100 sc ν Alg_100 (FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K)) (sc.T ^ 5)⁻¹
  exists_ad_nilpotent_eigenvector : ∀ X' : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), siegel_uniformization_1 (fun t α => X' (pos α) t) →
    number_field_identity.field_range_le_of_ratios_generate X' = K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds fun α => I.ok.2 (pos α)) fun α => X' (pos α)
  witness_eq : ∀ γ, γ ∉ Set.range pos → number_field_identity.part γ = 0
  field_identity_1 : w.Inv_100 sc ν Alg_100 (FlatUltrafilterModel.galois_reindex_weights (Function.update pos α₀ y) σ (model_weight_family K)) (sc.T ^ 5)⁻¹
  local_witness_eq : ∀ X' : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), siegel_uniformization_1 (fun t α => X' (Function.update pos α₀ y α) t) →
    field_identity_1.field_range_le_of_ratios_generate X' = K.U.small_range_observable (fun α => Alg_100 (Function.update pos α₀ y α)) (K.small_range_sequence_of_bounds fun α => I.ok.2 _)
      fun α => X' (Function.update pos α₀ y α)
  point_witness_eq : ∀ γ, γ ∉ Set.range (Function.update pos α₀ y) → field_identity_1.part γ = 0

attribute [instance] ArithmeticMeasureData.definable_polynomial_system ArithmeticMeasureData.bounded_relation_complexity_of_projection

namespace ArithmeticMeasureData

variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind}
  {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'} {h_arg_11765 : L ≃ₐ[ℚ] L} (has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765)

def exists_real_separating_element (v : has_normalized_inverse_data.C) : w.W.M.F := Λ.field_range_le_of_ratios_generate (Function.update X x (has_normalized_inverse_data.D.complex_vector_action v))

def common_quadratic_bound (v : has_normalized_inverse_data.C) : w.W.M.F := has_normalized_inverse_data.number_field_identity.field_range_le_of_ratios_generate (Function.update X x (has_normalized_inverse_data.D.complex_vector_action v))

def u' : w.W.M.F := has_normalized_inverse_data.field_identity_1.field_range_le_of_ratios_generate X

end ArithmeticMeasureData

end com_125.Field.Quantitative_1.subspace_bound_condition
