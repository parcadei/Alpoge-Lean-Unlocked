module
public import P.SumEqZeroOfMomentsEqZero_M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel}

def ball_row_profile (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter k row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter),
    if (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k) then (g.tendsto_centered_value_log i).indicator 1 μ else 0

theorem ball_profile_eq_row_profile (g : FiniteSetWithZeroAndFinset) {κ k : ℕ} (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates κ k) :
    normalized_ball_weight g i₀ kl linear_approximation_filter α = ball_row_profile g i₀ kl linear_approximation_filter k α.2 := rfl

def modular_error (m k : ℕ) : ℝ≥0 := ((m - k : ℕ) : ℝ≥0) / (5 * m)

def le_succ_iterate_of_abs_le (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) : ℕ → ℕ → ℝ → ℝ≥0 := fun row j μ =>
  if row ≤ k ∧ t row j μ = 1 then modular_error m k + (1 - modular_error m k) * ball_row_profile g i₀ kl linear_approximation_filter k row j μ else t row j μ

def iterate_ball_bound (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter m : ℕ) : ℕ → ℕ → ℕ → ℝ → ℝ≥0
  | 0 => ball_row_profile g i₀ kl linear_approximation_filter m
  | d + 1 => le_succ_iterate_of_abs_le g i₀ kl linear_approximation_filter m (m - (d + 1)) (iterate_ball_bound g i₀ kl linear_approximation_filter m d)

def row_profile (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if t row j μ = 1 then 1 else 0

def row_weight (m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if t row j μ = 1 then modular_error m k else t row j μ

def split_weight_coordinates_1 {κ m k : ℕ} (Q q' : ℕ) :
    ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) ≃ ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) where
  toFun V := (fun α => V.1 α - ((lift_weight_function (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  invFun V := (fun α => V.1 α + ((lift_weight_function (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def pair_weight_coordinates {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod Q)) (y₂ : Inv_100 w (NormalizedWeightCoordinates κ k → ZMod q')) :
    Inv_100 w ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) :=
  FiniteIndexData.add (FiniteIndexData.exi_108 Prod.fst FiniteIndexData.fst_satisfies_prime_condition y₁) (FiniteIndexData.exi_108 Prod.snd FiniteIndexData.snd_projection_condition y₂)

def normalized_coordinate_family {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod Q))
    (y₂ : Inv_100 w (NormalizedWeightCoordinates κ k → ZMod q')) : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod Q) :=
  FiniteIndexData.push (FiniteIndexData.exi_108 (split_weight_coordinates_1 (κ := κ) (m := m) (k := k) Q q') (FiniteIndexData.uniform_fibers_of_equiv _) (pair_weight_coordinates y₁ y₂))

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1
