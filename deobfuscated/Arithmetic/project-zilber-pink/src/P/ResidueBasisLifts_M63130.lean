module
public import P.ThetaResidueMeasureData_M92251

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.GeneralPosition_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

structure ResidueBasisLifts {p : ℕ} [Fact p.Prime] (W : prime_measure_space_2 p) (n : ℕ) (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) (I₀ : Finset prime_measure_index)
    (N' : Finset (ZMod p)) (η ζ ρ M : ℝ) {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ)
    (sl : Λ → ℤ) (Lv : Λ → characteristic_locus → ℤ) : Prop where
  parameter_nonempty : Nonempty Θ
  index_nonempty_1 : Nonempty J
  sta_101 : ∀ j, ((sl (a' j) : ℤ) : ZMod p) = ((sl (a j) : ℤ) : ZMod p)
  edge : ∀ j, Nonempty (FiniteResidueIndex W n (sl (a j)) h_arg_9710 h_arg_7136 I₀ (Lv (a j)) (Lv (a' j)) η)
  level_seven_fiber_relations : ∀ θ, ∃ (v : ℤ) (L' : characteristic_locus → ℤ), ((v : ℤ) : ZMod p) = ((sl (ν θ) : ℤ) : ZMod p) ∧
    (Nonempty (FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ (Lv (ν θ)) L' η) ∨ Nonempty (FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L' (Lv (ν θ)) η))
  law : ∀ (f : Λ → ℝ) (C : ℝ), (∀ l, |f l| ≤ C) →
    𝔼 θ, f (ν θ) ≤ 𝔼 j, (f (a j) + f (a' j)) / 2 + C * ζ
  atom : ∀ c : ZMod p, ((Finset.univ.filter fun θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
    Fintype.card Θ ≤ ρ
  off : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N'
  valuation_matrix_bound_2 : ∀ l, isi_100 (witt_lift_matrix_condition W (Lv l)) ≤ M
  exists_integer_coordinates : ∀ θ, ∃ (v : ℤ) (L' : characteristic_locus → ℤ),
    (((v : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ (Lv (ν θ)) L' η)) ∨
      (((v + p : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L' (Lv (ν θ)) η))

end com_125.Field.Quantitative_1.GeneralPosition_1
