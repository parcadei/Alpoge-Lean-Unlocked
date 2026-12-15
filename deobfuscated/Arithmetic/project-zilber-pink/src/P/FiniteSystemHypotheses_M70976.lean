module
public import P.RelativeDifferentialPointData_M26888
public import P.InvariantSiegelFamily_M42020
public import P.ExistsIntegralReindexing_M93583
public import P.ExtendCoordinateFamily_M91243
public import P.MapProductLeDegreeFiltration_M98476
public import P.FiniteUnionLeSum_M19182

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

abbrev FiniteSystemHypotheses (x y : ν) : Type := {γ : ν // γ ≠ x ∧ γ ≠ y}

def split_two_indices (x y : ν) (hxy : x ≠ y) : Option (FiniteSystemHypotheses x y ⊕ Unit) ≃ ν where
  toFun := fun i => i.elim x (Sum.elim Subtype.val fun _ => y)
  invFun := fun γ => if h : γ = x then none else if h' : γ = y then some (.inr ()) else some (.inl ⟨γ, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨γ, h, h'⟩ | ⟨⟩))
    · simp
    · simp [h, h']
    · simp [hxy.symm]
  right_inv := by
    intro γ
    by_cases h : γ = x
    · simp [h]
    · by_cases h' : γ = y
      · subst h'; simp [hxy.symm]
      · simp [h, h']

abbrev lattice_pair_height_data (Alg_100 : ν → ℕ) (x y : ν) : FiniteSystemHypotheses x y ⊕ Unit → ℕ := Sum.elim (fun γ => Alg_100 γ.1) fun _ => Alg_100 y

instance ne_zero_sum_modulus (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)] (x y : ν) : ∀ i, NeZero (lattice_pair_height_data Alg_100 x y i)
  | .inl γ => inferInstanceAs (NeZero (Alg_100 γ.1))
  | .inr _ => inferInstanceAs (NeZero (Alg_100 y))

abbrev ultrafilter_pair_space (w : FlatUltrafilterModel L) (Alg_100 : ν → ℕ) (x y : ν) : Type := ∀ γ : FiniteSystemHypotheses x y, mem_of_coordinate_extension w.D (Alg_100 γ.1)

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]

def pair_scale_construction {c : ℕ} (x y : ν) (hxy : x ≠ y) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (τ : L ≃ₐ[ℚ] L) (fin_100 : ℝ)
    (integer_index_set : NumberFieldScaleData w sc g c (FiniteSystemHypotheses x y) Unit (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y)) :
    Prop :=
  integer_index_set.τ = τ ∧ integer_index_set.fin_100 = fin_100 ∧ integer_index_set.X = X x ∧ (integer_index_set.T₀ = fun o (γ : FiniteSystemHypotheses x y) => X γ.1 o) ∧ integer_index_set.T₁ = X y ∧
    integer_index_set.U (.inr ()) = X y ∧ (∀ γ, integer_index_set.U (.inl γ) = X γ.1) ∧ ∀ i, integer_index_set.a i = a (split_two_indices x y hxy i.1, i.2)

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2
