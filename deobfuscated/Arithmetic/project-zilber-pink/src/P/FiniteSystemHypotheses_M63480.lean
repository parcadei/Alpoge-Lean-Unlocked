module
public import P.RankOneComparisonData_M06759
public import P.LocalComponentEq_M31532
public import P.PolynomialSumBound_M52273
public import P.MemPrimeValuationSet_M45037
public import P.IntegralCoordinateLiftRelation_M04957
public import P.BasisCoordinatesMod_M45971
public import P.ExistsIterateCloseToConstant_M47972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

namespace RankOneComparisonData
variable (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair)

def N₀ : ℕ := ∏ Q ∈ D.Qs, (Q : ℕ)

def M (α : κ) : ℕ := D.N₀ * D.u α

def Ω (α : κ) : ℕ := w.m0 * D.M α

def P₂ : Finset (PadicComplexValuation L) := places_above_primes D.Qs

open Classical in
def affine_product_remainder_le (α : κ) (p : PadicComplexValuation L) : ℝ := if p ∈ D.Ps then D.s α p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def padic_complex_weight (p : PadicComplexValuation L) : ℝ := if p ∈ D.Ps then D.valuation_weight_1 p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def padic_prime_ideal (p : PadicComplexValuation L) : Ideal (𝓞 L) :=
  if p ∈ D.Ps then RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)}
  else Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)}

abbrev FiniteSystemHypotheses (α : κ) : Type := (w.D → ZMod (D.v₁ * D.v' α)) × mem_of_coordinate_extension w.D w.m0

def integral_coordinate_lift (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair) (i : κ × Fin D.N) : characteristic_locus → 𝓞 L :=
  w.conjugate_integer_family 1 fun o => change_coordinate_modulus w.m0 (D.M i.1) (X i o)

def coordinate_system_data (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair) (i : κ × Fin D.N) (o : characteristic_locus) : D.FiniteSystemHypotheses i.1 :=
  split_witt_coordinates w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o)

def local_coordinate_pair (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair) (p : PadicComplexValuation L) (i : κ × Fin D.N) (o : characteristic_locus) :
    prime_field_alg_closure p.1.P × D.FiniteSystemHypotheses i.1 :=
  (p.1.ι (D.integral_coordinate_lift X i o), D.coordinate_system_data X i o)

def split_fiber_coordinates (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair) (i : κ × Fin D.N) (o : characteristic_locus) : mem_of_coordinate_extension w.D D.N₀ × D.FiniteSystemHypotheses i.1 :=
  (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) D.N₀ (D.integral_coordinate_lift X i o), D.coordinate_system_data X i o)

def section_coordinate_condition (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair) : w.W.M.F := witt_lift_matrix_condition w.W fun o i => D.split_fiber_coordinates X i o

open Classical in
def padic_coordinate_value (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair) (p : PadicComplexValuation L) : w.W.M.F :=
  if p ∈ D.Ps then exists_iterate_close_to_constant w.W (D.local_coordinate_pair X p) (fun i => (D.s i.1 p).toNNReal) else D.a₂.toNNReal • D.section_coordinate_condition X

open Classical in
def ν (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair) : w.LocalDivisorSpaces := local_divisor_spaces_1 (D.Ps ∪ D.P₂) (D.padic_coordinate_value X)

end RankOneComparisonData
end com_125.Field.Quantitative_1
