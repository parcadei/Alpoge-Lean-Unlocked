module
public import P.RelativeDifferentialPointData_M26888

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.AdelicVolumes
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def selected_exponent {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) (α : κ) : ℕ :=
  if α ∈ S then N' α else N α

instance selected_exponent.selected_exponent_ne_zero {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
    [∀ α, NeZero (N' α)] (α : κ) : NeZero (selected_exponent S N N' α) :=
  ⟨by unfold selected_exponent; split_ifs <;> exact NeZero.ne _⟩

def select_coordinate_families_on_finset (w : FlatUltrafilterModel L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (Y' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N' α)) :
    ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (selected_exponent S N N' α) :=
  fun α => if h : α ∈ S then cast (by simp [selected_exponent, h]) (Y' α) else cast (by simp [selected_exponent, h]) (Y α)

def reindex_coordinate_family (w : FlatUltrafilterModel L) {κ ν : Type} {Alg_100 : ν → ℕ} (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω) (α : κ) : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 (pos α)) :=
  w.galois_translate 1 (X (pos α)) fun o => -w.conjugate_integer_family 1 (W α) o

end com_125.Field.Quantitative_1.subspace_bound_condition.AdelicVolumes
