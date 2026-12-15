module
public import P.FamilyBoundAdd_M30296

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι]

def local_family_condition (p : ℕ) (δ : ℝ) {κ : Type} (f : κ → ℝ → ℝ) (U : ι → Set ℝ) : Prop :=
  (∀ i, MeasurableSet (U i)) ∧ Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = ima_100 p ∧
    (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) ∧
    ∀ k i, ∀ μ ∈ U i, ∀ μ' ∈ U i, |f k μ - f k μ'| ≤ δ

theorem exists_local_family (hW : pri_102) {δ : ℝ} (hδ : 0 < δ) {κ : Type} [Fintype κ] (f : κ → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k) ∧ ∃ B : ℝ, ∀ μ, |f k μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ), local_family_condition p δ f U := by
  have h0 : nonnegative_function_family_bound 0 (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  obtain ⟨ι, hι, U, -, -, h_loc_6669, pairwise_disjoint_1, hUc, hlo, -, -, -, -, -, h_loc_15796⟩ :=
    interlaced_profile_estimate (p := p) hW (n := 0) (a := fun _ => 0) (c := fun _ => 0) (fun _ => h0) (fun _ => h0)
      (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) hδ f hf
  exact ⟨ι, hι, U, h_loc_6669, pairwise_disjoint_1, hUc, hlo, h_loc_15796⟩

def indexed_profile_mass (n : ℕ) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  if m < n then ⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal else 0

def combine_profiles (n : ℕ) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ => C j μ - ∑ m ∈ (Finset.range n).filter (j < ·), weighted_set_profile U (indexed_profile_mass n U A C) m μ

end com_125.Cone.PrimeIntegrals_2
