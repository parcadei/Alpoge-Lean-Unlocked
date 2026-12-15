module
public import Mathlib
public import P.FlatUltrafilterModel_M04735
import P.ExistsExponentialCountingParameters_M52070

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeIntegrals_1
open Ari_102 Ari_102.PrimeLocalAnalysis

def entries_mem_product_coordinate_model (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ μ, |f μ| ≤ C

variable {f g : ℝ → ℝ}

theorem entries_mem_product_coordinate_model.add (hf : entries_mem_product_coordinate_model f) (hg : entries_mem_product_coordinate_model g) : entries_mem_product_coordinate_model (fun μ => f μ + g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun μ => (abs_add_le _ _).trans (add_le_add (hC μ) (hD μ))⟩

theorem entries_mem_product_coordinate_model.fg_adjoin_and_is_transcendence_basis (hf : entries_mem_product_coordinate_model f) (hg : entries_mem_product_coordinate_model g) : entries_mem_product_coordinate_model (fun μ => f μ - g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.sub hg, C + D, fun μ => ?_⟩
  show |f μ - g μ| ≤ C + D
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (hC μ) (by rw [abs_neg]; exact hD μ))

theorem entries_mem_product_coordinate_model.mul (hf : entries_mem_product_coordinate_model f) (hg : entries_mem_product_coordinate_model g) : entries_mem_product_coordinate_model (fun μ => f μ * g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, fun μ => ?_⟩
  show |f μ * g μ| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC μ) (hD μ) (abs_nonneg _) ((abs_nonneg _).trans (hC μ))

theorem entries_mem_product_coordinate_model.expansion_const_mul (hf : entries_mem_product_coordinate_model f) (c : ℝ) : entries_mem_product_coordinate_model (fun μ => c * f μ) :=
  entries_mem_product_coordinate_model.mul ⟨measurable_const, |c|, fun _ => le_rfl⟩ hf

theorem entries_mem_product_coordinate_model.pol_100 {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, entries_mem_product_coordinate_model (F i)) :
    entries_mem_product_coordinate_model (fun μ => ∑ i ∈ s, F i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, fun μ => by simp⟩
  | insert a s ha ih =>
    have hs : entries_mem_product_coordinate_model (fun μ => ∑ i ∈ s, F i μ) := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hF : entries_mem_product_coordinate_model (F a) := h a (Finset.mem_insert_self a s)
    simpa [Finset.sum_insert ha] using hF.add hs

theorem entries_mem_product_coordinate_model.integrable_comp_measurable {p : ℕ} [Fact p.Prime] (hf : entries_mem_product_coordinate_model f) : Integrable f (rea_101 p) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun μ => by rw [Real.norm_eq_abs]; exact hC μ)

theorem local_mean_of_bounded_measurable {p : ℕ} {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ ∈ Ari_102.Pri_101.ima_100 p, γ μ ≤ B) :
    entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p γ μ : ℝ)) := by
  refine ⟨(measurable_coe_nnreal_real.comp (hm.indicator measurableSet_Ioo)), B, fun μ => ?_⟩
  simp only [com_125.mat_100]
  by_cases h : μ ∈ Ari_102.Pri_101.ima_100 p
  · rw [Set.indicator_of_mem h, NNReal.abs_eq]; exact_mod_cast hB μ h
  · simp [h]

theorem integral_add_eq_integral_sum {p : ℕ} [Fact p.Prime] (hf : entries_mem_product_coordinate_model f) (hg : entries_mem_product_coordinate_model g) :
    (∫ μ, f μ ∂rea_101 p) + ∫ μ, g μ ∂rea_101 p = ∫ μ, f μ + g μ ∂rea_101 p :=
  (integral_add hf.integrable_comp_measurable hg.integrable_comp_measurable).symm

theorem integral_sub_eq_integral_diff {p : ℕ} [Fact p.Prime] (hf : entries_mem_product_coordinate_model f) (hg : entries_mem_product_coordinate_model g) :
    (∫ μ, f μ ∂rea_101 p) - ∫ μ, g μ ∂rea_101 p = ∫ μ, f μ - g μ ∂rea_101 p :=
  (integral_sub hf.integrable_comp_measurable hg.integrable_comp_measurable).symm

theorem den_mul_matrix_eq_one (p : ℕ) [Fact p.Prime] (c : ℝ) (f : ℝ → ℝ) :
    c * ∫ μ, f μ ∂rea_101 p = ∫ μ, c * f μ ∂rea_101 p :=
  (integral_const_mul c f).symm

theorem sum_integrals_eq_integral_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, entries_mem_product_coordinate_model (F i)) :
    ∑ i ∈ s, ∫ μ, F i μ ∂rea_101 p = ∫ μ, ∑ i ∈ s, F i μ ∂rea_101 p :=
  (integral_finset_sum s fun i hi => (h i hi).integrable_comp_measurable).symm

end com_125.PrimeIntegrals_1
