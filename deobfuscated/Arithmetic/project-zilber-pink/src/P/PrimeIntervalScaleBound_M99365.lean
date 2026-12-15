module
public import P.FundamentalIntervalProfileBound_M46695
public import P.ScaleProfileNonneg_M29798
public import P.IntCastInjectiveOfSevenLe_M09124
public import P.ExistsGroupFactorization_M33830

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem factorization_set_subset_ioo {η l p : ℝ} (hlt_103 : 0 < η) (hη : η ≤ 1 / 5) (hl : 2 ≤ l) (hp : 2 * l ≤ p) :
    PrimeLocalAnalysis.exists_group_factorization η l ⊆ Set.Ioo 1 p := by
  intro μ hμ
  simp only [PrimeLocalAnalysis.exists_group_factorization, PrimeLocalAnalysis.lo, PrimeLocalAnalysis.specialize_at_vanishing_parameter, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

theorem three_casts_injective (K : Type) [Field K] (p : ℕ) [CharP K p] (hp : 7 ≤ p) :
    Function.Injective fun i : Fin 3 => (((polynomial_bound_by_sixth_power i : ℕ) : ℤ) : K) := by
  intro i j h
  simp only [Int.cast_natCast] at h
  rw [CharP.natCast_eq_natCast K p] at h
  have hi : polynomial_bound_by_sixth_power i < p := by fin_cases i <;> simp [polynomial_bound_by_sixth_power] <;> omega
  have hj : polynomial_bound_by_sixth_power j < p := by fin_cases j <;> simp [polynomial_bound_by_sixth_power] <;> omega
  have := Nat.ModEq.eq_of_lt_of_lt h hi hj
  fin_cases i <;> fin_cases j <;> simp_all [polynomial_bound_by_sixth_power]

theorem FlatUltrafilterModel.prime_interval_scale_bound (w : FlatUltrafilterModel) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (h_loc_18809 : Ari_102.Pri_101.ima_100 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {η l : ℝ} (hlt_103 : 0 < η) (hη : η ≤ 1 / 5)
    (hl : 2 ≤ l) (h_loc_11775 : 2 * l ≤ ((P : ℕ) : ℝ)) {U : ℝ → ℝ≥0} (h_loc_6669 : Measurable U) (dedekind_valuation : ∀ μ, U μ ≤ 1)
    (h_loc_20672 : ∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) :
    ∃ h_arg_3832 γ₂ : ℝ → ℝ≥0, Measurable h_arg_3832 ∧ Measurable γ₂ ∧ (∀ μ, (h_arg_3832 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), h_arg_3832 μ - PrimeLocalAnalysis.exists_aeval_compatible_specialization η l = PrimeLocalAnalysis.exists_bounded_degree_map η l μ) ∧
      ∀ e₁ e₂ : characteristic_locus → ZMod (P : ℕ), siegel_uniformization_1 (exi_114 e₁ e₂) →
        int_109 (P : ℕ) (fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.indicator_transform_at_six P U fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.weighted_residue_function P h_arg_3832 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.weighted_residue_function P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_mem_156 := factorization_set_subset_ioo hlt_103 hη hl h_loc_11775
  have hlo_200 : (0 : ℝ) < l := by linarith
  set U' : ℝ → ℝ≥0 := mat_100 (P : ℕ) U with hU'
  have h_measurable_54 : Measurable U' := by
    rw [hU']
    unfold mat_100
    rw [h_loc_18809]
    exact h_loc_6669.indicator measurableSet_Ioo
  have h_le_3630 : ∀ μ, U' μ ≤ 1 := by
    intro μ
    rw [hU']
    unfold mat_100
    by_cases h : μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ)
    · rw [Set.indicator_of_mem h]; exact dedekind_valuation μ
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  have h_loc_14215 : measurable_bounded_on_fundamental_interval (P : ℕ) U' := ⟨h_measurable_54, ⟨1, by rintro _ ⟨μ, -, rfl⟩; exact h_le_3630 μ⟩⟩
  have h_mem_1773 : ∀ μ ∈ PrimeLocalAnalysis.exists_group_factorization η l, U' μ = 1 := by
    intro μ hμ
    rw [hU']
    unfold mat_100
    rw [h_loc_18809, Set.indicator_of_mem (h_mem_156 hμ)]
    exact h_loc_20672 μ (profile_support_subset_dyadic hlt_103 hη hlo_200 hμ)
  obtain ⟨h_arg_3832, γ₂, h_loc_529, h_loc_6888, h_le_5256, h2b, abv_100, h_loc_11649⟩ :=
    fundamental_interval_profile_bound (w.digits P) hP hlt_103 hη hlo_200 (fun μ hμ => ⟨(h_mem_156 hμ).1.le, (h_mem_156 hμ).2⟩) h_loc_14215 h_le_3630 h_mem_1773
  refine ⟨h_arg_3832, γ₂, h_loc_529, h_loc_6888, h_le_5256, h2b, abv_100, fun e₁ e₂ he => ?_⟩
  have outside_exceptional_primes : ∀ v : Fin 3, l.toNNReal • w.indicator_transform_at_six P U (fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
      (w.core P).exi_102 ((w.digits P).indicator_transform_at_six (l.toNNReal • U')
        (fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) := by
    intro v
    have hu : siegel_uniformization_1 (fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
      have h2 : (fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
          Ari_102.PrimeLocalAnalysis.homogeneous_gluing_base_change e₁ e₂ ((polynomial_bound_by_sixth_power v : ℕ) : ℤ) := by
        funext ω
        simp [Ari_102.PrimeLocalAnalysis.homogeneous_gluing_base_change]
      rw [h2]
      exact polynomial_point_condition.uniformization_shear_3 he _
    unfold FlatUltrafilterModel.indicator_transform_at_six
    rw [(w.digits P).smul h_loc_14215 hu, (w.core P).map_nnreal_smul]
  simp_rw [outside_exceptional_primes]
  unfold Core.exi_102
  rw [hom_of_submodule_bounds, h_loc_11649 e₁ e₂ he]
  · unfold FlatUltrafilterModel.weighted_residue_function
    exact (w.core P).map_pair_add _ _
  · exact three_casts_injective _ (P : ℕ) hP

end com_125
