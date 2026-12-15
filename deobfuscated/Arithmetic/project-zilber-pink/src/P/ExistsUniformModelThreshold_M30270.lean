module
public import P.UltrascaleValuationFamily_M97227
public import P.InvariantSiegelFamilyComparison_M07382
public import P.ReprLiftApply_M58307

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def integral_fiber_coordinate (w : FlatUltrafilterModel L) {κ ν : Type} (pos : κ → ν) {ω : ℕ} (γ : ν) (z : κ → mem_of_coordinate_extension w.D ω) : 𝓞 L :=
  if h : ∃ α, pos α = γ then exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (z h.choose) else 0

theorem exists_uniform_model_threshold : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind)
      (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω),
      UltrascaleValuationFamily K Alg_100 a Λ X pos ω W →
    (∀ γ, siegel_uniformization_1 (extend_coordinate_family w X pos W γ)) ∧ (∀ γ, siegel_uniformization_1 (X γ)) ∧
      (∀ γ, thi_100 (fun t => w.conjugate_integer_family 1 (extend_coordinate_family w X pos W γ) t ≠
        ((1 : ℕ) : 𝓞 L) * w.conjugate_integer_family 1 (X γ) t + integral_fiber_coordinate w pos γ (fun α => W α t)) ≤ sc.τ / 4) ∧
      PrimeLocalAnalysis.bou_100 (fun o γ => X γ o) (Λ.field_range_le_of_ratios_generate X) := by
  classical
  refine ⟨0, fun c _ cF _ w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG => ?_⟩
  have h_le_2645 := uniform_pair_iff.1 hG.inherited_identity
  have hXs : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.1 h_le_2645.1).1
  have hWs : ∀ α, siegel_uniformization_1 (W α) := (joint_iff_marginals_and_independence.1 h_le_2645.2.1).1
  have h_loc_7251 : ∀ γ α, siegel_uniformization_1 (exi_114 (X γ) (W α)) := fun γ α =>
    uniform_pair_iff.2 ⟨hXs γ, hWs α, h_le_2645.2.2.mono (fun t t' h => congrFun h γ) (fun t t' h => congrFun h α)⟩
  have h_loc_20222 : ∀ γ, siegel_uniformization_1 (extend_coordinate_family w X pos W γ) := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hl := uniform_translate_coordinates_mul (w.is_transcendence_basis_sum_elim 1) (h_loc_7251 γ h.choose) 1
      simp only [one_mul] at hl
      simpa only [extend_coordinate_family, dif_pos h] using hl
    · simpa only [extend_coordinate_family, dif_neg h] using hXs γ
  have hpr : ∀ γ, thi_100 (fun t => w.conjugate_integer_family 1 (extend_coordinate_family w X pos W γ) t ≠
      ((1 : ℕ) : 𝓞 L) * w.conjugate_integer_family 1 (X γ) t + integral_fiber_coordinate w pos γ (fun α => W α t)) ≤ sc.τ / 4 := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hb := AdelicIntegration_4.conjugate_integer_matrix_product w (h_loc_7251 γ h.choose) 1
      have hs := hG.side h.choose
      rw [h.choose_spec] at hs
      have hQ : (0 : ℝ) < Alg_100 γ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Alg_100 γ))
      refine le_trans (le_of_eq (FiniteMeasureModels.frame_matrix_congr fun o => ?_)) (hb.trans ?_)
      · simp only [extend_coordinate_family, integral_fiber_coordinate, dif_pos h, Nat.cast_one, Int.cast_one, one_mul]
      · simp only [Int.natAbs_one, Nat.cast_one, mul_one]
        rw [div_le_iff₀ hQ]
        linarith
    · rw [FiniteMeasureModels.measure_eq_zero_of_forall_not]
      · linarith [sc.tau_pos]
      · intro o
        simp only [extend_coordinate_family, integral_fiber_coordinate, dif_neg h, Nat.cast_one, one_mul, add_zero, ne_eq, not_not]
  have hfix : PrimeLocalAnalysis.bou_100 (fun o γ => X γ o) (Λ.field_range_le_of_ratios_generate X) := by
    intro g hg
    show g • prime_power_fiber_scaling_finset_sum Finset.univ (fun γ => Λ.part γ (X γ)) = prime_power_fiber_scaling_finset_sum Finset.univ (fun γ => Λ.part γ (X γ))
    rw [smul_finset_sum_character_1]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) (hXs γ)).mono (fun t t' h => congrFun h γ) g hg
  exact ⟨h_loc_20222, hXs, hpr, hfix⟩

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalFieldMeasure
