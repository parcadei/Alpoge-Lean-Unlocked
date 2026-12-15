module
public import P.SumRegroupByFibers_M73515
public import P.FilteredGeneratorConditionOfObservable_M34793
public import P.UltrascaleBallWeightComparison_M42726
public import P.UltrascaleBallFamilyBound_M98301

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ultrascale_ball_family_estimate_2 {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) {k : residue_coordinate_space} {is_degree_bound analytic_continuity_principle_1 : FilteredNilpotentGenerators}
    (hk : ∀ γ, prime_power_lift_condition_reindex k (X γ) = extend_coordinate_family w X pos W γ) (h_loc_1877 : ∀ α, prime_power_lift_condition_reindex k (W α) = W α)
    (hBX : is_degree_bound.Is (fun o α => X (pos α) o)) (h_mem_1894 : analytic_continuity_principle_1.Is (fun o α => W α o))
    (h_arg_913 : analytic_continuity_principle_1.filtered_generator_condition (fun o γ => X γ o))
    (h_arg_9179 : is_degree_bound.filtered_generator_condition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    k • analytic_continuity_principle_1.top (w.A.res p.1.P) = analytic_continuity_principle_1.top (w.A.res p.1.P) ∧
    ∃ scale_by_seven_fifths C : (w.A.res p.1.P).M.F, residue_coordinate_condition w p W C ∧ scale_by_seven_fifths ⊞₂ C = analytic_continuity_principle_1.top (w.A.res p.1.P) ∧
      isi_100 (analytic_continuity_principle_1.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        matrix_family_bilinear_form (analytic_continuity_principle_1.top (w.A.res p.1.P)) C ∧
      Mri_100.weighted_witt_matrix_condition (is_degree_bound.top (w.A.res p.1.P)) (is_degree_bound.exi_106 (w.A.res p.1.P)) scale_by_seven_fifths ∧ Mri_100.weighted_witt_matrix_condition (is_degree_bound.top (w.A.res p.1.P)) (is_degree_bound.exi_106 (w.A.res p.1.P)) (analytic_continuity_principle_1.top (w.A.res p.1.P)) ∧
      dist (k • weighted_residue_coordinate w p X pos t ⊞₂ is_degree_bound.top (w.A.res p.1.P)) (scale_by_seven_fifths ⊞₂ is_degree_bound.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * exists_uniform_approximation_exponent (sc.τ / 4) sc.T) ∧
      0 ≤ matrix_family_bilinear_form (analytic_continuity_principle_1.top (w.A.res p.1.P)) (weighted_residue_coordinate w p X pos t) := by
  have hWr : analytic_continuity_principle_1.top (w.A.res p.1.P) = witt_lift_matrix_condition (w.A.res p.1.P) (fun o α => W α o) := by
    unfold FilteredNilpotentGenerators.top witt_lift_matrix_condition
    rw [show Setoid.ker (fun o α => W α o) = analytic_continuity_principle_1.exists_complex_lattice_realization from h_mem_1894]
  obtain ⟨C, hC, height_bound_scaled_monomial, h_loc_6445⟩ := GlobalMeasures.ultrascale_ball_coordinate_estimate hG hk h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179 t ht
  obtain ⟨h₁, h₂⟩ := GlobalMeasures.ultrascale_ball_family_estimate hG hk h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179 t ht
  refine ⟨?_, _, C, hC, height_bound_scaled_monomial, h_loc_6445, h₁, h₂, GlobalMeasures.ultrascale_ball_weight_comparison hG hk h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179 t ht,
    GlobalMeasures.ultrascale_ball_family_bound hG hk h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179 t ht⟩
  rw [hWr, smul_local_observable k h_mem_1894.exists_column_choice_for_det_product]
  congr 1
  funext o α
  exact congrFun (h_loc_1877 α) o

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
