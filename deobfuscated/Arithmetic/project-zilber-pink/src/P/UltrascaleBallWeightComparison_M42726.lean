module
public import P.UltrascaleValuationFamily_M97227
public import P.UltrascaleBallMeasureEstimate_M83351
public import P.BallFamilyEstimate_M76608
public import P.DistSumLeSumDist_M12579
public import P.UltrascaleBallResidueBound_M79050

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ultrascale_ball_weight_comparison {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) {k : residue_coordinate_space} {is_degree_bound analytic_continuity_principle_1 : FilteredNilpotentGenerators}
    (hk : ∀ γ, prime_power_lift_condition_reindex k (X γ) = extend_coordinate_family w X pos W γ) (h_loc_1877 : ∀ α, prime_power_lift_condition_reindex k (W α) = W α)
    (hBX : is_degree_bound.Is (fun o α => X (pos α) o)) (h_mem_1894 : analytic_continuity_principle_1.Is (fun o α => W α o))
    (h_arg_913 : analytic_continuity_principle_1.filtered_generator_condition (fun o γ => X γ o))
    (h_arg_9179 : is_degree_bound.filtered_generator_condition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    dist (k • weighted_residue_coordinate w p X pos t ⊞₂ is_degree_bound.top (w.A.res p.1.P)) 
      (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (W α)) t ⊞₂ is_degree_bound.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * exists_uniform_approximation_exponent (sc.τ / 4) sc.T) := by
  rw [GlobalVolume_1.ultrascale_ball_measure_estimate hG hk t]
  have height_bound_scaled_monomial := GlobalVolume_1.ultrascale_ball_residue_bound hG hBX t ht
  have hf : 0 ≤ 2 * exists_uniform_approximation_exponent (sc.τ / 4) sc.T := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  calc _ = dist (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (extend_coordinate_family w X pos W (pos α))) t ⊞₂ is_degree_bound.top (w.A.res p.1.P))
          (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α o => residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) t ⊞₂ is_degree_bound.top (w.A.res p.1.P)) := by rw [height_bound_scaled_monomial]
    _ ≤ dist (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (extend_coordinate_family w X pos W (pos α))) t)
          (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α o => residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) t) + dist (is_degree_bound.top (w.A.res p.1.P)) (is_degree_bound.top (w.A.res p.1.P)) := dist_translate_scaled_sum _ _ _ _
    _ ≤ ∑ α, (t α : ℝ) * (2 * exists_uniform_approximation_exponent (sc.τ / 4) sc.T) := by
        rw [dist_self, add_zero]
        exact GlobalVolume_1.ball_coordinate_estimate hG t
    _ ≤ ∑ _α : κ, (1 : ℝ) * (2 * exists_uniform_approximation_exponent (sc.τ / 4) sc.T) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast ht α) hf
    _ = Fintype.card κ * (2 * exists_uniform_approximation_exponent (sc.τ / 4) sc.T) := by simp

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalMeasures
