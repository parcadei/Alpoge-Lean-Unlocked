module
public import P.UltrascaleValuationFamily_M97227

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

theorem ultrascale_ball_finite_family_bound {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) :
    ∃ (k : residue_coordinate_space) (is_degree_bound analytic_continuity_principle_1 : FilteredNilpotentGenerators), (∀ γ, prime_power_lift_condition_reindex k (X γ) = extend_coordinate_family w X pos W γ) ∧ (∀ α, prime_power_lift_condition_reindex k (W α) = W α) ∧
      is_degree_bound.Is (fun o α => X (pos α) o) ∧ analytic_continuity_principle_1.Is (fun o α => W α o) ∧ analytic_continuity_principle_1.filtered_generator_condition (fun o γ => X γ o) ∧
      is_degree_bound.filtered_generator_condition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) := by
  classical
  obtain ⟨h_loc_6993, h_loc_10316, h_le_2645⟩ := uniform_pair_iff.mp hG.inherited_identity
  let e : (κ → mem_of_coordinate_extension w.D ω) → (∀ γ, mem_of_coordinate_extension w.D (Alg_100 γ)) ≃ (∀ γ, mem_of_coordinate_extension w.D (Alg_100 γ)) := fun z =>
    Equiv.piCongrRight fun γ =>
      if h : ∃ α, pos α = γ then Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (Alg_100 γ) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (z h.choose)))
      else Equiv.refl _
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := exists_reindex_of_indep hG.measure_data_identity h_le_2645 e
  have h_loc_312 : ∀ γ, prime_power_lift_condition_reindex k (X γ) = extend_coordinate_family w X pos W γ := by
    intro γ
    funext o
    have h1 : prime_power_lift_condition_reindex k (X γ) o = e (fun α => W α o) (fun γ => X γ o) γ := congrFun (congrFun val_151 o) γ
    rw [h1]
    by_cases h : ∃ α, pos α = γ
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_pos h]
      unfold extend_coordinate_family
      rw [dif_pos h]
      rfl
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_neg h]
      unfold extend_coordinate_family
      rw [dif_neg h]
      rfl
  have h_loc_1877 : ∀ α, prime_power_lift_condition_reindex k (W α) = W α := fun α => funext fun o => congrFun (congrFun valuation_condition_of_analytic_hypotheses o) α
  let sp : ((∀ γ, mem_of_coordinate_extension w.D (Alg_100 γ)) × (κ → mem_of_coordinate_extension w.D ω)) ≃
      ((∀ α, mem_of_coordinate_extension w.D (Alg_100 (pos α))) × ((∀ γ : {γ // γ ∉ Set.range pos}, mem_of_coordinate_extension w.D (Alg_100 γ.1)) ×
        (κ → mem_of_coordinate_extension w.D ω))) :=
    ((Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range pos) (fun γ => mem_of_coordinate_extension w.D (Alg_100 γ))).prodCongr
      (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.piCongrLeft' (fun γ : Set.range pos => mem_of_coordinate_extension w.D (Alg_100 γ.1))
          (Equiv.ofInjective pos hG.inj).symm).prodCongr (Equiv.refl _)))
  have hu : siegel_uniformization_1 (exi_114 (fun o α => X (pos α) o)
      (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hG.inherited_identity sp
  obtain ⟨h_le_5781, -, h_mem_2304⟩ := uniform_pair_iff.mp hu
  obtain ⟨is_degree_bound, hBX, h_arg_9179⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_le_5781 h_mem_2304
  obtain ⟨analytic_continuity_principle_1, h_mem_1894, h_arg_1055⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_loc_10316 h_le_2645.symm
  exact ⟨k, is_degree_bound, analytic_continuity_principle_1, h_loc_312, h_loc_1877, hBX, h_mem_1894, h_arg_1055, h_arg_9179⟩

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
