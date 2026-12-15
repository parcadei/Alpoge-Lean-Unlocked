module

public import P.UltrascaleValuationFamily_M97227
public import P.FiltrationEstimateOfIndep_M42752
public import P.ExistsQuotientProductEquiv_M08145
public import P.DistLeOfObservableFamilyClose_M80661
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valuation_condition_comp {K : Type} [Field K] (M : NormalizedMeasureAction K) {Γ Δ : Type} (f : Γ → Δ)
    (hf : Function.Injective f) (Y : characteristic_locus → Γ) : witt_lift_matrix_condition M (fun o => f (Y o)) = witt_lift_matrix_condition M Y :=
  valuation_matrix_eq_of_same_fibers (fun ω ω' h => by simp only [h]) (fun ω ω' h => hf h)

theorem ultrascale_ball_average_bound {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) {is_degree_bound : FilteredNilpotentGenerators} (hBX : is_degree_bound.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    exists_iterate_close_to_constant w.W (fun α o => residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) t ⊞₂ is_degree_bound.top w.W =
      exists_iterate_close_to_constant w.W (fun α => residue_coordinates p (W α)) t ⊞₂ is_degree_bound.top w.W := by
  classical
  haveI : w.W.IsDense := w.toExt.is_dense_of_hypotheses
  obtain ⟨R, _, e, he⟩ := com_125.Field.PrimeIdeals.exists_quotient_product_equiv (w.is_transcendence_basis_sum_elim 1) p.1.ι hG.dvd
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  set E : characteristic_locus → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (W α o)) with h_loc_18443
  set Z : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (Alg_100 (pos α)) := fun o α => X (pos α) o with h_arg_7554
  set f : (∀ α, mem_of_coordinate_extension w.D (Alg_100 (pos α))) → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun z α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (z α)) with h_arg_5757
  obtain ⟨-, h_le_4685, h_le_2645⟩ := uniform_pair_iff.1 hG.inherited_identity
  have h_loc_22855 : siegel_uniformization_1 E := by
    have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_4685
      ((Equiv.piCongrRight fun _ : κ => e).trans (Equiv.arrowProdEquivProdArrow κ (fun _ => 𝓞 L ⧸ RingHom.ker p.1.ι) (fun _ => R)))
    have h2 : siegel_uniformization_1 (exi_114 (fun o α => (e (W α o)).1) fun o α => (e (W α o)).2) := h1
    have h3 := (uniform_pair_iff.1 h2).1
    have h4 : (fun o α => (e (W α o)).1) = E := by
      funext o α
      simp only [he, h_loc_18443]
    rwa [h4] at h3
  have h_subset_72 : Indep E Z := by
    refine h_le_2645.symm.mono (fun ω₁ ω₂ h => ?_) (fun ω₁ ω₂ h => ?_)
    · funext α
      have := congrFun h α
      simp only at this
      simp only [h_loc_18443, this]
    · funext α
      have := congrFun h (pos α)
      simp only at this
      simp only [h_arg_7554, this]
  have hx := (com_125.Field.Quantitative_1.equivariant_intermediate_filtration (h := w.toMaskedCoefficientBounds) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) t).eqv
  have hle := com_125.Field.Quantitative_1.weighted_le_smul_uniform (h := w.toMaskedCoefficientBounds) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) (s₀ := 1) ht
  have key := independent_shift_identity hx hle h_loc_22855 h_subset_72 f
  rw [one_smul] at key
  have htop : is_degree_bound.top w.W = witt_lift_matrix_condition w.W Z := FilteredNilpotentGenerators.Is.top hBX
  rw [htop]
  have hl : exists_iterate_close_to_constant w.W (fun α o => residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) t =
      exists_iterate_close_to_constant w.toMaskedCoefficientBounds.W (fun α o => (E o + f (Z o)) α) t := by
    unfold exists_iterate_close_to_constant
    refine finset_sum_character_congr_1 fun α _ => ?_
    congr 1
    show witt_lift_matrix_condition w.W (fun o => residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) = witt_lift_matrix_condition w.W (fun o => (E o + f (Z o)) α)
    have : (fun o => residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) =
        fun o => RingHom.kerLift p.1.ι ((E o + f (Z o)) α) := by
      funext o
      simp only [h_loc_18443, h_arg_5757, h_arg_7554, Pi.add_apply, map_add, RingHom.kerLift_mk, residue_coordinates, FlatUltrafilterModel.conjugate_integer_family]
      exact add_comm _ _
    rw [this]
    exact valuation_condition_comp _ _ (RingHom.kerLift_injective _) _
  have hr : exists_iterate_close_to_constant w.W (fun α => residue_coordinates p (W α)) t = exists_iterate_close_to_constant w.toMaskedCoefficientBounds.W (fun α o => E o α) t := by
    unfold exists_iterate_close_to_constant
    refine finset_sum_character_congr_1 fun α _ => ?_
    congr 1
    show witt_lift_matrix_condition w.W (residue_coordinates p (W α)) = witt_lift_matrix_condition w.W (fun o => E o α)
    have : residue_coordinates p (W α) = fun o => RingHom.kerLift p.1.ι (E o α) := by
      funext o
      simp only [h_loc_18443, RingHom.kerLift_mk, residue_coordinates, FlatUltrafilterModel.conjugate_integer_family]
    rw [this]
    exact valuation_condition_comp _ _ (RingHom.kerLift_injective _) _
  rw [hl, hr]
  exact key

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicMeasure_3
