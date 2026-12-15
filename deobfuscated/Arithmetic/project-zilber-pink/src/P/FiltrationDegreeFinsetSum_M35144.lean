module
public import P.EmbeddingFamilyDescent_M85910
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.LintegralWeightedMeasureLe_M36691
public import P.ExistsAdditiveLpIsometry_M92571
public import P.FiltrationDegreeEqIntegral_M03533

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open MeasureTheory

namespace com_125.Field.ContinuousGaloisActions.ArithmeticLevelMeasures
open Ari_102 MetricCone Con_101 CompleteValuedLattice

variable {Λ : Type*} [CompleteValuedLattice Λ]

theorem filtration_degree_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Λ → ℝ) (h0 : ∀ i, f i ⊥ = 0)
    {x : Mri_100 Λ} (hx : (Set.range x.step).Finite) :
    Mri_100.filtration_degree (fun S => ∑ i ∈ s, f i S) x = ∑ i ∈ s, Mri_100.filtration_degree (f i) x := by
  have h_loc_544 : (fun S => ∑ i ∈ s, f i S) ⊥ = 0 := by simp [h0]
  rw [MeasureDifferentiation.filtration_degree_eq_integral_2 (MeasureDifferentiation.integrable_step_sub_indicator_1 h_loc_544 hx),
    Finset.sum_congr rfl fun i _ => MeasureDifferentiation.filtration_degree_eq_integral_2 (MeasureDifferentiation.integrable_step_sub_indicator_1 (h0 i) hx),
    ← integral_finset_sum s fun i _ => MeasureDifferentiation.integrable_step_sub_indicator_1 (h0 i) hx]
  congr 1
  funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

theorem filtration_degree_congr {f g : Λ → ℝ} {x : Mri_100 Λ} (hs : ∀ a, f (x.step a) = g (x.step a)) (ht : f ⊤ = g ⊤) :
    Mri_100.filtration_degree f x = Mri_100.filtration_degree g x := by
  unfold Mri_100.filtration_degree
  simp only [hs, ht]

theorem filtration_degree_val (x : Mri_100 Λ) : Mri_100.filtration_degree (fun S => val S) x = x.mul_volume_ball_le_lintegral_of_circle_average := by
  have h := Mri_100.bilinear_filtration_degree x (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤)
  simp only [Mri_100.bilinear_residual_eq_val_inf, inf_top_eq] at h
  rw [← h, matrix_family_pairing_comm, Mri_100.pairing_top_eq]

end com_125.Field.ContinuousGaloisActions.ArithmeticLevelMeasures

namespace com_125.Field.ContinuousGaloisActions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field Con_101 CompleteValuedLattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem filtration_degree_descent (f : h.W.M.Sub Unit → ℝ) (σ : L ≃ₐ[ℚ] L) (u : h.W.M.F) :
    Mri_100.filtration_degree f (h.embedding_family_descent σ u) = Mri_100.filtration_degree (fun T => f (h.exists_independent_descent σ Unit T)) u := by
  unfold Mri_100.filtration_degree Ext.embedding_family_descent
  simp only [Mri_100.map_filtration_step, OrderHom.coe_mk, h.descent_top σ]
  rfl

theorem val_descent_bot_inf (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub Unit) : val (h.exists_independent_descent σ Unit ⊥ ⊓ S) = 0 := by
  refine le_antisymm ((val_mono inf_le_left).trans ?_) (padic_val_rat_nonneg_of_abs_le_one _)
  rw [Fin_101.val_eq_ratio_multiplier, h.descent_preserves_finite_rank, ← Fin_101.val_eq_ratio_multiplier, val_bot]

theorem descent_finsum_bound
    (h_loc_6437 : ∀ (I J : Finset prime_measure_index), Disjoint I J → ∀ (S T : h.W.M.Sub Unit),
      int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) Unit S → int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F J) Unit T →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, Fin_101.eta_100 (S ⊓ h.exists_independent_descent σ Unit T) = Fintype.card h.D * Fin_101.eta_100 S * Fin_101.eta_100 T)
    (I J : Finset prime_measure_index) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.type_a_weight_parity_condition y) (hu : h.type_a_weight_parity_condition u)
    (hyI : ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) Unit (y.step a))
    (h_mem_1419 : ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, matrix_family_bilinear_form y (h.embedding_family_descent σ u) = Fintype.card h.D * y.mul_volume_ball_le_lintegral_of_circle_average * u.mul_volume_ball_le_lintegral_of_circle_average := by
  classical
  haveI : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨a0, ha0⟩ := FiniteMeasureAverages.eventually_top_of_finite_range hy.1
  obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩ := FiniteMeasureAverages.eventually_top_of_finite_range hu.1
  have h_loc_11168 : int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) Unit ⊤ := ha0 ▸ hyI a0
  have h_loc_21070 : int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F J) Unit ⊤ := analytic_polynomial_condition_of_special_linear ▸ h_mem_1419 exi_122
  have hst : ∀ S T, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) Unit S → int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F J) Unit T →
      ∑ σ, val (h.exists_independent_descent σ Unit T ⊓ S) = Fintype.card h.D * val S * val T := by
    intro S T hS hT
    rw [Finset.sum_congr rfl fun σ _ => by rw [inf_comm, Fin_101.val_eq_ratio_multiplier], ← finsum_eq_sum_of_fintype,
      Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier]
    exact h_loc_6437 I J hIJ S T hS hT
  have inner : ∀ S, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) Unit S →
      ∑ σ, Mri_100.filtration_degree (fun T => val (h.exists_independent_descent σ Unit T ⊓ S)) u = Fintype.card h.D * val S * u.mul_volume_ball_le_lintegral_of_circle_average := by
    intro S hS
    have key := ArithmeticLevelMeasures.filtration_degree_finset_sum Finset.univ (fun σ T => val (h.exists_independent_descent σ Unit T ⊓ S))
      (fun σ => val_descent_bot_inf h σ S) hu.1
    beta_reduce at key
    rw [← key, ArithmeticLevelMeasures.filtration_degree_congr (g := fun T => (Fintype.card h.D * val S) * val T)
      (fun a => hst S _ hS (h_mem_1419 a)) (hst S ⊤ hS h_loc_21070), Mri_100.filtration_degree_const_mul, ArithmeticLevelMeasures.filtration_degree_val]
  have hip : ∀ σ S, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (h.embedding_family_descent σ u) = Mri_100.filtration_degree (fun T => val (h.exists_independent_descent σ Unit T ⊓ S)) u := by
    intro σ S
    rw [matrix_family_pairing_comm, Mri_100.bilinear_filtration_degree, filtration_degree_descent]
    simp only [Mri_100.bilinear_residual_eq_val_inf]
  have symmetric_shear_conjugation : ∀ σ, Mri_100.filtration_degree (fun T => val (h.exists_independent_descent σ Unit T ⊓ (⊥ : h.W.M.Sub Unit))) u = 0 := by
    intro σ
    simp [Mri_100.filtration_degree, val_bot]
  rw [Finset.sum_congr rfl fun σ _ => Mri_100.bilinear_filtration_degree y (h.embedding_family_descent σ u)]
  simp_rw [hip]
  have key := ArithmeticLevelMeasures.filtration_degree_finset_sum Finset.univ
    (fun σ S => Mri_100.filtration_degree (fun T => val (h.exists_independent_descent σ Unit T ⊓ S)) u) symmetric_shear_conjugation hy.1
  beta_reduce at key
  rw [← key, ArithmeticLevelMeasures.filtration_degree_congr (g := fun S => (Fintype.card h.D * u.mul_volume_ball_le_lintegral_of_circle_average) * val S)
    (fun a => by rw [inner _ (hyI a)]; ring) (by rw [inner _ h_loc_11168]; ring),
    Mri_100.filtration_degree_const_mul, ArithmeticLevelMeasures.filtration_degree_val]
  ring

end com_125.Field.ContinuousGaloisActions
