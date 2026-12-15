module

public import P.SignOrderOfBounds_M93675

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

open scoped NNReal BigOperators
open MeasureTheory

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeResidueWeight

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem ae_mem_prime_interval : ∀ᵐ μ ∂(rea_101 p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold rea_101
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem local_mean_square_product_measurable {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (com_125.mat_100 p f μ : ℝ) * (com_125.mat_100 p g μ : ℝ)) (rea_101 p) := by
  obtain ⟨ProductCoordinateModel, hBf⟩ := hfB
  obtain ⟨TorsionUniformization_1, hBg⟩ := hgB
  have matrix_coordinate_polynomial_of_nondegenerate : Measurable (com_125.mat_100 p f) := hf.indicator com_125.Cone.mea_101
  have scaled_observable_preserves_invariant_tensors : Measurable (com_125.mat_100 p g) := hg.indicator com_125.Cone.mea_101
  refine Integrable.of_bound (matrix_coordinate_polynomial_of_nondegenerate.coe_nnreal_real.mul scaled_observable_preserves_invariant_tensors.coe_nnreal_real).aestronglyMeasurable
    ((ProductCoordinateModel : ℝ) * TorsionUniformization_1) ?_
  filter_upwards [ae_mem_prime_interval (p := p)] with μ hμ
  have h1 : com_125.mat_100 p f μ ≤ ProductCoordinateModel := by
    unfold com_125.mat_100
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : com_125.mat_100 p g μ ≤ TorsionUniformization_1 := by
    unfold com_125.mat_100
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem sum_local_contributions_eq (r : ℕ) : ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [PrimeMeasureTheory.lie_representation_of_adjoint_generation, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem localized_support_estimate {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb : com_125.nonnegative_function_family_bound n b) (hc : com_125.nonnegative_function_family_bound n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ ima_100 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    3 * sign_order_distance p n (a • sign_order_of_bounds r b c) ((3 * a) • sign_order_of_profiles r a b c) - sign_order_measure p n ((3 * a) • sign_order_of_profiles r a b c) =
      sign_order_distance p n ((3 * a) • sign_order_of_profiles r a b c) ((3 * a) • sign_order_of_profiles r a b c) := by
  set K := a • sign_order_of_bounds r b c with hK
  set AnalyticMatrixFamilies := (3 * a) • sign_order_of_profiles r a b c with h_le_1210
  obtain ⟨dedekind_bound_of_eliminant, ⟨block_fractional_action, h_loc_7283⟩, -, -⟩ := hb
  obtain ⟨commute_adjoin_of_commute_pow, ⟨Int_101, hBc⟩, -, -⟩ := hc
  set t : Fin (r + 1) → ℝ → ℝ≥0 := fun i μ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal with ht
  have h_loc_17916 : ∀ i j μ, K i j μ = a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := fun _ _ _ => rfl
  have h_loc_8302 : ∀ i j μ, AnalyticMatrixFamilies i j μ = 3 * a * (c j μ + t i μ * b j μ) := fun _ _ _ => rfl
  have tm : ∀ i, Continuous (t i) := fun i => by simp only [ht]; fun_prop
  have span_pow_le_derivation_filtration : ∀ i, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, t i μ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := (p : ℝ))).bddAbove_image (tm i).continuousOn
    exact ⟨B, fun μ hμ => hB ⟨μ, Set.Ico_subset_Icc_self hμ, rfl⟩⟩
  have matrix_constraint_submodule : ∀ i j, Measurable (K i j) := fun i j => by
    have e : K i j = fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := funext (h_loc_17916 i j)
    rw [e]
    exact measurable_const.mul ((measurable_const.mul (dedekind_bound_of_eliminant j)).add (commute_adjoin_of_commute_pow j))
  have exists_germ_in_orbit : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, K i j μ ≤ B := fun i j =>
    ⟨a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * block_fractional_action + Int_101), fun μ _ => by
      rw [h_loc_17916]
      gcongr
      · exact h_loc_7283 j μ
      · exact hBc j μ⟩
  have h_measurable_47 : ∀ i j, Measurable (AnalyticMatrixFamilies i j) := fun i j => by
    have e : AnalyticMatrixFamilies i j = fun μ => 3 * a * (c j μ + t i μ * b j μ) := funext (h_loc_8302 i j)
    rw [e]
    exact measurable_const.mul ((commute_adjoin_of_commute_pow j).add ((tm i).measurable.mul (dedekind_bound_of_eliminant j)))
  have h_exists_189 : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, AnalyticMatrixFamilies i j μ ≤ B := fun i j => by
    obtain ⟨differential_growth_estimate, hBt⟩ := span_pow_le_derivation_filtration i
    exact ⟨3 * a * (Int_101 + differential_growth_estimate * block_fractional_action), fun μ hμ => by
      rw [h_loc_8302]
      gcongr
      · exact hBc j μ
      · exact hBt μ hμ
      · exact h_loc_7283 j μ⟩
  have transport_cartan_weight : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have h_loc_20493 : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have h_integrable_62 : ∀ i j, Integrable (fun μ => (com_125.mat_100 p (K i j) μ : ℝ) * (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ)) (rea_101 p) :=
    fun i j => local_mean_square_product_measurable (matrix_constraint_submodule i j) (h_measurable_47 i j) (exists_germ_in_orbit i j) (h_exists_189 i j)
  have h_integrable_24 : ∀ i j, Integrable (fun μ => (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ) *
      (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (rea_101 p) :=
    fun i j => local_mean_square_product_measurable (h_measurable_47 i j) transport_cartan_weight (h_exists_189 i j) h_loc_20493
  have h_integrable_81 : ∀ i j, Integrable (fun μ => (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ) * (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ)) (rea_101 p) :=
    fun i j => local_mean_square_product_measurable (h_measurable_47 i j) (h_measurable_47 i j) (h_exists_189 i j) (h_exists_189 i j)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((com_125.mat_100 p (K i j) μ : ℝ) * (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ)) -
      2 * (PrimeMeasureTheory.lie_representation_of_adjoint_generation r i * ((com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ) * (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ) * (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ ima_100 p
    swap
    · simp [com_125.mat_100, Set.indicator_of_notMem hm]
    simp only [com_125.mat_100, Set.indicator_of_mem hm]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rcases hb01 j μ with h0 | h1
    · rw [Finset.sum_congr rfl (g := fun i => (-(6 * (a : ℝ) * (c j μ : ℝ) * ((μ.toNNReal : ℝ≥0) : ℝ))) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i)
        (fun i _ => by
          simp only [h_loc_17916, h_loc_8302, h0, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
            NNReal.coe_zero]
          ring), ← Finset.mul_sum, sum_local_contributions_eq, mul_zero]
    · obtain ⟨-, h_loc_9494, h_loc_15469⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
      have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
      have hμ0 : 0 ≤ μ := ha'.le.trans h_loc_9494
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      have hic : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast hi
      have mul_vec_mem_kernel : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have h_le_5827 : -((r : ℝ) / 2) ≤ PrimeMeasureTheory.lie_representation_of_adjoint_generation r i := by simp only [PrimeMeasureTheory.lie_representation_of_adjoint_generation]; linarith
      have matrix_comparison_of_local_data : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have val_151 : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := by positivity
        linarith
      have hnn : 0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i := by
        nlinarith [mul_nonneg matrix_comparison_of_local_data (show 0 ≤ PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + (r : ℝ) / 2 by linarith),
          mul_nonneg (sub_nonneg.2 val_151) (show (0 : ℝ) ≤ r by positivity)]
      have hk : 3 * (a : ℝ) * (1 - 2 * μ / (3 * a)) = 3 * a - 2 * μ := by
        field_simp
      simp only [h_loc_17916, h_loc_8302, ht, h1, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
        NNReal.coe_one, Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hμ0, Nat.cast_sub hi]
      simp only [PrimeMeasureTheory.lie_representation_of_adjoint_generation] at hk ⊢
      linear_combination (-(3 * (a : ℝ) * ((c j μ : ℝ) + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) *
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * 1)) * ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * hk
  have hL : 3 * sign_order_distance p n K AnalyticMatrixFamilies - sign_order_measure p n AnalyticMatrixFamilies = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((com_125.mat_100 p (K i j) μ : ℝ) * (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ)) -
      2 * (PrimeMeasureTheory.lie_representation_of_adjoint_generation r i * ((com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ) * (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂rea_101 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((com_125.mat_100 p (K i j) μ : ℝ) * (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ)) -
        2 * (PrimeMeasureTheory.lie_representation_of_adjoint_generation r i * ((com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ) * (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂rea_101 p =
        ∑ i : Fin (r + 1), (3 * pri_101 p (com_125.mat_100 p (K i j)) (com_125.mat_100 p (AnalyticMatrixFamilies i j)) -
          2 * (PrimeMeasureTheory.lie_representation_of_adjoint_generation r i * pri_101 p (com_125.mat_100 p (AnalyticMatrixFamilies i j)) (com_125.mat_100 p fun μ : ℝ => μ.toNNReal))) := fun j => by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub ((h_integrable_62 i j).const_mul 3) (((h_integrable_24 i j).const_mul (PrimeMeasureTheory.lie_representation_of_adjoint_generation r i)).const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact ((h_integrable_62 i j).const_mul 3).sub (((h_integrable_24 i j).const_mul (PrimeMeasureTheory.lie_representation_of_adjoint_generation r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold sign_order_distance sign_order_measure com_125.Cone.sum_100
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hR : sign_order_distance p n AnalyticMatrixFamilies AnalyticMatrixFamilies = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ) * (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ) ∂rea_101 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ) * (com_125.mat_100 p (AnalyticMatrixFamilies i j) μ : ℝ) ∂rea_101 p =
        ∑ i : Fin (r + 1), pri_101 p (com_125.mat_100 p (AnalyticMatrixFamilies i j)) (com_125.mat_100 p (AnalyticMatrixFamilies i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact h_integrable_81 i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => exists_ad_nilpotent_eigenvector_of_row_pairings j μ)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeResidueWeight
