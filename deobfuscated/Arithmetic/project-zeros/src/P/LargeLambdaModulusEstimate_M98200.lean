module
public import P.SiegelScaleEstimate_M48164
public import P.SumStepEqFinsetSup_M08715
public import P.SiegelEstimateOutsideException_M28366
public import P.CardCarryPairsLe_M93660
public import P.MapFinsetSum_M10057
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.PrimePowerModulusComparison_M13212

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem large_lambda_modulus_estimate (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ') (h_mem_2368 : τ' ≤ sc.τ)
    (h_cont_80 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {y : Inv_100 w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hyR : FiniteIndexData.cartier_image_condition y sc.G sc.G o)
    {yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (h_loc_18099 : ∀ P, Eqv (yp P))
    (hy : siegel_scale_estimate sc τ' y yp ε) :
    sc.ω.hol_101 (ε + prime_power_residue_family_condition.neg_mul_error_bound sc 1) fun P =>
      ∀ E : characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E → isi_100 (exi_148 (yp P E)) ≤ ε + 4 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
  classical
  obtain ⟨Z, int_109, -⟩ := exists_independent_subset_rank_bound ((∀ α, ZMod (q α)) × (∀ α, ZMod (q α))) (Z := fun _ : characteristic_locus => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : characteristic_locus → ∀ α, ZMod (q α) := fun o => (Z o).1 with valuation_test_element
  set X : characteristic_locus → ∀ α, ZMod (q α) := fun o => (Z o).2 with h_mem_1673
  have h_le_5470 : siegel_uniformization_1 fun o => (A o, X o) := int_109
  have hX : siegel_uniformization_1 X := uniformization_right h_le_5470
  have hM := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (PrimeDistribution_1.siegel_estimate_outside_exception h_loc_18099 hy)
    (LocalCounting.bounded_siegel_parameter_estimate hT hΛ hX (y.mean X hX) (y.fix X hX) ho (hyR X hX))
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hM le_rfl ?_
  rintro P h_loc_14536 ⟨hg, hr⟩ E hE
  obtain ⟨-, matrix_bound_le_polynomial_bound, uni_109, h_loc_108, -, h_loc_16937, -⟩ := ModularMeasureBounds.exists_uniform_residue_extension ((P : ℕ) ^ sc.n) h_le_5470
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P h_loc_14536).2
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 _
  have h_mem_1528 : (0 : ℝ) ≤ sc.Y ^ sc.n := (Nat.cast_nonneg _).trans hm
  have parabolic_lie_automorphism_iff_real : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' := fun α => by
    have tan_101 : (0 : ℝ) < q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ tan_101]
    nlinarith [hq α]
  have h_loc_9654 : siegel_uniformization_1 uni_109 := uniformization_right h_loc_108
  have hd := hg X hX uni_109 h_loc_9654 fun α => (h_loc_16937 α).trans (parabolic_lie_automorphism_iff_real α)
  rw [ModularMeasure_3.kernel_projector_eq_of_uniformization (h_loc_18099 P) hE h_loc_9654]
  have h0 : (w.core P).exi_102 0 = 0 := by
    simpa [prime_power_fiber_scaling_finset_sum] using com_125.map_finset_sum_2 (w.core P) (∅ : Finset Unit) fun _ => 0
  have hn : isi_100 (exi_148 (yp P uni_109)) = isi_100 (exi_148 ((w.core P).exi_102 (yp P uni_109))) := by
    rw [← com_125.kernel_projector_map]
    unfold isi_100
    rw [← h0, (w.core P).coordinate_map_isometry.dist_eq]
  rw [hn]
  have hl := ModularMeasures.projector_value_le_add_dist ((w.core P).exi_102 (yp P uni_109)) (w.A.map_105 P (y.Y X))
  rw [dist_comm] at hd
  linarith

end ExtendedRiemannHypothesis_1.Full_1
