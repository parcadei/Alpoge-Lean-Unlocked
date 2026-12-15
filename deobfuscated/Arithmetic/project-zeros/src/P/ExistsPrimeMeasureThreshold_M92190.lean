module

public import P.LargeScaleUniformEstimate_M53687
public import P.ProductBoxFamily_M54296
public import P.LocalComponentLifting_M51577
public import P.ModularEstimateOfDomination_M58996
public import P.UniformizationPairOfNe_M38963
public import P.ExistsUniformPolynomialThreshold_M09583
public import P.SubgradientEstimateOfAntitone_M75087
public import P.SubgradientEstimateOfAntitone_M82891

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeConeBlocks

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

private theorem prime_family_successor_bound {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (h : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (v : ℤ) :
    projective_residue_weight S n a c E₁ E₂ (((v : ZMod p)) : OnePoint (ZMod p)) =
      sum_filtration_increments S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ sum_filtration_increments S n c E₂ := by
  rw [filtration_increments_congr_mod S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem exists_prime_measure_threshold_1 (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ s : ℤ, (|s| : ℝ) ≤ H →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
      sc.ω.hol_101 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_le_1176 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), prime_power_residue_condition_1 sc.τ E (fun α => exists_uniform_adjoint_residual_bound fun o => combine_residue_families_1 (B' o) (Z o) α) →
          (∀ v : Fin k, ∃ map_partial_sum : (w.core P).W'.M.F, admissible_parameter map_partial_sum ∧
            dist (w.A.map_105 P ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v) N).Y (exi_114 B' Z)))
              ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
                (fun π => projective_residue_weight (w.sys P h_le_1176) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ map_partial_sum)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (∃ embed_doubled_index : (w.core P).W'.M.F, admissible_parameter embed_doubled_index ∧
            dist (w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')))
              ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
                (fun π => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e.lo π)))
                (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ embed_doubled_index)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (dist (w.A.map_105 P ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))))
              ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
                (fun π => projective_residue_weight (w.sys P h_le_1176) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤
              (sc.T ^ c₁)⁻¹) := by
  obtain ⟨isa_101, hA⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeConeMeasure.exists_uniform_polynomial_threshold (c₁ + 2)
  obtain ⟨coordinate_field_const, hP⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasureSum_1.exists_endpoint_scale_exponent (c₁ + 2)
  obtain ⟨pre_100, hI⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasureAverage.endpoint_coordinate_estimate (c₁ + 2)
  refine ⟨max isa_101 (max coordinate_field_const pre_100), ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS J k ν hk hν s hs B' Z hU
  have h_loc_24499 : isa_101 ≤ c := le_trans (le_max_left _ _) hc
  have h_loc_21733 : coordinate_field_const ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_mem_2316 : pre_100 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_2730 : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) :=
    FiniteIndexData.uniformization_comp_1 (combine_residue_coordinates_spec (Q := Q) (N := N)) _ hU
  have h_loc_12512 : Loc B' := hU.1.comp Prod.fst
  have h1 := fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) =>
    hP c h_loc_21733 w sc g hR hG e st m l L q₀ N Q H hCS J (ν v) (hν v) B' Z hU
  have h2 := hI c h_mem_2316 w sc g hR hG e st m l L q₀ N Q H hCS B' Z hU
  have h3 := (hA c h_loc_24499 w sc g hR hG e st m l L q₀ N Q H hCS J s hs _ h_loc_2730).2
  have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω
    (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := sc.ω) Finset.univ (fun _ => (sc.T ^ (c₁ + 2))⁻¹) _ h1) h2) h3
  have eval2_smul_of_is_homogeneous : (sc.T ^ (c₁ + 2))⁻¹ ≤ (sc.T ^ c₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have h_mem_1543 : (k : ℝ) ≤ sc.T := by
    refine hk.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have valuation_condition_of_analytic_hypotheses : ((k : ℝ) + 2) * (sc.T ^ 2)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  have hy : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have hsplit : (sc.T ^ (c₁ + 2))⁻¹ = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [pow_add, mul_inv]
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω szp_100 ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsplit]
    have := mul_le_mul_of_nonneg_right valuation_condition_of_analytic_hypotheses hy
    nlinarith
  rintro P - ⟨⟨wed_100, hi⟩, hh⟩ h_le_1176 _ E hE
  have := (w.core P).dense
  have outside_exceptional_primes : ∀ (π : Pl) (t : ℤ),
      projective_residue_weight (w.sys P h_le_1176) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        (((t : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e.up π)) (fun ω => E (e.up π) ω + ((t : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
          E (e.lo π) ω) ⊞₂ sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e.lo π)) (E (e.lo π)) := by
    intro π t
    have eva_108 : e.up π ≠ e.lo π := fun h => by
      have := e.injective h
      simp at this
    have hst : ∀ α, nonnegative_function_family_bound sc.n (st α) := fun α =>
      ⟨(hCS.concatenate_intervals α).1, (hCS.concatenate_intervals α).2.1, (hCS.concatenate_intervals α).2.2.1,
        fun j hj => (hCS.concatenate_intervals α).2.2.2 j (le_trans hCS.depth hj)⟩
    exact prime_family_successor_bound (w.sys P h_le_1176) (hst _) (hst _) (fun j μ _ => (hCS.energy_gap_le_perturbed_norm_sq π j μ).2.1)
      (Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.uniformization_pair_of_ne (E := E) hE.1 eva_108) t
  refine ⟨fun v => ?_, ?_, ?_⟩
  · refine ⟨witt_lift_matrix_condition (w.core P).W' B', bou_100.parameter_condition_of_local (bounded_parameter_set_of_loc h_loc_12512) h_loc_12512, ?_⟩
    simp only [outside_exceptional_primes]
    exact (wed_100 v (Finset.mem_univ v) h_le_1176 E hE).trans eval2_smul_of_is_homogeneous
  · obtain ⟨embed_doubled_index, five_dimensional_bracket, hd⟩ := hi h_le_1176 E hE
    exact ⟨embed_doubled_index, five_dimensional_bracket, hd.trans eval2_smul_of_is_homogeneous⟩
  · simp only [outside_exceptional_primes]
    exact (hh h_le_1176 E hE).trans eval2_smul_of_is_homogeneous

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeConeBlocks
