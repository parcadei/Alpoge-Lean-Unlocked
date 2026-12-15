module

public import P.UniformizationRowSum_M01645
public import P.RationalUltrascale_M24752
public import P.BlockMatrixActionOutsideRange_M18455
public import P.ConeOfNonnegativeFamily_M90789
public import P.FinsetSumCharacterCongr_M50030
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.FiniteCoordinateProjectionDependsOn_M61418
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.FinitePolynomialSystemEstimate_M26091
public import P.DistResidueMapLe_M30227
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.MapFinsetSum_M10057
public import P.UniformModulusCardBound_M59482
public import P.UniformResidueCardBound_M63185
public import P.FrameMatrixMono_M57486

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

section CharP

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem uniformization_coordinate {F : characteristic_locus → σ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) (α : σ) : siegel_uniformization_1 fun ω => F ω α :=
  ((joint_iff_marginals_and_independence (E := fun α ω => F ω α)).1 hF).1 α

private theorem local_bilinear_form {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α))
    (hB : ∀ α, nonnegative_function_family_bound n (B α)) (hle : ∀ α m μ, A α m μ ≤ B α m μ) {F : characteristic_locus → σ → ZMod (p ^ n)}
    (hF : siegel_uniformization_1 F) {Γ : Type} {V : characteristic_locus → Γ} (hV : Loc V) :
    matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F) (witt_lift_matrix_condition W V) ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n B F) (witt_lift_matrix_condition W V) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ α m μ, B α m μ ≤ ρ := by
    choose b hb using fun α => (hB α).2.1
    exact ⟨∑ α, b α, fun α m μ =>
      (hb α m μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  obtain ⟨I₁, hI₁⟩ := hF.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_loc_19900 : DependsOn (exi_114 F V) ((I₁ ∪ I₂ : Finset prime_measure_index) : Set prime_measure_index) :=
    FiniteMeasureModels.depends_on_pair_union hI₁ hI₂
  obtain ⟨C, J, h_loc_5449, hC, h_le_3681⟩ := finsupp_dual_coordinate_relation (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_loc_21180 : DependsOn C (J : Set prime_measure_index) := FiniteMeasureModels.depends_on_of_finite_support h_le_3681
  have h_loc_20237 : Indep C (exi_114 F V) := indep_of_disjoint_supports h_loc_21180 h_loc_19900 h_loc_5449.symm
  have hCF : Indep C F :=
    h_loc_20237.mono (FiniteMeasureModels.random_variable_relation_refl C) (FiniteMeasureModels.observable_relation_prime_power_zero_one F V)
  have h_loc_16063 : Indep C V :=
    h_loc_20237.mono (FiniteMeasureModels.random_variable_relation_refl C) (FiniteMeasureModels.coordinate_pair_relation F V)
  have h_loc_5642 : siegel_uniformization_1 (exi_114 C F) := uniform_pair_iff.2 ⟨hC, hF, hCF⟩
  obtain ⟨G, h_loc_7129⟩ : ∃ G : characteristic_locus → σ → ZMod (p ^ n), G = fun ω => F ω - C ω := ⟨_, rfl⟩
  have analytic_polynomial_condition_13 : siegel_uniformization_1 (exi_114 G C) := by
    have h := siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_5642.swap (fun c => -c)
    rw [h_loc_7129]
    simpa only [sub_eq_add_neg] using h
  have h_le_7729 : siegel_uniformization_1 (exi_114 C G) := analytic_polynomial_condition_13.swap
  have hG : siegel_uniformization_1 G := analytic_polynomial_condition_13.exists_level_three_translate
  have h_loc_8897 : Indep G C := analytic_polynomial_condition_13.alg_100
  have h_loc_15683 : Indep F C := hCF.symm
  have h_loc_18926 : (fun ω => G ω + C ω) = F := by
    funext ω
    rw [h_loc_7129]
    exact sub_add_cancel (F ω) (C ω)
  have h_loc_22359 : (fun ω => C ω + G ω) = F := by
    funext ω
    rw [h_loc_7129]
    exact add_sub_cancel (C ω) (F ω)
  have h_mem_1609 := equivariant_of_nonnegative_bounds S hA
  have hNB := equivariant_of_nonnegative_bounds S hB
  have h_loc_14081 : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n B G) := hNB.preserved_under_nonneg_shift G hG
  have h_loc_24830 : bou_100 G (homogeneous_mem_span_of_degree_gt S n B G) := bounded_parameter_of_uniform S hB hG
  have h_loc_8078 : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n B F) := hNB.preserved_under_nonneg_shift F hF
  have h_loc_18688 : bou_100 F (homogeneous_mem_span_of_degree_gt S n B F) := bounded_parameter_of_uniform S hB hF
  have h_le_6571 : bou_100 V (witt_lift_matrix_condition W V) := bounded_parameter_set_of_loc ⟨I₂, hI₂⟩
  have h_loc_10562 : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n A C) := h_mem_1609.preserved_under_nonneg_shift C hC
  have hfC : bou_100 C (homogeneous_mem_span_of_degree_gt S n A C) := bounded_parameter_of_uniform S hA hC
  have h_mem_2065 : bou_100 C (ρ • witt_lift_matrix_condition W C) := ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc hC.1) ρ
  have hpos : 0 ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n B G) (witt_lift_matrix_condition W V) := by
    rw [MetricCone.matrix_family_pairing_comm]
    show 0 ≤ matrix_family_bilinear_form (witt_lift_matrix_condition W V) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => sum_filtration_increments S n (B α) fun ω => G ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (sum_bilinear_form_le (witt_lift_matrix_condition W V) Finset.univ _)
    rw [MetricCone.matrix_family_pairing_comm]
    exact pairing_increments_nonneg S (hB α) (uniformization_coordinate hG α) (h_le_6571.parameter_condition_of_local ⟨I₂, hI₂⟩)
  have h1 : matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F) (witt_lift_matrix_condition W V) ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F ⊞₂ homogeneous_mem_span_of_degree_gt S n B G) (witt_lift_matrix_condition W V) := by
    have hb := MetricCone.pairing_box_add_of_opposite (witt_lift_matrix_condition W V) (homogeneous_mem_span_of_degree_gt S n A F) (homogeneous_mem_span_of_degree_gt S n B G)
    rw [MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V) (homogeneous_mem_span_of_degree_gt S n A F), MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V) (homogeneous_mem_span_of_degree_gt S n B G),
      MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V)] at hb
    linarith
  have h2 : homogeneous_mem_span_of_degree_gt S n A F ⊞₂ homogeneous_mem_span_of_degree_gt S n B G = homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B G := by
    have h := tower_pow_le S hA hB (fun α i μ _ => hle α i μ) C G h_le_7729
    rw [h_loc_22359] at h
    exact h
  have h0 : matrix_family_bilinear_form (ρ • witt_lift_matrix_condition W C) (witt_lift_matrix_condition W V) = 0 :=
    bilinear_form_eq_zero_of_indep h_loc_16063 (mem_polar_cone_1.smul (mem_polar_cone_of_local hC.1) ρ) h_mem_2065 h_le_6571
  have h3 : matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B G) (witt_lift_matrix_condition W V) ≤
      matrix_family_bilinear_form ((homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B G) ⊞₂ ρ • witt_lift_matrix_condition W C) (witt_lift_matrix_condition W V) := by
    have hb := MetricCone.pairing_box_add_of_opposite (witt_lift_matrix_condition W V) (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B G) (ρ • witt_lift_matrix_condition W C)
    rw [MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V) (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B G), MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V) (ρ • witt_lift_matrix_condition W C),
      MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V)] at hb
    linarith
  have e1 : (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B G) ⊞₂ ρ • witt_lift_matrix_condition W C =
      homogeneous_mem_span_of_degree_gt S n A C ⊞₂ (homogeneous_mem_span_of_degree_gt S n B G ⊞₂ ρ • witt_lift_matrix_condition W C) := by
    rw [MetricCone.binary_sum_comm (homogeneous_mem_span_of_degree_gt S n A C) (homogeneous_mem_span_of_degree_gt S n B G), ← (indep_dist_and_assoc h_loc_8897 h_loc_14081 h_loc_24830 hfC h_mem_2065).2]
    exact ModularMeasure_3.independent_parameter_bound h_loc_8897 h_loc_14081 h_loc_24830 hfC h_mem_2065
  have e2 : homogeneous_mem_span_of_degree_gt S n B G ⊞₂ ρ • witt_lift_matrix_condition W C = homogeneous_mem_span_of_degree_gt S n B F ⊞₂ ρ • witt_lift_matrix_condition W C := by
    have h := family_le_scaled_matrix S hB (fun α μ _ => hρ α 0 μ) G C analytic_polynomial_condition_13
    rw [h_loc_18926] at h
    exact h.symm
  have spe_100 : homogeneous_mem_span_of_degree_gt S n A C ⊞₂ (homogeneous_mem_span_of_degree_gt S n B F ⊞₂ ρ • witt_lift_matrix_condition W C) =
      homogeneous_mem_span_of_degree_gt S n B F ⊞₂ (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ ρ • witt_lift_matrix_condition W C) :=
    (ModularMeasure_3.independent_parameter_bound h_loc_15683 h_loc_8078 h_loc_18688 hfC h_mem_2065).symm
  have h_le_5388 : witt_lift_matrix_condition W C = witt_lift_matrix_condition W (fin_110 J) :=
    (FilteredNilpotentGenerators.Is.top h_le_3681).symm.trans
      (FilteredNilpotentGenerators.Is.top ((FiniteMeasureModels.is_iff_ker_eq).2 (ker_finite_coordinate_projection J)))
  have hX : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ ρ • witt_lift_matrix_condition W C) := by
    have hk := supported_on_variables.the_104 (W := W) (hfC.supported_on_of_depends_on h_loc_21180)
    have h_loc_4997 : is_admissible_point (witt_lift_matrix_condition W (fin_110 J)) :=
      ⟨J, (bounded_parameter_set_of_loc (FiniteMeasureModels.loc_finite_coordinate_projection J)).supported_on_of_depends_on (FiniteMeasureModels.finite_coordinate_projection_depends_on J)⟩
    have h := (polar_cone_add_smul_pair (finite_coordinate_compatible_pair J) ⟨mem_polar_cone_of_local (FiniteMeasureModels.loc_finite_coordinate_projection J), h_loc_4997⟩
      ⟨FiniteWeights_1.finite_coordinate_mem_polar J, ⟨J, FiniteWeights_1.supported_on_finite_coordinates J⟩⟩ h_loc_10562 hk ρ).1
    rw [h_le_5388]
    exact h
  have h_loc_17986 : bou_100 C (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ ρ • witt_lift_matrix_condition W C) := ModularMeasure_3.exists_uniform_witt_bound_1 hfC h_mem_2065
  have h5 : matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n B F ⊞₂ (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ ρ • witt_lift_matrix_condition W C)) (witt_lift_matrix_condition W V) = matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n B F) (witt_lift_matrix_condition W V) := by
    rw [MetricCone.binary_sum_comm]
    exact PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_20237 hX h_loc_17986 (h_loc_18688.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one F V))
      (h_le_6571.mono (FiniteMeasureModels.coordinate_pair_relation F V))
  rw [e1, e2, spe_100, h5] at h3
  rw [h2] at h1
  linarith

theorem unit_det_residue_transform {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α))
    (hs : nonnegative_function_family_bound n s) (hle : ∀ α m μ, a α m μ ≤ s m μ) (g : Matrix σ σ ℤ)
    (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {Γ : Type}
    {V : characteristic_locus → Γ} (hV : Loc V) :
    matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (witt_lift_matrix_condition W V) ≤
      matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => s) E) (witt_lift_matrix_condition W V) := by
  have dif_105 : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have h_loc_19317 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [dif_105, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  have h_loc_8730 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))) := (Matrix.isUnit_iff_isUnit_det _).2 h_loc_19317
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_loc_19317]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_loc_19317] }
  have h_loc_2252 : siegel_uniformization_1 fun ω => e (E ω) := hE.comp (uniform_fibers_of_equiv e)
  have h_loc_15067 : ∀ v : σ → ZMod (p ^ n),
      ExtendedRiemannHypothesis_1.DiscreteScaleBounds.block_matrix_action (fun x : Unit × σ => x.2) (h_loc_8730.unit : Matrix σ σ (ZMod (p ^ n))) v =
        g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v := by
    intro v
    funext t
    simp only [ExtendedRiemannHypothesis_1.DiscreteScaleBounds.block_matrix_action]
    split_ifs with h
    · have hc : h.choose.2 = t := h.choose_spec
      simp only [hc, IsUnit.unit_spec, Matrix.mulVec, dotProduct]
    · exact absurd ⟨((), t), rfl⟩ h
  have hgl := ExtendedRiemannHypothesis_1.DiscreteScaleBounds.nonnegative_family_bound S (κ := Unit) (e := fun x : Unit × σ => x.2)
    (fun x y h => Prod.ext (Subsingleton.elim _ _) h) (A := fun _ => s) (fun _ => hs)
    (fun _ _ _ => rfl) h_loc_8730.unit hE
  simp only [h_loc_15067] at hgl
  calc matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (witt_lift_matrix_condition W V)
      ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => s) fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (witt_lift_matrix_condition W V) :=
        local_bilinear_form S ha (fun _ => hs) hle h_loc_2252 hV
    _ = matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => s) E) (witt_lift_matrix_condition W V) := by rw [hgl]

end CharP

section Frame

private theorem uniformization_cast_matrix {p : ℕ} [Fact p.Prime] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (g : Matrix σ σ ℤ) (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    siegel_uniformization_1 fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω := by
  have dif_105 : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have h_loc_19317 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [dif_105, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_loc_19317]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_loc_19317] }
  exact hE.comp (uniform_fibers_of_equiv e)

end Frame

section Rat

variable (w : com_125.FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ]

theorem dominated_pair_approximation {sc : RationalUltrascale} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (hle : ∀ α m μ, a α m μ ≤ s m μ)
    (J : ∀ α, w.InvariantPairApproximation sc (q' α) (a α)) (J' : ∀ α, w.InvariantPairApproximation sc (q α) s) (g : Matrix σ σ ℤ)
    (h_loc_5630 : ∀ P ∈ sc.ω.S, IsUnit ((g.det : ℤ) : ZMod (P : ℕ))) {X : ∀ α, characteristic_locus → ZMod (q α)}
    {X' : ∀ α, characteristic_locus → ZMod (q' α)} (hX : siegel_uniformization_1 fun ω α => X α ω) (hX' : siegel_uniformization_1 fun ω α => X' α ω)
    (h_loc_12064 : ∀ α, thi_100 (fun ω => exists_uniform_adjoint_residual_bound (X' α) ω ≠ ∑ β, g α β * exists_uniform_adjoint_residual_bound (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : characteristic_locus → Γ}
    (hV : Loc V) (analytic_polynomial_condition_94 : H V ≤ sc.T) :
    matrix_family_bilinear_form (w.invariant_approximation_element J X') (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ≤
      matrix_family_bilinear_form (w.invariant_approximation_element J' X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) + 1000 * sc.e * sc.T * Fintype.card σ := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have h1 : w.invariant_approximation_element J X' = 0 := by
      unfold FlatUltrafilterModel.invariant_approximation_element prime_power_fiber_scaling_finset_sum
      simp [Finset.univ_eq_empty]
    have h2 : w.invariant_approximation_element J' X = 0 := by
      unfold FlatUltrafilterModel.invariant_approximation_element prime_power_fiber_scaling_finset_sum
      simp [Finset.univ_eq_empty]
    rw [h1, h2]
    simp
  obtain ⟨α₀⟩ := hσ
  have hs : nonnegative_function_family_bound sc.n s := (J' α₀).concatenate_intervals
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have he : 0 < sc.e := sc.ramification_index_pos
  have hτ : 0 < sc.τ := sc.tau_pos
  have h_loc_1361 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_le_2031 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_loc_23778 : 1 ≤ √sc.T := by nlinarith only [h_loc_1361, h_le_2031, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_loc_23778, h_le_2031, h_loc_1361]
  have h_loc_17863 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ^ 2 = H V := local_value_sq_eq hV
  have exists_normalized_inverse_1 : 0 ≤ isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) := matrix_norm_nonneg _
  have exists_bounded_lattice_generators_1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ≤ √sc.T := by nlinarith only [h_loc_17863, analytic_polynomial_condition_94, h_loc_1361, exists_normalized_inverse_1, h_le_2031]
  have lie_103 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨δ, h_arg_4088⟩ : ∃ d : ℝ, d = 66 * (Fintype.card σ : ℝ) * sc.e * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) :=
    ⟨_, rfl⟩
  have hδ : 0 ≤ δ := by rw [h_arg_4088]; positivity
  have hA := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.LocalMeasureComparison_1.uniform_residue_card_bound w J hX' hN
  have hB := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.LocalMeasureComparison_1.uniform_residue_card_bound w J' hX hN
  have hP : sc.ω.hol_101 (1 / 4) fun P =>
      ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω α => E α ω) →
        (∀ α, thi_100 (fun ω => E α ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X α)) ω) ≤ sc.τ) →
        matrix_family_bilinear_form (w.A.map_105 P (w.invariant_approximation_element J X')) (witt_lift_matrix_condition (w.A.res P) V) ≤
          1 * matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n s (E α)) (witt_lift_matrix_condition (w.A.res P) V) + δ := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hA hB) (by norm_num) ?_
    rintro P h_loc_14536 ⟨h_loc_6093, h_loc_24806⟩ E h_loc_22855 h_loc_18923
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P h_loc_14536
    obtain ⟨Ê, h_arg_13222, h_arg_100, h_arg_828⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.LocalMeasureComparison_1.uniform_residue_family g h_loc_14536 hX h_loc_12064 hq
    obtain ⟨G, hG⟩ : ∃ G : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
        G = fun α ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) α := ⟨_, rfl⟩
    have h_loc_17460 : siegel_uniformization_1 fun ω α => G α ω := by
      rw [hG]
      exact uniformization_cast_matrix g (h_loc_5630 P h_loc_14536) h_arg_13222
    have h_loc_10555 : ∀ α, thi_100 (fun ω => G α ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X' α)) ω) ≤ sc.τ := by
      rw [hG]
      exact h_arg_828
    have h_loc_4762 : ∀ α, thi_100 (fun ω => Ê α ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X α)) ω) ≤ sc.τ := fun α =>
      (h_arg_100 α).trans (by linarith)
    have d1 := h_loc_6093 G h_loc_17460 h_loc_10555
    have d2 := h_loc_24806 Ê h_arg_13222 h_loc_4762
    have d3 := h_loc_24806 E h_loc_22855 h_loc_18923
    have hrf : w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) = witt_lift_matrix_condition (w.A.res P) V := residue_map_valuation_matrix P hV
    have h_loc_19679 : isi_100 (witt_lift_matrix_condition (w.A.res P) V) = isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) := by
      rw [← hrf, DenseRationalPlaceSystem.integrality_test_map_residue]
    have h_loc_24499 : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (G α)) =
        (w.core P).exi_102 (homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n a fun ω =>
          g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) := by
      rw [hG]
      simp only [FlatUltrafilterModel.con_100, dif_pos h7, homogeneous_mem_span_of_degree_gt, com_125.map_finset_sum_2]
    have h_mem_621 : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n s (Ê α)) =
        (w.core P).exi_102 (homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun _ => s) fun ω β => Ê β ω) := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7, homogeneous_mem_span_of_degree_gt, com_125.map_finset_sum_2]
    have hmono := unit_det_residue_transform (w.sys P h7) (fun α => (J α).concatenate_intervals) hs hle g (h_loc_5630 P h_loc_14536) h_arg_13222 hV
    have h_loc_11765 : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (G α)) (witt_lift_matrix_condition (w.A.res P) V) ≤
        matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n s (Ê α)) (witt_lift_matrix_condition (w.A.res P) V) := by
      rw [h_loc_24499, h_mem_621, ← (w.core P).map_valuation_matrix_of_loc hV, ((w.core P).preserves_pairing_and_invariant _ _).1, ((w.core P).preserves_pairing_and_invariant _ _).1]
      exact hmono
    have L : ∀ x y : (w.A.res P).M.F, matrix_family_bilinear_form x (witt_lift_matrix_condition (w.A.res P) V) ≤
        matrix_family_bilinear_form y (witt_lift_matrix_condition (w.A.res P) V) + isi_100 (witt_lift_matrix_condition (w.A.res P) V) * dist x y := fun x y => by
      have h1 := pairing_sub_le_dist_mul_norm (witt_lift_matrix_condition (w.A.res P) V) x y
      rw [MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition (w.A.res P) V), MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition (w.A.res P) V)] at h1
      exact sub_le_iff_le_add'.mp h1
    have l1 := L (w.A.map_105 P (w.invariant_approximation_element J X')) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (G α))
    have exists_square_decomposition_of_quartic := L (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n s (Ê α)) (w.A.map_105 P (w.invariant_approximation_element J' X))
    have exi_119 := L (w.A.map_105 P (w.invariant_approximation_element J' X)) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n s (E α))
    rw [h_loc_19679] at l1 exists_square_decomposition_of_quartic exi_119
    rw [dist_comm] at exists_square_decomposition_of_quartic
    have m1 := mul_le_mul_of_nonneg_left d1 exists_normalized_inverse_1
    have dot_product_singleton_words := mul_le_mul_of_nonneg_left d2 exists_normalized_inverse_1
    have ad_cube_apply_eq_ad_apply := mul_le_mul_of_nonneg_left d3 exists_normalized_inverse_1
    rw [h_arg_4088]
    nlinarith only [l1, exists_square_decomposition_of_quartic, exi_119, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, h_loc_11765]
  have key := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.LocalMeasureComparison_1.uniform_modulus_card_bound w J' hX hq hN hV analytic_polynomial_condition_94 (w.invariant_approximation_element J X') zero_le_one hδ hP
  have hb : (Fintype.card σ : ℝ) * sc.e * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ≤ (Fintype.card σ : ℝ) * sc.e * sc.T :=
    mul_le_mul_of_nonneg_left (exists_bounded_lattice_generators_1.trans hsq) (by positivity)
  have hp : 0 ≤ sc.e * sc.T * (Fintype.card σ : ℝ) := by positivity
  rw [h_arg_4088] at key
  nlinarith only [key, hb, hp]

end Rat

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization
