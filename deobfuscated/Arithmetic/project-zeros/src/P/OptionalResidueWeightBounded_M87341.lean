module
public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
import P.BoundedThetaMeasureWitness_M80052
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789
import P.MatrixFactorZero_M50049
import P.UniformizationRowSum_M79874
import P.HomogeneousFormBound_M62594
import P.DistTranslateScaledSum_M08575
import P.InvFunApplyProjectiveLift_M51185
import P.PrimePowPos_M23016
import P.AdjointRelationOfTraceSqEq_M88747
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.ExistsColumnChoiceForDetProduct_M70893
import P.SiegelUniformizationCompEquiv_M13429
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
open ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

section h_arg_282
open Ari_102.Pri_101

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
variable {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem bounded_residual_family (hfm : Measurable f) (pairing_neg_left : ∀ μ, f μ ≤ n) : com_125.nonnegative_function_family_bound n (IsSaturated_1.algebraic_independent_of_adjoin_eq_top f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
    split_ifs <;> simp
  · unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := pairing_neg_left μ
    simp only [IsSaturated_1.algebraic_independent_of_adjoin_eq_top, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem bounded_family_smul_2 {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (t : ℝ≥0) :
    com_125.nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem smul_sign_order_data_apply {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • IsSaturated_1.sign_order_data_of_coefficients c f) i = (t * (c i : ℝ≥0)) • IsSaturated_1.algebraic_independent_of_adjoin_eq_top f := by
  funext j μ
  simp [IsSaturated_1.sign_order_data_of_coefficients, nsmul_eq_mul, mul_assoc]

private theorem sign_order_condition_smul (hfm : Measurable f) (pairing_neg_left : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    sign_order_condition_1 n (t • IsSaturated_1.sign_order_data_of_coefficients c f) := fun i => by
  rw [smul_sign_order_data_apply]
  exact bounded_family_smul_2 (bounded_residual_family hfm pairing_neg_left) _

private theorem smul_sign_order_data_le {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • IsSaturated_1.sign_order_data_of_coefficients c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [smul_sign_order_data_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private def residue_vector_equiv {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := exists_unique_power_series_lift s x
  invFun x := exists_unique_power_series_lift (-s) x
  left_inv x := by simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, neg_add_cancel, matrix_factor_zero, Matrix.one_mulVec]
  right_inv x := by simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, add_neg_cancel, matrix_factor_zero, Matrix.one_mulVec]

private theorem optional_residue_weight_bounded {q : ℕ} {a : SignOrderData q} (ha : sign_order_condition_1 n a) {Z : characteristic_locus → Fin (q + 1) → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 Z) (u : marked_geometric_fiber) : bou_100 Z (optional_residue_weight S n a Z u) := by
  cases u with
  | none => exact com_125.Cone.bounded_parameter_of_uniform S (fun i => ha _) int_109
  | some w =>
    exact (com_125.Cone.bounded_parameter_of_uniform S ha (witt_coefficient_submodule_membership.uniformization_int_smul int_109 _)).mono fun ω ω' h => by simp only [h]

private theorem optional_residue_weight_add {q : ℕ} {a : SignOrderData q} (ha : sign_order_condition_1 n a) {ϱ : ℝ≥0} (h_loc_1054 : ∀ i, ∀ μ ∈ ima_100 p, a i 0 μ ≤ ϱ)
    {E E' : characteristic_locus → Fin (q + 1) → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) (u : marked_geometric_fiber) :
    optional_residue_weight S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • witt_lift_matrix_condition W E' = optional_residue_weight S n a E u ⊞₂ ϱ • witt_lift_matrix_condition W E' := by
  cases u with
  | none => exact com_125.Cone.family_le_scaled_matrix S (fun i => ha _) (fun i μ hμ => h_loc_1054 _ μ hμ) E E' hE
  | some w =>
    have hU : siegel_uniformization_1 (exi_114 (fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E ω)) fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E' ω)) :=
      PrimeAverages.uniformization_comp hE (uniform_fibers_of_equiv (residue_vector_equiv (q := q) (w : ZMod (p ^ n))))
        (uniform_fibers_of_equiv (residue_vector_equiv (q := q) (w : ZMod (p ^ n))))
    have hL := com_125.Cone.family_le_scaled_matrix S ha h_loc_1054 _ _ hU
    have hF : witt_lift_matrix_condition W (fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E' ω)) = witt_lift_matrix_condition W E' :=
      valuation_matrix_eq_of_same_fibers (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (residue_vector_equiv (q := q) (w : ZMod (p ^ n))).injective h
    have log_height_add_le_of_finrank_le : (fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E ω) + exists_unique_power_series_lift (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • witt_lift_matrix_condition W E' =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • witt_lift_matrix_condition W E'
    rw [log_height_add_le_of_finrank_le, ← hF]
    exact hL

private theorem bounded_family_of_indep {Γ Δ : Type} [Fintype Δ] {T : characteristic_locus → Δ} (hT : siegel_uniformization_1 T) {X : characteristic_locus → Γ} (hi : Indep T X)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, bou_100 X (y v))
    (a : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    real_place_factor p N (fun v => y v ⊞₂ a v • witt_lift_matrix_condition W T) s = real_place_factor p N y s ⊞₂ (∑ v ∈ N, a v) • witt_lift_matrix_condition W T := by
  obtain ⟨B, hB, hoff⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hT hi
  rw [← hB.top]
  have hk : ∀ v ∈ N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p), Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) (y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) := by
    intro v wed_100
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
    rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective w]
    exact FilteredNilpotentGenerators.local_affine_relation ((hy w hw).exists_common_exceptional_integer hoff)
  have h := finite_modification_add_smul p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (FilteredNilpotentGenerators.adj_100 B) hk
    (fun v => a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))
  have hsum : ∑ v ∈ N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p), a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) = ∑ v ∈ N, a v := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun w _ => by rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective w]
  rw [hsum] at h
  exact h

private theorem marked_values_ne : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)) ∧
    marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none ∧ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem sum_projective_residues {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ IsSaturated_1.projective_residue_finset p, φ v = φ (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1))) + φ (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2))) + φ (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := marked_values_ne (p := p)
  unfold IsSaturated_1.projective_residue_finset
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem theta_triple_profile_bounded {q : ℕ} {t₁ t₂ t₃ : SignOrderData q} (h₁ : sign_order_condition_1 n t₁) (h₂ : sign_order_condition_1 n t₂) (h₃ : sign_order_condition_1 n t₃)
    {Z : characteristic_locus → Fin (q + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (v : OnePoint (ZMod p)) :
    bou_100 Z (IsSaturated_1.theta_triple_profile S n t₁ t₂ t₃ Z v) := by
  unfold IsSaturated_1.theta_triple_profile
  split_ifs
  · exact optional_residue_weight_bounded S h₃ int_109 _
  · exact optional_residue_weight_bounded S h₂ int_109 _
  · exact optional_residue_weight_bounded S h₁ int_109 _

private theorem valuation_factor_bound (hϖ : 0 < ϖ) (hfm : Measurable f) (pairing_neg_left : ∀ μ, f μ ≤ n) (r : ℕ) :
    observable_family_close 0 (IsSaturated_1.exists_congruent_factor S n ϖ 0 r f) fun Z => ((4 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition W Z := by
  classical
  intro E E' hE
  have hT₁ := sign_order_condition_smul hfm pairing_neg_left (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) ϖ
  have hT₃ := sign_order_condition_smul hfm pairing_neg_left (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ ima_100 p, (ϖ • IsSaturated_1.sign_order_data_of_coefficients (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((0 : ℕ) : ℝ≥0) := fun i μ _ => smul_sign_order_data_le _ _ (fun i => by omega) ϖ i μ
  have h_mem_2249 : ∀ i, ∀ μ ∈ ima_100 p, (ϖ • IsSaturated_1.sign_order_data_of_coefficients (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => smul_sign_order_data_le _ _ (fun i => by omega) ϖ i μ
  have hS : siegel_uniformization_1 (exi_114 (fun ω => E ω + E' ω) E') := PrimeAverages.uniformization_add_left hE
  have hT : siegel_uniformization_1 E' := FiniteMeasureModels.uniformization_right hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (FiniteAverages.indep_of_joint_uniformization hS).symm
  have hi₀ : Indep E' E := (FiniteAverages.indep_of_joint_uniformization hE).symm
  have hu₁ : siegel_uniformization_1 fun ω => E ω + E' ω := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hS
  have h_mem_1062 : siegel_uniformization_1 E := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := marked_values_ne (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((0 : ℕ) : ℝ≥0)
  let L := IsSaturated_1.theta_triple_profile S n (ϖ • IsSaturated_1.sign_order_data_of_coefficients (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • IsSaturated_1.sign_order_data_of_coefficients (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • IsSaturated_1.sign_order_data_of_coefficients (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f)
  have outside_exceptional_primes : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • witt_lift_matrix_condition W E' = L E v ⊞₂ c v • witt_lift_matrix_condition W E' := by
    intro v
    dsimp only [L, c]
    unfold IsSaturated_1.theta_triple_profile
    split_ifs
    · exact optional_residue_weight_add S hT₃ h_mem_2249 hE _
    · exact optional_residue_weight_add S hT₁ hb₁ hE _
    · exact optional_residue_weight_add S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ IsSaturated_1.projective_residue_finset p, c v = ϖ * ((4 * r : ℕ) : ℝ≥0) := by
    rw [sum_projective_residues]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := bounded_family_of_indep hT hi₁ (IsSaturated_1.projective_residue_finset p) (L fun ω => E ω + E' ω)
    (fun v _ => theta_triple_profile_bounded S hT₁ hT₁ hT₃ hu₁ v) c (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))
  have k₀ := bounded_family_of_indep hT hi₀ (IsSaturated_1.projective_residue_finset p) (L E) (fun v _ => theta_triple_profile_bounded S hT₁ hT₁ hT₃ h_mem_1062 v) c
    (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))
  rw [hsum] at k₁ k₀
  have key : real_place_factor p (IsSaturated_1.projective_residue_finset p) (L fun ω => E ω + E' ω) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)) ⊞₂
      (ϖ * ((4 * r : ℕ) : ℝ≥0)) • witt_lift_matrix_condition W E' =
      real_place_factor p (IsSaturated_1.projective_residue_finset p) (L E) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)) ⊞₂ (ϖ * ((4 * r : ℕ) : ℝ≥0)) • witt_lift_matrix_condition W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => real_place_factor p (IsSaturated_1.projective_residue_finset p) z (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))) (funext outside_exceptional_primes)
  have hF : ((4 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition W E' = ϖ⁻¹ • ((ϖ * ((4 * r : ℕ) : ℝ≥0)) • witt_lift_matrix_condition W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • real_place_factor p (IsSaturated_1.projective_residue_finset p) (L fun ω => E ω + E' ω) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition W E') (ϖ⁻¹ • real_place_factor p (IsSaturated_1.projective_residue_finset p) (L E) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition W E') ≤ 0
  rw [hF, ← smul_metric_cone_box, ← smul_metric_cone_box, key, dist_self]

end h_arg_282



theorem power_le_scale : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ i₁ kl linear_approximation_filter : ℕ, sc.ω.hol_101 (prime_power_residue_family_condition.neg_mul_error_bound sc 6) fun P =>
        observable_family_close (prime_power_residue_family_condition.neg_mul_error_bound sc 6) (ultrafilter_prime_weight sc.n ϖ 0 r g f P) (prime_power_coordinate_1 (w := w) r 0 r sc.n g i₁ kl linear_approximation_filter P) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc g _ _ _ _ Θ r _ hrn _ _ _ _ _ _ ϖ i₀ _ hϖ f pairing_neg_left hft i₁ kl linear_approximation_filter
  have h_lt_46 : 0 < ϖ := by
    have h0 : (0 : ℝ) < ϖ := by
      rw [hϖ]
      have := g.beta_condition
      positivity
    exact_mod_cast h0
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.tendsto_centered_value_log i → μ ∈ g.tendsto_centered_value_log j → i = j := by
    intro i j μ hi hj
    by_contra eva_108
    rcases Nat.lt_or_gt_of_ne eva_108 with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.beta_condition.le
        · exact g.inv_sq_pos.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.beta_condition.le
        · exact g.inv_sq_pos.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  have h_le_7658 : ∀ μ, ball_scale_bound_1 g f μ ≤ sc.n := by
    intro μ
    unfold ball_scale_bound_1
    by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i, h_loc_21171, hμ⟩ := hex
      rw [Finset.sum_eq_single_of_mem i h_loc_21171 fun j _ hji => if_neg fun h_loc_6509 => hji (hdisj j i μ h_loc_6509 hμ)]
      rw [if_pos hμ]
      exact pairing_neg_left i
    · push_neg at hex
      rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
      exact Nat.zero_le _
  have hfm : Measurable (ball_scale_bound_1 g f) := by
    unfold ball_scale_bound_1
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
  have hlo_101 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _
  have key : ∀ P : Nat.Primes, observable_family_close (prime_power_residue_family_condition.neg_mul_error_bound sc 6) (ultrafilter_prime_weight sc.n ϖ 0 r g f P) (prime_power_coordinate_1 (w := w) r 0 r sc.n g i₁ kl linear_approximation_filter P) := by
    intro P
    by_cases h : 7 ≤ (P : ℕ)
    · intro E E' hE
      let e : (Unit × Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
        Equiv.arrowCongr (Equiv.punitProd (Fin (0 + 1))) (Equiv.refl _)
      have int_109 : siegel_uniformization_1 (exi_114 (fun ω (i : Fin (0 + 1)) => E ω ((), i)) fun ω i => E' ω ((), i)) :=
        PrimeAverages.uniformization_comp hE (uniform_fibers_of_equiv e) (uniform_fibers_of_equiv e)
      have hZ' : siegel_uniformization_1 fun ω (i : Fin (0 + 1)) => E' ω ((), i) := FiniteMeasureModels.uniformization_right int_109
      have h0 := valuation_factor_bound (w.sys P h) h_lt_46 hfm h_le_7658 r _ _ int_109
      have hst : ∀ _ : Fin (0 + 1), com_125.nonnegative_function_family_bound sc.n (com_125.Cone.pri_103 sc.n (1 : ℝ → ℝ≥0)) := by
        intro _
        refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · unfold com_125.Cone.pri_103
          split_ifs
          · exact measurable_const
          · exact measurable_const
        · unfold com_125.Cone.pri_103
          split_ifs <;> simp
        · unfold com_125.Cone.pri_103
          split_ifs <;> simp <;> omega
        · unfold com_125.Cone.pri_103
          rw [if_neg (by omega)]
      have hb : ∀ F : characteristic_locus → Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 F →
          com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h) sc.n (bilinear_operation_bound r 0 r sc.n g i₁ kl linear_approximation_filter) F =
            ((4 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition (w.core P).W' F := by
        intro F hF
        have h_loc_1268 : bilinear_operation_bound r 0 r sc.n g i₁ kl linear_approximation_filter =
            ((4 * r : ℕ) : ℝ≥0) • fun _ : Fin (0 + 1) => com_125.Cone.pri_103 sc.n (1 : ℝ → ℝ≥0) := by
          funext i j μ
          have h_loc_16838 : 5 * r - r = 4 * r := by omega
          simp only [bilinear_operation_bound, com_125.Cone.pri_103, Pi.smul_apply, smul_eq_mul, h_loc_16838]
          split_ifs <;> simp
        have hF0 : siegel_uniformization_1 fun ω => F ω 0 := ((joint_iff_marginals_and_independence (E := fun α ω => F ω α)).1 hF).1 0
        rw [h_loc_1268, com_125.Cone.weighted_span_nnreal_smul _ hst _ hF]
        congr 1
        have hu : (Finset.univ : Finset (Fin (0 + 1))) = {0} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.fin_one_eq_zero i
        simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt]
        rw [hu, finset_sum_character_singleton]
        rw [com_125.Cone.rare_error_matrix_condition _ w.exists_int_of_linear_tests le_rfl hF0]
        refine valuation_matrix_eq_of_same_fibers (fun ω ω' hω => ?_) fun ω ω' hω => ?_
        · simp only [Function.comp, hω]
        · funext i
          have hi : i = 0 := Fin.fin_one_eq_zero i
          subst hi
          simpa [Function.comp, dist_le_of_rare_residue_error, ZMod.natCast_zmod_val] using hω
      simp only [ultrafilter_prime_weight, prime_power_coordinate_1, h, ↓reduceDIte]
      rw [hb _ hZ']
      exact h0.trans hlo_101
    · intro E E' _
      simp only [ultrafilter_prime_weight, prime_power_coordinate_1, h, ↓reduceDIte]
      rw [dist_self]
      exact hlo_101
  unfold indexed_polynomial_family_parameter_condition.hol_101
  rw [Finset.filter_false_of_mem fun P _ => not_not.2 (key P), Finset.sum_empty]
  exact hlo_101

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
