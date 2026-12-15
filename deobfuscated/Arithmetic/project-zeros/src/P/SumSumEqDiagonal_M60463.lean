module
public import P.ProjectiveResidueClass_M50558
public import P.BoundedParameterSetZero_M18810
public import P.WeightedPrimeComponentEq_M13231
public import P.PairingResidueWeights_M05742
public import P.MinReflectionLeCenter_M57608
public import P.UniformizationRowSum_M01645
public import P.RealPlaceFactorCongr_M90316
public import P.MatrixFamilyPairingComm_M10674
public import P.PolynomialExpressionBoundMapOfMonomial_M47207
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.EventFunctionalMono_M01722

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeIntegrals_3

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}

theorem measurable_tail_estimate_1 (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {norm_kronecker_eq_mul : ℝ≥0} {J : Set ℝ}
    (blo_104 : MeasurableSet J) (h_loc_8545 : J ⊆ Set.Ici (2 * (norm_kronecker_eq_mul : ℝ)) ∩ ima_100 p) :
    dist (real_place_factor p (projective_residues_1 p) (fun x => optional_residue_weight S n ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) •
        sign_order_data r n (J.indicator fun _ => (1 : ℝ≥0))) Z (faithful_killing_representation (projective_residue_class p x))) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)))
      (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) =>
        (norm_kronecker_eq_mul * r) • com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0))) Z) ^ 2 ≤
      (r + 1) * r ^ 2 * n * Real.log p := by
  classical
  set I : ℝ := pri_101 p (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0)))
    (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set z : OnePoint (ZMod p) → W.M.F := fun x => optional_residue_weight S n ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) •
    sign_order_data r n (J.indicator fun _ => (1 : ℝ≥0))) Z (faithful_killing_representation (projective_residue_class p x)) with hz
  set X := com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) =>
    (norm_kronecker_eq_mul * r) • com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0))) Z with hX
  set s := marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)
  have h1 := measurable_interval_prime_weight_bound S hW hn hp int_109 blo_104 h_loc_8545 (Z' := fun _ : characteristic_locus => ()) (ResidueSums.indep_const_of_loc int_109.1)
    (y := fun _ => 0) (fun _ _ => ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) s
  simp only [MetricCone.box_zero_eq_top, ContinuousMeasureTheory_1.finite_point_modification_zero_1, MetricCone.prime_local_map_zero] at h1
  have h3 : n * norm_kronecker_eq_mul ^ 2 * r * I * 2 * (r * (r + 1) / 2) ≤ matrix_family_bilinear_form (real_place_factor p (projective_residues_1 p) z s) X := by
    refine le_trans (le_of_eq ?_) (sum_pairing_le_place_factor (projective_residues_1 p) z s X)
    rw [Finset.sum_congr rfl fun x _ => residue_weight_indicator_norm_bound S blo_104 int_109 _ norm_kronecker_eq_mul _,
      sum_projective_residue_class (fun k => (n : ℝ) * ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling k).toNNReal : ℝ≥0) : ℝ) * norm_kronecker_eq_mul * r * I * (r * (r + 1) / 2))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (exists_weights_sum_two.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, exists_weights_sum_two.2]
    ring
  rw [MetricCone.dist_sq_eq_symm_integral, ← MetricCone.pairing_self_eq_norm_sq X, hX, prime_component_projection_sum S blo_104 int_109 norm_kronecker_eq_mul]
  push_cast at h1 h3 ⊢
  nlinarith

private theorem sum_sum_eq_diagonal {κ : ℕ} (f : Fin κ → Fin κ → ℝ) (hf : ∀ k l, k ≠ l → f k l = 0) :
    ∑ k, ∑ l, f k l = ∑ k, f k k :=
  Finset.sum_congr rfl fun k _ =>
    Finset.sum_eq_single k (fun l _ hl => hf k l (Ne.symm hl)) (by simp)

theorem measurable_interval_bound (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {norm_kronecker_eq_mul : ℝ≥0} {J : Set ℝ}
    (blo_104 : MeasurableSet J) (h_loc_8545 : J ⊆ Set.Ici (2 * (norm_kronecker_eq_mul : ℝ)) ∩ ima_100 p) :
    dist (real_place_factor p (projective_residues_1 p) (fun x => prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
        optional_residue_weight S n ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) • sign_order_data r n (J.indicator fun _ => (1 : ℝ≥0)))
          (fun ω => Z ω k) (faithful_killing_representation (projective_residue_class p x))) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) =>
        (norm_kronecker_eq_mul * r) • com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0))) fun ω => Z ω k) ^ 2 ≤
      κ * ((r + 1) * r ^ 2 * n * Real.log p) := by
  classical
  set I : ℝ := pri_101 p (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0)))
    (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set c : SignOrderData r := fun _ => (norm_kronecker_eq_mul * r) • com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0)) with hc
  have h_loc_6340 : sign_order_condition_1 n c := fun _ => scaled_component_bound blo_104 _
  have h_lt_1098 : ∀ k, siegel_uniformization_1 fun ω => Z ω k := fun k => ((joint_iff_marginals_and_independence (E := fun k ω => Z ω k)).1 int_109).1 k
  set L : Fin κ → OnePoint (ZMod p) → W.M.F := fun k x =>
    optional_residue_weight S n ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) • sign_order_data r n (J.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (faithful_killing_representation (projective_residue_class p x)) with hL
  set h_loc_24608 : Fin κ → W.M.F := fun k => com_125.Cone.homogeneous_mem_span_of_degree_gt S n c fun ω => Z ω k with h_loc_3096
  set s0 := marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)
  choose ℒ h_arg_13434 hmem h_loc_2977 using fun w => exists_residue_weight_cone S int_109 w
  have h_loc_4551 : ∀ k w, h_loc_24608 k = optional_residue_weight S n c (fun ω => Z ω k) w := fun k w =>
    (residue_weight_eq_of_constant_order S h_loc_6340 (fun _ => rfl) (h_lt_1098 k) w).symm
  have h_mem_883 : ∀ k x, L k x ∈ ℒ (faithful_killing_representation (projective_residue_class p x)) := fun k x => hmem _ _ (sign_order_smul_indicator blo_104 _) k
  have h_mem_223 : ∀ k w, h_loc_24608 k ∈ ℒ w := fun k w => by rw [h_loc_4551 k w]; exact hmem w c h_loc_6340 k
  set B : ℝ := n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * norm_kronecker_eq_mul) ^ 2 * I) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ I := by
      rw [hI, ← integral_square_eq_prime_profile_pairing]
      exact setIntegral_nonneg com_125.Cone.mea_101 fun μ _ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    positivity
  have hnorm : ∀ t : Finset (Fin κ),
      isi_100 (real_place_factor p (projective_residues_1 p) (fun x => prime_power_fiber_scaling_finset_sum t fun k => L k x) s0) ^ 2 ≤ t.card * B := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simp only [sum_character_empty, ContinuousMeasureTheory_1.finite_point_modification_zero_1, MetricCone.prime_local_map_zero, Finset.card_empty]
      simp
    · intro a t ha ih
      have hsplit : (fun x => prime_power_fiber_scaling_finset_sum (insert a t) fun k => L k x) =
          fun x => L a x ⊞₂ prime_power_fiber_scaling_finset_sum t fun k => L k x := by
        funext x
        exact uniformized_polar_family_bound (h_arg_13434 (faithful_killing_representation (projective_residue_class p x))) ha fun k _ => h_mem_883 k x
      have hind : Indep (fun ω => Z ω a) fun ω (k : t) => Z ω k :=
        siegel_uniformization_1.indep_of_distinct_indices (E := fun k ω => Z ω k) int_109 (i := Subtype.val) fun k h => ha (h ▸ k.2)
      have hfix : ∀ v ∈ projective_residues_1 p, bou_100 (fun ω (k : t) => Z ω k) (prime_power_fiber_scaling_finset_sum t fun k => L k v) := by
        intro v _ g hg
        rw [smul_finset_sum_character_1]
        refine finset_sum_character_congr_1 fun k hk => ?_
        refine bou_100.mono (bounded_optional_residue_weight S (sign_order_smul_indicator blo_104 _) (h_lt_1098 k) _) (fun ω ω' h => ?_) g hg
        exact congrFun h ⟨k, hk⟩
      have h := measurable_interval_prime_weight_bound S hW hn hp (h_lt_1098 a) blo_104 h_loc_8545 hind hfix s0
      rw [hsplit, Finset.card_insert_of_notMem ha]
      calc isi_100 (real_place_factor p (projective_residues_1 p) (fun x => L a x ⊞₂ prime_power_fiber_scaling_finset_sum t fun k => L k x) s0) ^ 2
          ≤ B + isi_100 (real_place_factor p (projective_residues_1 p) (fun x => prime_power_fiber_scaling_finset_sum t fun k => L k x) s0) ^ 2 := h
        _ ≤ ((t.card + 1 : ℕ) : ℝ) * B := by push_cast; nlinarith [ih]
  have hX2 : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ h_loc_24608) (prime_power_fiber_scaling_finset_sum Finset.univ h_loc_24608) =
      κ * ((r + 1) * (n * (((r : ℝ) * norm_kronecker_eq_mul) ^ 2 * I))) := by
    rw [(h_arg_13434 (faithful_killing_representation 0)).exists_compatible_parameter_fibers (fun k _ => h_mem_223 k _) (fun k _ => h_mem_223 k _),
      sum_sum_eq_diagonal _ fun k l exists_compatible_local_transform => by rw [h_loc_4551 k (faithful_killing_representation 0), h_loc_4551 l (faithful_killing_representation 0)]; exact h_loc_2977 _ c c h_loc_6340 h_loc_6340 k l exists_compatible_local_transform]
    simp only [h_loc_3096, hc, prime_component_projection_sum S blo_104 (h_lt_1098 _) norm_kronecker_eq_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have h_loc_19887 : ∀ x, matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun k => L k x) (prime_power_fiber_scaling_finset_sum Finset.univ h_loc_24608) =
      κ * (n * (norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal : ℝ≥0) * norm_kronecker_eq_mul * r * I * (r * (r + 1) / 2)) := fun x => by
    rw [(h_arg_13434 (faithful_killing_representation (projective_residue_class p x))).exists_compatible_parameter_fibers (fun k _ => h_mem_883 k x) (fun k _ => h_mem_223 k _),
      sum_sum_eq_diagonal _ fun k l exists_compatible_local_transform => by
        rw [h_loc_4551 l (faithful_killing_representation (projective_residue_class p x))]; exact h_loc_2977 _ _ c (sign_order_smul_indicator blo_104 _) h_loc_6340 k l exists_compatible_local_transform]
    simp only [hL, h_loc_3096, hc, residue_weight_indicator_norm_bound S blo_104 (h_lt_1098 _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have h3 : κ * (n * norm_kronecker_eq_mul ^ 2 * r * I * 2 * (r * (r + 1) / 2)) ≤
      matrix_family_bilinear_form (real_place_factor p (projective_residues_1 p) (fun x => prime_power_fiber_scaling_finset_sum Finset.univ fun k => L k x) s0) (prime_power_fiber_scaling_finset_sum Finset.univ h_loc_24608) := by
    refine le_trans (le_of_eq ?_) (sum_pairing_le_place_factor (projective_residues_1 p) _ s0 _)
    rw [Finset.sum_congr rfl fun x _ => h_loc_19887 x, sum_projective_residue_class (fun k => (κ : ℝ) *
      (n * ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling k).toNNReal : ℝ≥0) : ℝ) * norm_kronecker_eq_mul * r * I * (r * (r + 1) / 2)))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (exists_weights_sum_two.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, exists_weights_sum_two.2]
    ring
  have h1 := hnorm Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [MetricCone.dist_sq_eq_symm_integral, ← MetricCone.pairing_self_eq_norm_sq (prime_power_fiber_scaling_finset_sum Finset.univ h_loc_24608), hX2]
  push_cast at h1 h3 ⊢
  nlinarith

end ExtendedRiemannHypothesis_1.Filter
