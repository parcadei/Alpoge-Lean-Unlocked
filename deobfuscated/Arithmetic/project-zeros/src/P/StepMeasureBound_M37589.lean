module
public import P.ExistsUniformLocalConstant_M92711
public import P.FiniteFiberMapEqModification_M81457
public import P.SubmodulePreorder_M44948
public import P.EqOfSquareCornerBounds_M47320
public import P.IntegralityInvariantUnderModification_M41177
public import P.MatrixFamilyPairingComm_M10674
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.ExistsRescaledParameterBounds_M35835

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalPrimeMeasure_2.bounded_finset_prod_of_bounded
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 M}

theorem eq_of_prime_power_error {a b K : ℝ} (h : ∀ D : ℕ, |a - b| ≤ K / (p : ℝ) ^ D) : a = b := by
  have lim := ExtendedRiemannHypothesis_1.PrimeReduction_3.prime_measure_square_corner_bounds.tendsto_div_qparam_pow p K
  have h0 : |a - b| ≤ 0 := ge_of_tendsto' lim h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

theorem norm_smul_eq_of_isometry {L : Type*} [CompleteValuedLattice L] (e : lattice_automorphism_subgroup L) (x : Mri_100 L) : isi_100 (e • x) = isi_100 x := by
  have h := lattice_automorphism_subgroup.bilinear_form_smul_invariant e x x
  rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 h

theorem step_measure_bound (measure_singleton_zero : ∀ a, N.up.exists_computable_theta_level {a} = 0) (h_le_634 : N.up.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_1758 : N.exi_145.mul_volume_ball_le_lintegral_of_circle_average = 0)
    {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥)
    {C : ℝ≥0} (h_lt_213 : 0 < C)
    (h_loc_19040 : ∀ s : (padic_matrix_set_transform p)ˣ, (s : padic_matrix_set_transform p) ≠ 1 → ∀ D : ℕ,
      Ari_102.Pri_101.SquareCornerBounds ((linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up (C⁻¹ • y) N.exi_145)).exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
        (unit_action_hom (N.tor p D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D)) :
    isi_100 (linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up (C⁻¹ • y) N.exi_145)) = isi_100 (C⁻¹ • y) ∧
      matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ N.up) (linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up (C⁻¹ • y) N.exi_145)) = matrix_family_bilinear_form N.up (C⁻¹ • y) ∧
      matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ N.exi_145) (linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up (C⁻¹ • y) N.exi_145)) = matrix_family_bilinear_form N.exi_145 (C⁻¹ • y) := by
  classical
  set w : M.F := C⁻¹ • y with hw
  set h := linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up w N.exi_145) with hh
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h_loc_2611 : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by linarith) D
  obtain ⟨m, -, hdist⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ s : (padic_matrix_set_transform p)ˣ, (s : padic_matrix_set_transform p) ≠ 1 → ∀ D : ℕ,
      dist (h.exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) (unit_action_hom (N.tor p D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s))⁻¹ • w)
        ≤ 3 / (p : ℝ) ^ D * m :=
    ⟨_, Real.sqrt_nonneg _, fun s hs D =>
      ExtendedRiemannHypothesis_1.PrimeReduction_3.prime_measure_square_corner_bounds.dist_le_of_near_nonneg_pairing (div_nonneg (by norm_num) (h_loc_2611 D).le) (h_loc_19040 s hs D)⟩
  have key : ∀ s : (padic_matrix_set_transform p)ˣ, (s : padic_matrix_set_transform p) ≠ 1 → ∀ z : M.F, N.weighted_witt_matrix_condition z →
      matrix_family_bilinear_form z (h.exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) = matrix_family_bilinear_form z w := by
    intro s hs z hz
    refine eq_of_prime_power_error (p := p) (K := isi_100 z * 3 * m) fun D => ?_
    have h1 := pairing_sub_profile_bound z (h.exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
      (unit_action_hom (N.tor p D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s))⁻¹ • w)
    have h2 : matrix_family_bilinear_form z (unit_action_hom (N.tor p D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s))⁻¹ • w) = matrix_family_bilinear_form z w := by
      have := lattice_automorphism_subgroup.bilinear_form_smul_invariant (unit_action_hom (N.tor p D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s))⁻¹) z w
      rwa [ResidueCoordinateRatios.inverse_torus_action_fixed hz] at this
    rw [h2] at h1
    calc |matrix_family_bilinear_form z (h.exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) - matrix_family_bilinear_form z w|
        ≤ isi_100 z * dist (h.exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
          (unit_action_hom (N.tor p D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s))⁻¹ • w) := h1
      _ ≤ isi_100 z * (3 / (p : ℝ) ^ D * m) := mul_le_mul_of_nonneg_left (hdist s hs D) (matrix_norm_nonneg z)
      _ = isi_100 z * 3 * m / (p : ℝ) ^ D := by ring
  have h_loc_6445 : isi_100 h = isi_100 w := by
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (padic_matrix_set_transform p))
    have matrix_comparison_of_local_data : k ≠ 0 := fun e => hk (by simp [e])
    have val_151 : k ≠ 1 := fun e => hk (by simp [e])
    have hs : ((Units.mk0 k matrix_comparison_of_local_data : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) ≠ 1 := by rw [Units.val_mk0]; exact val_151
    refine eq_of_prime_power_error (p := p) (K := 3 * m) fun D => ?_
    rw [← TranscendentalParameter.integrality_invariant_under_modification_1 h (((Units.mk0 k matrix_comparison_of_local_data : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)),
      ← norm_smul_eq_of_isometry (unit_action_hom (N.tor p D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D (Units.mk0 k matrix_comparison_of_local_data)))⁻¹) w]
    calc _ ≤ dist _ _ := abs_dist_sub_le _ _ 0
      _ ≤ 3 / (p : ℝ) ^ D * m := hdist _ hs D
      _ = 3 * m / (p : ℝ) ^ D := by ring
  haveI : Infinite (OnePoint (padic_matrix_set_transform p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hip : ∀ z : M.F, N.weighted_witt_matrix_condition z → matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) h = matrix_family_bilinear_form z w := by
    intro z hz
    have hfin : ({OnePoint.infty, ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))} :
        Set (OnePoint (padic_matrix_set_transform p))).Finite := Set.toFinite _
    have hT := TranscendentalParameter.tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) h
    refine (tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_))
    · filter_upwards [hfin.compl_mem_cofinite] with s hs
      induction s using OnePoint.rec with
      | infty => simp at hs
      | coe k =>
        have matrix_comparison_of_local_data : k ≠ 0 := by rintro rfl; simp at hs
        have val_151 : k ≠ 1 := by rintro rfl; simp at hs
        have hs1 : ((Units.mk0 k matrix_comparison_of_local_data : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) ≠ 1 := by rw [Units.val_mk0]; exact val_151
        have := key (Units.mk0 k matrix_comparison_of_local_data) hs1 z hz
        rw [Units.val_mk0] at this
        rw [TranscendentalParameter.recover_lattice_coordinate]
        exact this.symm
  exact ⟨h_loc_6445, hip N.up (Mri_100.compatible_ring_filtrations.weighted_matrix_condition_self N.adj_100), hip N.exi_145 (Mri_100.compatible_ring_filtrations.weighted_matrix_self N.adj_100)⟩

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalPrimeMeasure_2.bounded_finset_prod_of_bounded
