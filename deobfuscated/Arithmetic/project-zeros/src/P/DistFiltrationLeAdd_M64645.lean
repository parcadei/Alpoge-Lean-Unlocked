module
public import P.ConstantSquareCornerBounds_M88703
public import P.StepMemConfigurationSublattice_M92688
public import P.GeneratedSublatticeComparison_M28359
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.LocalSubgroupBounds_M53369
public import P.IndependentSumMatrixEstimate_M99878
public import P.MatrixFamilyPairingComm_M10674
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.DisjointAverageNormDistBounds_M28661
public import P.PairingSingletonEqIntegral_M11882
import P.DataReindexShift_M26028

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {k : ℕ}

private theorem dist_filtration_le_add (R : ℕ) (a b : w.A.M.F) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R a) (weighted_atlas_transform.filtration_eq_self_of_bounded R b) ≤ dist a b + 2 := by
  have hm : Real.sqrt (paired_integrals_eq_diagonal (w.A.M.Sub Unit)) = 1 := by rw [paired_integrals_unit]; simp
  have ha := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (a.prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
  have hb := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (b.prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
  have hc : dist (a.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (b.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ≤ dist a b := by
    simpa using (Mri_100.lipschitz_scaled_projection (L := w.A.M.Sub Unit) (R : ℝ≥0)).dist_le_mul a b
  rw [hm, mul_one] at ha hb
  unfold weighted_atlas_transform.filtration_eq_self_of_bounded
  refine (dist_triangle4 _ (a.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (b.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) _).trans ?_
  rw [dist_comm _ (a.prime_weight_bound_of_uniform_estimate (R : ℝ≥0))]
  linarith

private theorem step_filtration_eq {J : Finset prime_measure_index} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F J) Unit (u.step t)) (t : ℝ) :
    int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F J) Unit ((weighted_atlas_transform.filtration_eq_self_of_bounded R u).step t) := by
  rw [(weighted_atlas_transform.bounded_integral_filtration_of_element R u).1 t, MatrixSubmodules_1.truncate_step]
  split_ifs
  · exact int_102.GeneratedSublattice.top Unit
  · exact hu _
  · exact int_102.GeneratedSublattice.bot Unit

private theorem nonzero_minor_prime_condition {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
    (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0)
    {p : ℚ × ℚ} (hp : p ≠ 0) {A : characteristic_locus → Γ} {X : characteristic_locus → Δ}
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) (hy' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y' v) R')
    (hs : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, bou_100 A (y v)) (hX : ∀ v, bou_100 X (y' v))
    {I I' : Finset prime_measure_index} (hAI : DependsOn A (I : Set prime_measure_index)) (hXI : DependsOn X (I' : Set prime_measure_index))
    (hd : Disjoint I I') :
    dist ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => y v ⊞₂ y' v) (R + R') hs).exi_107.exi_113 p)
        ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hy).exi_107.exi_113 p ⊞₂ (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y' R' hy').exi_107.exi_113 p) ≤ 10 * k := by
  classical
  have hyI : ∀ v, supported_on_variables I (y v) := fun v => (hA v).supported_on_of_depends_on hAI
  have h_loc_7867 : ∀ v, supported_on_variables I' (y' v) := fun v => (hX v).supported_on_of_depends_on hXI
  choose J u hu blo_104 hw using fun v =>
    FinsetMeasure.step_mem_configuration_sublattice (w := w) (A := I') (hyI v) (ε := 1 / 4) (by norm_num)
  set J₁ := Finset.univ.biUnion J with hJ₁
  choose J' u' hu' hJ' hw' using fun v =>
    FinsetMeasure.step_mem_configuration_sublattice (w := w) (A := I ∪ J₁) (h_loc_7867 v) (ε := 1 / 4) (by norm_num)
  set J₂ := Finset.univ.biUnion J' with h_le_2898
  have h_mem_1514 : ∀ n ∈ J₁, n ∉ I' := by
    intro n hn h_loc_22487
    obtain ⟨v, -, wed_100⟩ := Finset.mem_biUnion.1 hn
    exact Finset.disjoint_left.1 (blo_104 v) wed_100 (Finset.mem_sdiff.2 ⟨h_loc_22487, Finset.disjoint_right.1 hd h_loc_22487⟩)
  have h_loc_19732 : Disjoint J₁ J₂ := by
    refine Finset.disjoint_left.2 fun n hn hn₂ => ?_
    obtain ⟨v, -, wed_100⟩ := Finset.mem_biUnion.1 hn₂
    exact Finset.disjoint_left.1 (hJ' v) wed_100
      (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hn, h_mem_1514 n hn⟩)
  have hw₁ : ∀ v t, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F J₁) Unit ((u v).step t) := fun v t =>
    int_102.GeneratedSublattice.mono (fun U hU => int_102.GeneratedSublattice.gen (residue_model_set_mono (Finset.subset_biUnion_of_mem J (Finset.mem_univ v)) hU))
      (hw v t)
  have hw₂ : ∀ v t, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F J₂) Unit ((u' v).step t) := fun v t =>
    int_102.GeneratedSublattice.mono (fun U hU => int_102.GeneratedSublattice.gen (residue_model_set_mono (Finset.subset_biUnion_of_mem J' (Finset.mem_univ v)) hU))
      (hw' v t)
  set z : Fin k → w.A.M.F := fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (u v) with h_arg_4264
  set z' : Fin k → w.A.M.F := fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R' (u' v) with h_arg_8102
  have hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R := fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R (u v)
  have hz' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z' v) R' := fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R' (u' v)
  have hzs : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v ⊞₂ z' v) (R + R') := fun v => (hz v).box (hz' v)
  have h_lt_573 : ∀ v, dist (y v) (z v) ≤ 9 / 4 := fun v => by
    have h := dist_filtration_le_add R (y v) (u v)
    rw [(hy v).filtration_eq_self_of_bounded] at h
    linarith [hu v]
  have h_le_4805 : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := dist_filtration_le_add R' (y' v) (u' v)
    rw [(hy' v).filtration_eq_self_of_bounded] at h
    linarith [hu' v]
  set E := unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap z R hz with hE
  set E' := unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap z' R' hz' with hle_121
  set E'' := unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z v ⊞₂ z' v) (R + R') hzs with h_loc_129
  have log_height_add_le_of_finrank_le : E''.exi_107.exi_113 p = E.exi_107.exi_113 p ⊞₂ E'.exi_107.exi_113 p :=
    DenseRationalPlaceSystem.generated_sublattice_comparison_1 w.A E E' E'' J₁ J₂ h_loc_19732 (fun v a => step_filtration_eq R (hw₁ v) a)
      (fun v a => step_filtration_eq R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set derivation_y_eq := unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hy with hlo_117
  set h_loc_11471 := unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y' R' hy' with h_loc_16226
  have h1 : dist (D.exi_107.exi_113 p) (E''.exi_107.exi_113 p) ≤ k * (9 / 2) := by
    refine (weighted_atlas_transform.dist_eval_le_sum_dist D E'' rfl p hp).trans ?_
    calc ∑ v, dist (D.z v) (E''.z v) ≤ ∑ _v : Fin k, (9 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (y v ⊞₂ y' v) (z v ⊞₂ z' v) ≤ 9 / 2
          linarith [MetricCone.dist_translate_scaled_sum (y v) (y' v) (z v) (z' v), h_lt_573 v, h_le_4805 v]
      _ = k * (9 / 2) := by simp
  have h2 : dist (E.exi_107.exi_113 p) (derivation_y_eq.exi_107.exi_113 p) ≤ k * (9 / 4) := by
    refine (weighted_atlas_transform.dist_eval_le_sum_dist E derivation_y_eq rfl p hp).trans ?_
    calc ∑ v, dist (E.z v) (derivation_y_eq.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z v) (y v) ≤ 9 / 4
          rw [dist_comm]; exact h_lt_573 v
      _ = k * (9 / 4) := by simp
  have h3 : dist (E'.exi_107.exi_113 p) (h_loc_11471.exi_107.exi_113 p) ≤ k * (9 / 4) := by
    refine (weighted_atlas_transform.dist_eval_le_sum_dist E' h_loc_11471 rfl p hp).trans ?_
    calc ∑ v, dist (E'.z v) (h_loc_11471.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z' v) (y' v) ≤ 9 / 4
          rw [dist_comm]; exact h_le_4805 v
      _ = k * (9 / 4) := by simp
  have h4 := MetricCone.dist_translate_scaled_sum (E.exi_107.exi_113 p) (E'.exi_107.exi_113 p) (derivation_y_eq.exi_107.exi_113 p) (h_loc_11471.exi_107.exi_113 p)
  have h5 := dist_triangle (D.exi_107.exi_113 p) (E''.exi_107.exi_113 p) (derivation_y_eq.exi_107.exi_113 p ⊞₂ h_loc_11471.exi_107.exi_113 p)
  rw [log_height_add_le_of_finrank_le] at h1 h5
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  show dist (D.exi_107.exi_113 p) (derivation_y_eq.exi_107.exi_113 p ⊞₂ h_loc_11471.exi_107.exi_113 p) ≤ 10 * k
  linarith

theorem nonzero_minor_point_condition {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1) (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0)
    {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * pt.1 + exists_factorial_unit_threshold_of_std v 0 1 * pt.2 ≠ 0)
    {A : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h_le_5470 : siegel_uniformization_1 (exi_114 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) (hy' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y' v) R')
    (hs : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, bou_100 A (y v)) (hX : ∀ v, bou_100 X (y' v)) :
    dist ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => y v ⊞₂ y' v) (R + R') hs).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hy).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y' R' hy').exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  classical
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have h3 := exists_ad_nilpotent_eigenvector_of_row_pairings.1
    rw [e1, e2] at h3
    simp at h3
  obtain ⟨J, blo_104⟩ := h_le_5470.1
  have h_le_3757 : DependsOn X (J : Set prime_measure_index) := by
    intro ω ω' h
    exact congrArg Prod.snd (blo_104 h)
  obtain ⟨g₀, I', h_arg_11233, hex⟩ := exists_disjoint_translate J J
  have h_loc_12268 : DependsOn (prime_power_lift_condition_reindex g₀ X) (I' : Set prime_measure_index) := by
    have h := hex.depends_on_residue_reindex (J := ∅) (by simp) (Z := X) (by simpa using h_le_3757)
    simpa using h
  have h_loc_16765 : DependsOn A (J : Set prime_measure_index) := by
    intro ω ω' h
    exact congrArg Prod.fst (blo_104 h)
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 h_arg_11233).1.symm
  have hme_110 : siegel_uniformization_1 A := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_le_5470
  have hUY : siegel_uniformization_1 (prime_power_lift_condition_reindex g₀ X) := (FiniteMeasureModels.uniformization_right h_le_5470).prime_power_lift_condition_reindex g₀
  have h_le_7119 : siegel_uniformization_1 (exi_114 A (prime_power_lift_condition_reindex g₀ X)) := uniform_pair_iff.2 ⟨hme_110, hUY, indep_of_disjoint_supports h_loc_16765 h_loc_12268 hdisj⟩
  obtain ⟨g, hgA, h_le_6348⟩ := FiniteMeasureModels.weight_three_modular_form_comparison h_le_5470.1 h_le_7119.1 (FiniteMeasureModels.uniformizations_equivalent h_le_5470 h_le_7119)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, bou_100 (prime_power_lift_condition_reindex g₀ X) (g • y' v) := fun v => by
    rw [← h_le_6348]
    exact (hX v).smul g
  have hint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (g • y v) R := fun v => number_field_zeta_condition.RealScaleEstimates.bounded_filtration_permute (hy v) g
  have hint' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (g • y' v) R' := fun v => number_field_zeta_condition.RealScaleEstimates.bounded_filtration_permute (hy' v) g
  have hints : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (g • (y v ⊞₂ y' v)) (R + R') := fun v =>
    number_field_zeta_condition.RealScaleEstimates.bounded_filtration_permute (hs v) g
  have height_bound_scaled_monomial : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.toNormalizedMeasureAction.action_map_add g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← height_bound_scaled_monomial v]
    exact hints v
  have key := nonzero_minor_prime_condition exists_factorial_unit_threshold_of_std dif_105 hap hp (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix h_loc_16765 h_loc_12268 hdisj
  have scaled_pair_sum : ∀ (u₁ finite_index_system_data : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (u₁ v) S)
      (h₂ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (finite_index_system_data v) S), u₁ = finite_index_system_data →
      (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap u₁ S h₁).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap finite_index_system_data S h₂).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ finite_index_system_data S h₁ h₂ e
    subst e
    rfl
  have cont_diff_at_smul_fderiv_apply : ∀ (u : Fin k → w.A.M.F) (S : ℕ) (hu : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (u v) S)
      (hgu : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (g • u v) S),
      (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => g • u v) S hgu).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) =
        g • (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap u S hu).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) := fun u S hu hgu =>
    weighted_atlas_transform.finite_rank_multiplier_criterion (w.A.act.hom g) (w.A.ratio_multiplier_eq g Unit) (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap u S hu)
      (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => g • u v) S hgu) rfl (fun v => rfl) _
  have decode_assignment := cont_diff_at_smul_fderiv_apply (fun v => y v ⊞₂ y' v) (R + R') hs hints
  have E2 := cont_diff_at_smul_fderiv_apply y' R' hy' hint'
  have indexed_polynomial_row := cont_diff_at_smul_fderiv_apply y R hy hint
  have L1 := scaled_pair_sum (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (height_bound_scaled_monomial v).symm)
  have period_coordinate_list := scaled_pair_sum (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans decode_assignment, E2, period_coordinate_list.symm.trans indexed_polynomial_row] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.toNormalizedMeasureAction.action_map_add g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end ExtendedRiemannHypothesis_1.FiniteIndexData
