module

public import P.ExistsBoundAfterMatrixMap_M59365
public import P.StepMemConfigurationSublattice_M92688
public import P.GeneratedSublatticeComparison_M28359
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.LocalSubgroupBounds_M53369
public import P.IndependentSumMatrixEstimate_M99878
public import P.MatrixFamilyPairingComm_M10674
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.DisjointAverageNormDistBounds_M28661

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteAdditivity

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem scaled_filtration_bound (R : ℕ) (a b : w.A.M.F) :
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

theorem truncated_filtration_step_bound {J : Finset prime_measure_index} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F J) Unit (u.step t)) (t : ℝ) :
    int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F J) Unit ((weighted_atlas_transform.filtration_eq_self_of_bounded R u).step t) := by
  rw [(weighted_atlas_transform.bounded_integral_filtration_of_element R u).1 t, MatrixSubmodules_1.truncate_step]
  split_ifs
  · exact int_102.GeneratedSublattice.top Unit
  · exact hu _
  · exact int_102.GeneratedSublattice.bot Unit

theorem uniform_trace_family_comparison {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) {A : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h_le_5470 : siegel_uniformization_1 (exi_114 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) (hy' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y' v) R')
    (hs : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, bou_100 A (y v)) (hX : ∀ v, bou_100 X (y' v)) {I I' : Finset prime_measure_index}
    (hAI : DependsOn A (I : Set prime_measure_index)) (hXI : DependsOn X (I' : Set prime_measure_index)) (hd : Disjoint I I') :
    dist ((unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) y R hy).exi_107.exi_113
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) y' R' hy').exi_107.exi_113
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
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
    have h := scaled_filtration_bound R (y v) (u v)
    rw [(hy v).filtration_eq_self_of_bounded] at h
    linarith [hu v]
  have h_le_4805 : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := scaled_filtration_bound R' (y' v) (u' v)
    rw [(hy' v).filtration_eq_self_of_bounded] at h
    linarith [hu' v]
  set p : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with h_arg_135
  have hp : p ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have := exists_ad_nilpotent_eigenvector_of_row_pairings.1
    rw [e1, e2] at this
    simp at this
  set E := unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) z R hz with hE
  set E' := unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) z' R' hz' with hle_121
  set E'' := unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
    (fun v => z v ⊞₂ z' v) (R + R') hzs with h_loc_129
  have log_height_add_le_of_finrank_le : E''.exi_107.exi_113 p = E.exi_107.exi_113 p ⊞₂ E'.exi_107.exi_113 p :=
    DenseRationalPlaceSystem.generated_sublattice_comparison_1 w.A E E' E'' J₁ J₂ h_loc_19732 (fun v a => truncated_filtration_step_bound R (hw₁ v) a)
      (fun v a => truncated_filtration_step_bound R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
    (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set derivation_y_eq := unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) y R hy with hlo_117
  set h_loc_11471 := unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) y' R' hy' with h_loc_16226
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

end ExtendedRiemannHypothesis_1.FiniteAdditivity
