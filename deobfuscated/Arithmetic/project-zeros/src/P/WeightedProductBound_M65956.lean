module

public import P.SeparatedScaleBounds_M23067
public import P.ProjectionSupportCongr_M71033
public import P.ConfigurationSubspaceAction_M07017
public import P.DisjointConfigurationFiltrationBound_M02957
public import P.UniformCriterionIffCongruent_M26108
public import P.FrameMatrixCongr_M64917
public import P.BoundedCoordinateFamilyEstimate_M20407

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteMeasureSum_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem dist_smul_eq_dist (g : residue_coordinate_space) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [Ari_102.NormalizedMeasureAction.smul_eq_left_mul_matrix, Ari_102.NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact (w.A.toNormalizedMeasureAction.isometry_configuration_permutation g).dist_eq a b

theorem depends_on_residue_reindex_1 {Δ : Type} {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (hg : residue_index_sets_compatible g I I') {Z : characteristic_locus → Δ}
    (int_109 : DependsOn Z (I : Set prime_measure_index)) : DependsOn (prime_power_lift_condition_reindex g Z) (I' : Set prime_measure_index) := by
  obtain ⟨τ, hτ, -, h_loc_2541, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply int_109
  intro n hn
  rw [FiniteMeasureModels.coordinate_perm_symm_apply, FiniteMeasureModels.coordinate_perm_symm_apply]
  apply hω
  rw [← h_loc_2541, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

theorem list_sum_filtration_level {σ : Type} (u : σ → w.A.M.F) {R : ℝ} (h : ∀ i, filtration_level_condition (u i) R) :
    ∀ l : List σ, filtration_level_condition ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R)
  | [] => by simpa using (IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates).range
  | a :: l => by
    have := filtration_level_condition.box (h a) (list_sum_filtration_level u h l)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    convert this using 1
    push_cast
    ring

theorem projection_fold_eq_zero {σ : Type} (u : σ → w.A.M.F) (h : ∀ i, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    ∀ l : List σ, ((l.map u).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0
  | [] => by
    simp only [List.map_nil, List.foldr_nil]
    exact Mri_100.projection_eq_zero_of_galois
  | a :: l => by
    simp only [List.map_cons, List.foldr_cons]
    rw [Mri_100.filtration_sum_projection, h a, projection_fold_eq_zero u h l, add_zero]

theorem indep_of_disjoint_dependencies {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R D o : ℝ} {N : ℕ} {X : characteristic_locus → (Fin N → Γ)}
    (hX : siegel_uniformization_1 X) {J : Fin N → Finset prime_measure_index} (blo_104 : Pairwise fun i j => Disjoint (J i) (J j))
    (h_le_3757 : ∀ i, DependsOn (fun ω => X ω i) (J i : Set prime_measure_index)) {u : Fin N → w.A.M.F}
    (hu : ∀ i, IsRat w.d (u i) R D)
    (hw : ∀ i a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F (J i)) Unit ((u i).step a))
    (hd : ∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) :
    filtration_level_condition (prime_power_fiber_scaling_finset_sum Finset.univ u) (N * R) ∧ (prime_power_fiber_scaling_finset_sum Finset.univ u).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      dist (prime_power_fiber_scaling_finset_sum Finset.univ u) ((Inv_100.wei_100 fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(prime_power_fiber_scaling_finset_sum Finset.univ u).exists_computable_theta_level = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).exists_computable_theta_level := by
  have hU := (joint_iff_marginals_and_independence (E := fun i ω => X ω i)).1 hX
  refine ⟨?_, projection_fold_eq_zero u (fun i => (hu i).mean) _, ?_,
    FiniteMeasureFamily_1.disjoint_configuration_filtration_bound blo_104 (fun i => (hu i).fin) (fun i => (hu i).range) hw⟩
  · have := list_sum_filtration_level u (fun i => (hu i).range) (Finset.univ : Finset (Fin N)).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at this
    exact this
  · have hx : ∀ i, supported_on_variables (J i) (u i) ∧ (u i).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
      fun i => ⟨residue_model_supported_on_variables fun a => Fin_101.mem_divisor_data_of_generated (hw i a), (hu i).mean⟩
    have hx' : ∀ i, supported_on_variables (J i) (y.Y fun ω => X ω i) ∧ (y.Y fun ω => X ω i).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun i =>
      ⟨bou_100.supported_on_of_depends_on (fun g hg => y.fix _ (hU.1 i) g hg) (h_le_3757 i), y.mean _ (hU.1 i)⟩
    have hb := FiniteMeasureFamily_1.projection_support_congr blo_104 hx hx'
    change dist (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => y.Y fun ω => X ω α) ≤ _
    have hsum : ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ N * o ^ 2 := by
      calc ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ ∑ _i : Fin N, o ^ 2 :=
            Finset.sum_le_sum fun i _ => by gcongr; exact hd i
        _ = N * o ^ 2 := by simp
    have hle : dist (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => y.Y fun ω => X ω α) ≤
        Real.sqrt N * |o| := by
      calc _ ≤ |dist (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => y.Y fun ω => X ω α)| := le_abs_self _
        _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
        _ = Real.sqrt N * |o| := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq_eq_abs]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using hle
    · rwa [abs_of_nonneg (dist_nonneg.trans (hd ⟨0, hN⟩))] at hle

theorem weighted_product_bound_2 {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R D o : ℝ} (h : cartier_image_condition y R D o) (N : ℕ)
    (X₀ : characteristic_locus → (Fin N → Γ)) (h_le_5730 : siegel_uniformization_1 X₀) :
    ∃ X : characteristic_locus → (Fin N → Γ), siegel_uniformization_1 X ∧ ∃ u : Fin N → w.A.M.F,
      (∀ i, IsRat w.d (u i) R D) ∧ (∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) ∧
      (∀ i, isi_100 (u i) ≤ specialized_height_data y + o) ∧ filtration_level_condition (prime_power_fiber_scaling_finset_sum Finset.univ u) (N * R) ∧
      (prime_power_fiber_scaling_finset_sum Finset.univ u).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      dist (prime_power_fiber_scaling_finset_sum Finset.univ u) ((Inv_100.wei_100 fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(prime_power_fiber_scaling_finset_sum Finset.univ u).exists_computable_theta_level = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).exists_computable_theta_level := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨hR, hm, hd, h_arg_14411⟩ := indep_of_disjoint_dependencies (y := y) (R := R) (D := D) (o := o) h_le_5730
      (J := fun i => i.elim0) (by intro i; exact i.elim0) (fun i => i.elim0) (u := fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨X₀, h_le_5730, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hR, hm, hd, h_arg_14411⟩
  · have hU := (joint_iff_marginals_and_independence (E := fun i ω => X₀ ω i)).1 h_le_5730
    have hX₁ : siegel_uniformization_1 fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
    obtain ⟨u₀, h_mem_1062, hd₀⟩ := h _ hX₁
    obtain ⟨I, hI⟩ := h_mem_1062.fin.polynomial_subalgebra_restriction
    obtain ⟨I₂, hI₂⟩ := hX₁.1
    obtain ⟨σ, J, hσ, -, blo_104⟩ := FiniteSetMeasure.exists_pairwise_disjoint_renamings (I ∪ I₂) ∅
    have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
    have int_109 : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset prime_measure_index) : Set prime_measure_index) := fun ω ω' h' =>
      hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
    have h_le_3757 : ∀ i : Fin N, DependsOn (prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set prime_measure_index) :=
      fun i => depends_on_residue_reindex_1 (hσ i) int_109
    have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => blo_104 (Fin.val_injective.ne hij)
    have hX : siegel_uniformization_1 fun ω (i : Fin N) => prime_power_lift_condition_reindex (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
      (joint_iff_marginals_and_independence (E := fun (i : Fin N) => prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
        ⟨fun i => hX₁.prime_power_lift_condition_reindex (σ i), FiniteMeasureModels.independent_of_disjoint_dependencies h_le_3757 hJ'⟩
    have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (prime_power_lift_condition_reindex (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
      rw [← y.eqv (σ i) _ hX₁, dist_smul_eq_dist]
      exact hd₀
    obtain ⟨hR, hm, hd, h_arg_14411⟩ := indep_of_disjoint_dependencies hX hJ' h_le_3757 (u := fun i => σ i • u₀)
      (fun i => IsRat.g w.exists_bihomogeneous_coordinates h_mem_1062 (σ i)) (fun i => FiniteMeasureFamily_1.configuration_subspace_action (hσ i) hw₀) hdist
    refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.exists_bihomogeneous_coordinates h_mem_1062 (σ i), hdist, fun i => ?_, hR, hm, hd, h_arg_14411⟩
    have h0 : isi_100 (σ i • u₀) = isi_100 u₀ := by
      have e := dist_smul_eq_dist (w := w) (σ i) u₀ 0
      rw [Ari_102.PrimeLocalAnalysis.pri_109] at e
      simpa only [isi_100] using e
    rw [h0, FiniteIndexData.siegel_value_eq_of_uniformization y _ hX₁]
    simp only [isi_100]
    linarith [dist_triangle u₀ (y.Y fun ω => X₀ ω ⟨0, hN⟩) 0]

end ExtendedRiemannHypothesis_1.FiniteMeasureSum_1
