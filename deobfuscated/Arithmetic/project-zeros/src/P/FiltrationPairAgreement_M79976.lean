module

public import P.ThetaCompatibilityOfEvenLevel_M96696

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {A B : M.Sub Unit}

structure FiltrationPairAgreement (A : M.Sub Unit) (c c' : weighted_atlas_transform.CoreHypotheses M) : Prop where
  the_104 : Mri_100.filtration_pair_compatible_1 c.z c.z' A
  filtration_compatibility : Mri_100.filtration_pair_compatible_1 c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace FiltrationPairAgreement
variable {c c' : weighted_atlas_transform.CoreHypotheses M} (h : FiltrationPairAgreement A c c')
include h
theorem symm : FiltrationPairAgreement A c' c := ⟨h.filtration_compatibility, h.the_104, (h.z · |>.symm), (h.z' · |>.symm)⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : FiltrationPairAgreement A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.the_104.smul _, h.filtration_compatibility.smul _, fun t => ?_, fun t => ?_⟩ <;>
    simp only [weighted_atlas_transform.CoreHypotheses.smul, Mri_100.smul_step_bounds hn', h.z, h.z']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : SaturatedSiegelFamilyData M} (h_loc_701 : 𝔟 ≤ .const A)
include hg h_loc_701
private theorem valuation_inf_eq {R j : ℕ} (hj : j < 2 * R + 1) :
    𝔟.one_le_valuation_of_integral_ratios g c.z R j ⊓ A = 𝔟.one_le_valuation_of_integral_ratios g c'.z R j ⊓ A := by
  have h_loc_14253 : 𝔟.exists_glued_residue_data g (2 * R + 1) ≤ deriv_eq_sum_of_weighted_sum fun _ => A :=
    (SaturatedSiegelFamilyData.glued_residue_data_le h_loc_701 g _).trans (SaturatedSiegelFamilyData.glue_const A hg _).le
  have lead : ∀ Z : Fin (2 * R + 1) → M.Sub Unit,
      (𝔟.exists_glued_residue_data g (2 * R + 1) ⊓ deriv_eq_sum_of_weighted_sum Z).map (exists_geometric_bound_of_generators K (2 * R + 1) j) ≤ A := fun Z => by
    refine int_102.Sub.map_le_iff_le_comap_2.2 (inf_le_left.trans (h_loc_14253.trans ((iInf_le _ ⟨j, hj⟩).trans_eq ?_)))
    congr 1; funext _ i; simp only [exists_geometric_bound_of_generators]; split_ifs <;> simp_all [Fin.ext_iff]
  unfold SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios; rw [sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), h.z]
  congr 2; rw [← inf_eq_left.2 h_loc_14253, inf_assoc, inf_assoc, weighted_sum_inf, weighted_sum_inf]
  simp only [inf_comm A, h.z]

private theorem matrix_action_le_of_equal_radius (hR : c.R = c'.R) : 𝔟.matrix_action_value g c ≤ 𝔟.matrix_action_value g c' := by
  refine iSup_le fun ⟨j, hj⟩ => le_trans ?_ (le_iSup _ ⟨j, hR ▸ hj⟩)
  have part := (le_iSup _ ⟨j, hj⟩).trans ((SaturatedSiegelFamilyData.matrix_action_value_le c h_loc_701).trans_eq
    ((SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero hg c A).trans (c.compatible_submodule_fixed h.the_104)))
  dsimp only at part ⊢
  rw [← inf_eq_left.2 part, inf_inf_distrib_right, hR, h.valuation_inf_eq hg h_loc_701 (hR ▸ hj), h.z']
  exact inf_le_inf inf_le_left inf_le_left

theorem matrix_action_value_eq : 𝔟.matrix_action_value g c = 𝔟.matrix_action_value g c' := by
  let c₁ : weighted_atlas_transform.CoreHypotheses M := ⟨c.z, c.z', max c.R c'.R, c.adj_100, c.int.mono (le_max_left _ _)⟩
  let c₂ : weighted_atlas_transform.CoreHypotheses M := ⟨c'.z, c'.z', max c.R c'.R, c'.adj_100, c'.int.mono (le_max_right _ _)⟩
  have h₁ : FiltrationPairAgreement A c₁ c₂ := ⟨h.the_104, h.filtration_compatibility, h.z, h.z'⟩
  rw [← SaturatedSiegelFamilyData.matrix_action_shift_invariant hg 𝔟 c hg (one_smul K _).symm c₁ 0 (by simp [c₁]) (by simp [c₁]),
    ← SaturatedSiegelFamilyData.matrix_action_shift_invariant hg 𝔟 c' hg (one_smul K _).symm c₂ 0 (by simp [c₂]) (by simp [c₂])]
  exact le_antisymm (h₁.matrix_action_le_of_equal_radius hg h_loc_701 rfl) (h₁.symm.matrix_action_le_of_equal_radius hg h_loc_701 rfl)

end FiltrationPairAgreement

private theorem interpolation_bound_of_height (s : OnePoint K) : (projective_point_matrix s).det ≠ 0 := by simp [det_projective_point_matrix]

variable [Infinite K] {Λ : ThresholdIndexedPath K} (j : ℕ) (s : OnePoint K)

private theorem exists_generator_approximation (x : IterateGrowthBounds Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, Con_101.is_term_conditional_prod x (IterateGrowthBounds.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h_loc_701, mab_100⟩ := x.2 ε hε
  have up : ∀ n, ∃ 𝔞 ha, IterateGrowthBounds.gen Λ (f + n) 𝔞 ha = IterateGrowthBounds.gen Λ f 𝔟 h_loc_701 := fun n =>
    n.rec ⟨𝔟, h_loc_701, rfl⟩ fun n ⟨𝔞, ha, e⟩ => ⟨_, _, (IterateGrowthBounds.gen_pull_succ (f + n) ha).trans e⟩
  obtain ⟨𝔞, ha, e⟩ := up j
  exact ⟨f, 𝔞, ha, by rw [add_comm j f, e]; exact (IterateGrowthBounds.product_bound_iff _ _ _).2 mab_100⟩

private theorem specialization_eq_const_model (A : M.Sub Unit) (f : ℕ) : IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A = IterateGrowthBounds.gen Λ f (.const A)
    (SaturatedSiegelFamilyData.const_condition_and_bound A).1 := IterateGrowthBounds.ext fun _ => (SaturatedSiegelFamilyData.const_fiber A _).symm

private theorem recover_algebraic_relation {c : weighted_atlas_transform.CoreHypotheses M} (h : Mri_100.filtration_pair_compatible_1 c.z c.z' A) :
    IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) = A := by
  rw [specialization_eq_const_model A j]
  exact (IterateGrowthBounds.projective_value_specialization j s c 0 _ _).trans
    ((SaturatedSiegelFamilyData.constant_model_value_of_det_ne_zero (interpolation_bound_of_height _) _ A).trans ((c.smul _).compatible_submodule_fixed (h.smul _)))

theorem FiltrationPairAgreement.iterate_eq_of_filtration_agreement {c c' : weighted_atlas_transform.CoreHypotheses M} (h : FiltrationPairAgreement A c c') {y : IterateGrowthBounds Λ M} (hy : y ≤ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) :
    IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c y = IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c' y := by
  refine Con_101.eq_of_rel_add_rel_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (Con_101.controlled_product_nonneg_1 ..))
  obtain ⟨i, 𝔟, h_loc_701, mab_100⟩ := exists_generator_approximation j y (half_pos hε)
  obtain ⟨G, h_loc_10555⟩ : ∃ G, G = IterateGrowthBounds.gen Λ (j + i) _ (h_loc_701.log_quadratic_bound (SaturatedSiegelFamilyData.const_condition_and_bound A).1) := ⟨_, rfl⟩
  have hG : Con_101.is_term_conditional_prod y G ≤ ε / 2 := by
    rw [h_loc_10555, IterateGrowthBounds.gen_eq_inf _ h_loc_701 (SaturatedSiegelFamilyData.const_condition_and_bound A).1, ← specialization_eq_const_model, ← inf_eq_left.2 hy]
    exact (Con_101.controlled_product_inf_le_1 _ _ _).trans mab_100
  have d₁ := Con_101.controlled_product_le_of_monotone_val_preserving (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c).mono (IterateGrowthBounds.val_iterate_eq j s c) y G
  rw [show IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c G = IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c' G by
    rw [h_loc_10555, IterateGrowthBounds.projective_value_specialization, IterateGrowthBounds.projective_value_specialization]
    exact (h.smul (pow_ne_zero _ Λ.q_pos.ne')).matrix_action_value_eq (interpolation_bound_of_height _)
      (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => inf_le_right)] at d₁
  linarith [Con_101.symm_rel_triangle (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c y) (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c' G) (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c' y),
    Con_101.controlled_product_with_indicator_comm y G, Con_101.controlled_product_le_of_monotone_val_preserving (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c').mono (IterateGrowthBounds.val_iterate_eq j s c') G y]

theorem iterate_inf_eq_of_agreement {c : weighted_atlas_transform.CoreHypotheses M} (hAB : A ⊓ B = ⊥) (hA : Mri_100.filtration_pair_compatible_1 c.z c.z' A)
    (hB : Mri_100.filtration_pair_compatible_1 c.z c.z' B) {x : IterateGrowthBounds Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c x ⊓ A = IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  set F := IterateGrowthBounds.iterate_eq_of_filtration_agreement (Λ := Λ) j s c
  have le_growth_of_le : F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) ≤ A := (F.mono inf_le_right).trans (recover_algebraic_relation j s hA).le
  have h_le_4176 : F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B) ≤ B := (F.mono inf_le_right).trans (recover_algebraic_relation j s hB).le
  have split : ∀ {P Q : M.Sub Unit}, P ≤ A → Q ≤ B → val (P ⊔ Q) = val P + val Q :=
    fun {P Q} hP hQ => by
      have := Con_101.sym_101 P Q
      rwa [le_bot_iff.1 ((inf_le_inf hP hQ).trans hAB.le), CompleteValuedLattice.val_bot, add_zero] at this
  have com_102 : val x = val (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) + val (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((IterateGrowthBounds.tendsto_inf_1 x _).add (IterateGrowthBounds.tendsto_inf_1 x _)).congr fun t => ?_)
    show val (x.1 t ⊓ A) + val (x.1 t ⊓ B) = val x
    rw [← split inf_le_right inf_le_right, ← hx, IterateGrowthBounds.eval_aeval_eq]
  have hsup : F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) ⊔ F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B) = F x := by
    refine Con_101.eq_of_le_of_val_ge (sup_le (F.mono inf_le_left) (F.mono inf_le_left)) ?_
    rw [split le_growth_of_le h_le_4176, IterateGrowthBounds.val_iterate_eq, IterateGrowthBounds.val_iterate_eq, IterateGrowthBounds.val_iterate_eq, com_102]
  rw [← hsup, sup_inf_assoc_of_le _ le_growth_of_le,
    le_bot_iff.1 ((inf_le_inf_right A h_le_4176).trans (inf_comm B A ▸ hAB).le), sup_bot_eq]

theorem weighted_matrix_comparison {e c c' : weighted_atlas_transform.CoreHypotheses M} (ξ : TranscendentalParameter Λ M) (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition e.z e.z' (ξ.exi_113 t))
    (hc : Mri_100.weighted_witt_matrix_condition e.z e.z' c.z ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' c.z')
    (hc' : Mri_100.weighted_witt_matrix_condition e.z e.z' c'.z ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ local_sq_error_cutoff_estimate e m = c'.z.step t ⊓ local_sq_error_cutoff_estimate e m ∧
      c.z'.step t ⊓ local_sq_error_cutoff_estimate e m = c'.z'.step t ⊓ local_sq_error_cutoff_estimate e m) (t : ℝ) :
    (ξ.matrix_action_value j s c).step t ⊓ local_sq_error_cutoff_estimate e m = (ξ.matrix_action_value j s c').step t ⊓ local_sq_error_cutoff_estimate e m := by
  have ope_100 := c.adj_100.weighted_matrix_conditions_1 e.adj_100 hc.1 hc.2
  have h_le_2242 := c'.adj_100.weighted_matrix_conditions_1 e.adj_100 hc'.1 hc'.2
  have hx : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ local_sq_error_cutoff_estimate e m) ⊔ ((ξ.step t).1 u ⊓ com_108 e m) :=
    fun u => submodule_eq_sup_cutoff_parts (hξ u t) m
  have integral_projection_criterion : FiltrationPairAgreement (local_sq_error_cutoff_estimate e m) c c' := ⟨cutoff_pair_compatible c.adj_100 ope_100.1 ope_100.2 m,
    cutoff_pair_compatible c'.adj_100 h_le_2242.1 h_le_2242.2 m, fun u => (h u).1, fun u => (h u).2⟩
  show IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c (ξ.step t) ⊓ _ = IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c' (ξ.step t) ⊓ _
  rw [iterate_inf_eq_of_agreement j s (cutoff_inf_comap_eq_bot e m) integral_projection_criterion.the_104 (filtration_pair_compatible_comap c.adj_100 ope_100.1 ope_100.2 m) hx,
    iterate_inf_eq_of_agreement j s (cutoff_inf_comap_eq_bot e m) integral_projection_criterion.filtration_compatibility (filtration_pair_compatible_comap c'.adj_100 h_le_2242.1 h_le_2242.2 m) hx]
  exact integral_projection_criterion.iterate_eq_of_filtration_agreement j s inf_le_right

theorem cutoff_filtration_comparison {e c c' : weighted_atlas_transform.CoreHypotheses M} {cs : ℤ → weighted_atlas_transform.CoreHypotheses M} {k : ℤ → ℤ}
    (hc : CutoffFiltrationCompatibility e c cs) (hc' : CutoffFiltrationCompatibility e c' fun m => shift_core_hypotheses (cs m) (k m)) (ξ : TranscendentalParameter Λ M)
    (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition e.z e.z' (ξ.exi_113 t)) (hk : ∀ m, Mri_100.weighted_witt_matrix_condition e.z e.z' (cs m).z ∧
      Mri_100.weighted_witt_matrix_condition e.z e.z' (cs m).z') : ξ.matrix_action_value j s c' = ξ.matrix_action_value j s c := by
  refine Mri_100.ext (funext fun t => eq_of_inf_cutoffs_eq
    (TranscendentalParameter.weighted_condition_matrix_action ξ j s c' e.adj_100 hξ hc'.the_104.1 hc'.the_104.2 t)
    (TranscendentalParameter.weighted_condition_matrix_action ξ j s c e.adj_100 hξ hc.the_104.1 hc.the_104.2 t) fun m _ => ?_)
  rw [weighted_matrix_comparison j s ξ hξ hc'.the_104 (cutoff_matrix_conditions hc.the_104 (k m)) (fun u =>
      ⟨(hc'.eq m u).1.trans (hc.eq m _).1.symm, (hc'.eq m u).2.trans (hc.eq m _).2.symm⟩) t,
    TranscendentalParameter.matrix_action_shift_invariant ξ j s c (shift_core_hypotheses c (k m)) (k m) rfl rfl]

end Ari_102.PrimeLocalAnalysis
