module
public import P.ExistsMapOfAevalEqZeroIff_M02714
public import P.UniformCriterionIffCongruent_M72889
public import P.ArithmeticAction_M35644
public import P.ExistsBoundAfterMatrixMap_M75375
public import P.DisjointAverageNormDistBounds_M28661
public import P.EvalWeightedHomogeneousScale_M73749
public import P.GeodesicFunctionalEstimate_M58993
public import P.IsAlgebraicOfMemAdjoin_M49428

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.PrimeLocalAnalysis
open ExtendedRiemannHypothesis_1.Sub_100.FiniteProduct_3

variable {K : Type} [Field K] (W : NormalizedMeasureAction K)

def finite_support_condition (I : Finset prime_measure_index) {κ : Type} [Fintype κ] (S : W.M.Sub κ) : Prop :=
  int_102.GeneratedSublattice {U | ∃ (x : configuration_space prime_measure_index) (a : ℝ), x.FiniteLeftContinuousFiltration I ∧ U = (W.F x).step a} κ S

def generated_sublattice_approximation : Prop :=
  ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.GeneratedSublattice S' ∧ Con_101.is_term_conditional_prod S S' < ε

theorem finite_support_condition_mono {I J : Finset prime_measure_index} (hIJ : I ⊆ J) {κ : Type} [Fintype κ] {S : W.M.Sub κ}
    (hS : finite_support_condition W I S) : finite_support_condition W J S := by
  unfold finite_support_condition at hS ⊢
  refine generated_sublattice_mono_1 ?_ hS
  rintro _ ⟨x, a, hx, hU⟩
  exact ⟨x, a, hx.finite_left_continuous_filtration_mono hIJ, hU⟩

theorem exists_finite_support_of_generated {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.GeneratedSublattice S) : ∃ I, finite_support_condition W I S := by
  unfold NormalizedMeasureAction.GeneratedSublattice at hS
  induction hS with
  | gen hU =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := hU
    exact ⟨I, int_102.GeneratedSublattice.gen ⟨x, a, hx, rfl⟩⟩
  | bot ι => exact ⟨∅, int_102.GeneratedSublattice.bot ι⟩
  | inf _ _ h_arg_9163 h_arg_14040 =>
    obtain ⟨I, hA⟩ := h_arg_9163
    obtain ⟨J, hB⟩ := h_arg_14040
    exact ⟨I ∪ J, int_102.GeneratedSublattice.inf (finite_support_condition_mono W Finset.subset_union_left hA)
      (finite_support_condition_mono W Finset.subset_union_right hB)⟩
  | sup _ _ h_arg_9163 h_arg_14040 =>
    obtain ⟨I, hA⟩ := h_arg_9163
    obtain ⟨J, hB⟩ := h_arg_14040
    exact ⟨I ∪ J, int_102.GeneratedSublattice.sup (finite_support_condition_mono W Finset.subset_union_left hA)
      (finite_support_condition_mono W Finset.subset_union_right hB)⟩
  | map t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, int_102.GeneratedSublattice.map t hA⟩
  | comap t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, int_102.GeneratedSublattice.comap t hA⟩

theorem finite_support_action {I : Finset prime_measure_index} {g : configuration_permutation_subgroup prime_measure_index} (hg : Renaming g.1 I) {κ : Type} [Fintype κ]
    {S : W.M.Sub κ} (hS : finite_support_condition W I S) : finite_support_condition W I ((W.act.hom g).app κ S) := by
  unfold finite_support_condition at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [W.map_step_move g x a ⟨I, hx⟩]
    exact int_102.GeneratedSublattice.gen ⟨x.move g.1, a, hx.move (Renaming.move_prefix_image hg).1 (Renaming.move_prefix_image hg).2, rfl⟩
  | bot ι => rw [BotHomClass.map_bot]; exact int_102.GeneratedSublattice.bot ι
  | inf _ _ h_arg_9163 h_arg_14040 => rw [InfHomClass.map_inf]; exact int_102.GeneratedSublattice.inf h_arg_9163 h_arg_14040
  | sup _ _ h_arg_9163 h_arg_14040 => rw [SupHomClass.map_sup]; exact int_102.GeneratedSublattice.sup h_arg_9163 h_arg_14040
  | map t _ ih => rw [(W.act.hom g).map_polynomial_action]; exact int_102.GeneratedSublattice.map t ih
  | comap t _ ih => rw [(W.act.hom g).matrix_identity_2]; exact int_102.GeneratedSublattice.comap t ih

abbrev eventual_residue_configuration_real_pair : Type := {p : configuration_space prime_measure_index × ℝ // p.1.EventualResidueModel}

def iterate_weight_profile_1 (o : Option eventual_residue_configuration_real_pair) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F p.1.1).step p.1.2

def optional_index_submodule (o : Option eventual_residue_configuration_real_pair) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F (p.1.1.nonempty_limit_model_reindex 0)).step p.1.2

theorem iterate_weight_profile_action {ι : Type} [Finite ι] (a : ι → Option eventual_residue_configuration_real_pair) :
    ∃ s : configuration_permutation_subgroup prime_measure_index, ∀ i, optional_index_submodule W (a i) = (W.act.hom s).app Unit (iterate_weight_profile_1 W (a i)) := by
  obtain ⟨I, hI⟩ := configuration_space.exists_common_number_field_extension (fun i => (a i).elim configuration_space.exists_bounded_local_ideal_expansion fun p => p.1.1) (fun i => by
    show ((a i).elim configuration_space.exists_bounded_local_ideal_expansion fun p => p.1.1).EventualResidueModel
    cases a i with
    | none => exact ⟨∅, configuration_space.empty_configuration_filtration⟩
    | some p => exact p.2)
  obtain ⟨σ, s, -, hs, hσ, -⟩ := exists_finite_coordinate_permutation I
  refine ⟨s, fun i => ?_⟩
  have hx : ((a i).elim configuration_space.exists_bounded_local_ideal_expansion fun p => p.1.1).FiniteLeftContinuousFiltration I := hI i
  revert hx
  cases a i with
  | none =>
    intro _
    show (⊤ : W.M.Sub Unit) = (W.act.hom s).app Unit ⊤
    exact (TopHomClass.map_top _).symm
  | some p =>
    intro hx
    change p.1.1.FiniteLeftContinuousFiltration I at hx
    show (W.F (p.1.1.nonempty_limit_model_reindex 0)).step p.1.2 = (W.act.hom s).app Unit ((W.F p.1.1).step p.1.2)
    rw [W.map_step_move s p.1.1 p.1.2 p.2, reindex_zero_eq_move hx hs hσ]

theorem finite_rank_matrix_ratio_bound {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option eventual_residue_configuration_real_pair) (t : Matrix κ ι K) :
    Fin_101.eta_100 (M := W.M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (iterate_weight_profile_1 W (a i))) =
      Fin_101.eta_100 (M := W.M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (optional_index_submodule W (a i))) := by
  obtain ⟨s, hs⟩ := iterate_weight_profile_action W a
  have hk : Fin_101.is_measure_preserving (W.act.hom s) := fun ι _ S => W.ratio_multiplier_eq s ι S
  have e : (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (optional_index_submodule W (a i)) : W.M.Sub κ) =
      (W.act.hom s).app κ (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (iterate_weight_profile_1 W (a i))) := by
    rw [hk.app_finite_sup]
    refine iSup_congr fun i => ?_
    rw [hs i]
    exact ((W.act.hom s).map_polynomial_action _ _).symm
  rw [e, W.ratio_multiplier_eq]

theorem lattice_lipschitz_estimate {κ : Type} [Fintype κ] {f f' : W.M.Sub κ → W.M.Sub κ}
    (hf : ∀ a b, Con_101.is_term_conditional_prod (f a) (f b) = Con_101.is_term_conditional_prod a b) (hf' : ∀ a b, Con_101.is_term_conditional_prod (f' a) (f' b) = Con_101.is_term_conditional_prod a b)
    {D : Set (W.M.Sub κ)} (hD : ∀ a, ∀ ε > 0, ∃ b ∈ D, Con_101.is_term_conditional_prod a b < ε) (h : ∀ b ∈ D, f b = f' b)
    (a : W.M.Sub κ) : f a = f' a := by
  refine Con_101.eq_of_rel_add_rel_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (Con_101.controlled_product_nonneg_1 _ _))
  obtain ⟨b, hb, hab⟩ := hD a (ε / 2) (half_pos hε)
  calc Con_101.is_term_conditional_prod (f a) (f' a) ≤ Con_101.is_term_conditional_prod (f a) (f b) + Con_101.is_term_conditional_prod (f b) (f' a) := Con_101.symm_rel_triangle _ _ _
    _ = Con_101.is_term_conditional_prod a b + Con_101.is_term_conditional_prod a b := by rw [hf, h b hb, hf', Con_101.controlled_product_with_indicator_comm b a]
    _ < 0 + ε := by linarith

theorem exists_initial_segment_extension (χ : W.M.toint_102.Hom W.M.toint_102)
    (hχ : ∀ (I : Finset prime_measure_index) (s : configuration_permutation_subgroup prime_measure_index) (σ : Equiv.Perm prime_measure_index),
      (∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), finite_support_condition W I S → χ.app κ S = (W.act.hom s).app κ S)
    (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.GeneratedSublattice S) :
    χ.app κ ((W.act.hom g).app κ S) = (W.act.hom (exists_map_of_aeval_eq_zero_iff g)).app κ (χ.app κ S) := by
  obtain ⟨I, hI⟩ := exists_finite_support_of_generated W hS
  obtain ⟨J, blo_104⟩ := g.2
  obtain ⟨σ, s, -, hs, hσ, -⟩ := exists_finite_coordinate_permutation (I ∪ J)
  have hg : Renaming g.1 (I ∪ J) := blo_104.mono Finset.subset_union_right
  have hS' : finite_support_condition W (I ∪ J) S := finite_support_condition_mono W Finset.subset_union_left hI
  rw [hχ _ s σ hs hσ _ (finite_support_action W hg hS'), hχ _ s σ hs hσ _ hS', ← W.act.mul, ← W.act.mul,
    ← renaming_under_reindexing hg σ s hs hσ, inv_mul_cancel_right]

theorem exists_residue_permutation_hom (hd : generated_sublattice_approximation W) :
    ∃ cp : W.M.toint_102.Hom W.M.toint_102, Fin_101.is_measure_preserving cp ∧
      (∀ (I : Finset prime_measure_index) (s : configuration_permutation_subgroup prime_measure_index) (σ : Equiv.Perm prime_measure_index),
        (∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 n) →
        ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), finite_support_condition W I S → cp.app κ S = (W.act.hom s).app κ S) ∧
      ∀ (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
        cp.app κ ((W.act.hom g).app κ S) = (W.act.hom (exists_map_of_aeval_eq_zero_iff g)).app κ (cp.app κ S) := by
  have hgen : ∀ (ι : Type) [Fintype ι],
      Con_101.is_algebraic_of_mem_adjoin_1 (L := W.M.Sub ι) {A | int_102.GeneratedSublattice (Set.range (iterate_weight_profile_1 W)) ι A} = Set.univ := by
    intro ι _
    refine Set.eq_univ_of_forall fun S => ?_
    simp only [Con_101.is_algebraic_of_mem_adjoin_1, Set.mem_setOf_eq]
    intro ε hε
    obtain ⟨S', hS', hd'⟩ := hd ι S ε hε
    refine ⟨S', generated_sublattice_mono_1 ?_ hS', hd'⟩
    rintro _ ⟨x, a, hx, rfl⟩
    exact ⟨some ⟨(x, a), hx⟩, rfl⟩
  obtain ⟨χ, hχ, hk⟩ := Fin_101.exists_lattice_intertwining_lift (M := W.M) (N := W.M) (U := iterate_weight_profile_1 W) (V := optional_index_submodule W)
    rfl rfl (fun a t => finite_rank_matrix_ratio_bound W a t) hgen
  have h2 : ∀ (I : Finset prime_measure_index) (s : configuration_permutation_subgroup prime_measure_index) (σ : Equiv.Perm prime_measure_index),
      (∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), finite_support_condition W I S → χ.app κ S = (W.act.hom s).app κ S := by
    intro I s σ hs hσ κ _ S hS
    unfold finite_support_condition at hS
    induction hS with
    | gen hU =>
      obtain ⟨x, a, hx, rfl⟩ := hU
      have e : χ.app Unit ((W.F x).step a) = (W.F (x.nonempty_limit_model_reindex 0)).step a := hχ (some ⟨(x, a), ⟨I, hx⟩⟩)
      rw [e, W.map_step_move s x a ⟨I, hx⟩, reindex_zero_eq_move hx hs hσ]
    | bot ι => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ h_arg_9163 h_arg_14040 => rw [InfHomClass.map_inf, InfHomClass.map_inf, h_arg_9163, h_arg_14040]
    | sup _ _ h_arg_9163 h_arg_14040 => rw [SupHomClass.map_sup, SupHomClass.map_sup, h_arg_9163, h_arg_14040]
    | map t _ ih => rw [χ.map_polynomial_action, (W.act.hom s).map_polynomial_action, ih]
    | comap t _ ih => rw [χ.matrix_identity_2, (W.act.hom s).matrix_identity_2, ih]
  refine ⟨χ, hk, h2, fun g κ _ S => ?_⟩
  have hg : Fin_101.is_measure_preserving (W.act.hom g) := fun ι _ S => W.ratio_multiplier_eq g ι S
  have hg' : Fin_101.is_measure_preserving (W.act.hom (exists_map_of_aeval_eq_zero_iff g)) := fun ι _ S => W.ratio_multiplier_eq (exists_map_of_aeval_eq_zero_iff g) ι S
  exact lattice_lipschitz_estimate W (f := fun S => χ.app κ ((W.act.hom g).app κ S))
    (f' := fun S => (W.act.hom (exists_map_of_aeval_eq_zero_iff g)).app κ (χ.app κ S))
    (fun a b => by simp only [hk.is_term_conditional_prod, hg.is_term_conditional_prod]) (fun a b => by simp only [hk.is_term_conditional_prod, hg'.is_term_conditional_prod])
    (D := {S | W.GeneratedSublattice S}) (fun a ε hε => hd κ a ε hε) (fun b hb => exists_initial_segment_extension W χ h2 g hb) S

variable {W} (hd : generated_sublattice_approximation W)

def exists_computable_bound : W.M.toint_102.Hom W.M.toint_102 := (exists_residue_permutation_hom W hd).choose

theorem computable_bound_measure_preserving : Fin_101.is_measure_preserving (exists_computable_bound hd) := (exists_residue_permutation_hom W hd).choose_spec.1

def field_transform_1 (y : W.M.F) : W.M.F := Fin_101.map_mem_cone_of_maps_generators (exists_computable_bound hd) (fun A => computable_bound_measure_preserving hd Unit A) y

theorem reindex_of_finite_support {I S₀ : Finset prime_measure_index} {σ : Equiv.Perm prime_measure_index} {s : configuration_permutation_subgroup prime_measure_index}
    (hs : ∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 n)
    (h_loc_5334 : ∀ n ∉ S₀, σ n = n) {y : W.M.F} (hy : supported_on_variables I y) : field_transform_1 hd y = s • y := by
  refine Mri_100.ext (funext fun a => ?_)
  simp only [field_transform_1, Fin_101.map_filtration_step_2, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_step]
  have hfix : ∀ (h : configuration_permutation_subgroup prime_measure_index) (J : Finset prime_measure_index), Renaming h.1 J → Disjoint I J →
      (W.act.hom h).app Unit (y.step a) = y.step a := fun h J hh blo_104 => by
    have e := congrArg (fun z : W.M.F => z.step a) (hy h J hh blo_104)
    simpa only [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_step] using e
  refine Con_101.eq_of_rel_add_rel_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (Con_101.controlled_product_nonneg_1 _ _))
  obtain ⟨S', hS', hZS⟩ := hd Unit (y.step a) (ε / 2) (half_pos hε)
  obtain ⟨K', hK'⟩ := exists_finite_support_of_generated W hS'
  obtain ⟨σ', s', S₁, hs', hσ', hS₁⟩ := exists_finite_coordinate_permutation (K' ∪ I)
  have hcp : (exists_computable_bound hd).app Unit S' = (W.act.hom s').app Unit S' :=
    (exists_residue_permutation_hom W hd).choose_spec.2.1 (K' ∪ I) s' σ' hs' hσ' S' (finite_support_condition_mono W Finset.subset_union_left hK')
  have blo_104 : Renaming (s⁻¹ * s').1 ((S₀ ∪ S₁) \ I) :=
    residue_orbit_value_bound hs hs' (fun n hn => (hσ' n (Finset.mem_union_right _ hn)).trans (hσ n hn).symm) h_loc_5334 hS₁
  have hss : (W.act.hom s').app Unit (y.step a) = (W.act.hom s).app Unit (y.step a) := by
    calc (W.act.hom s').app Unit (y.step a) = (W.act.hom (s * (s⁻¹ * s'))).app Unit (y.step a) := by
          rw [mul_inv_cancel_left]
      _ = (W.act.hom s).app Unit (y.step a) := by rw [W.act.mul, hfix _ _ blo_104 Finset.disjoint_sdiff]
  have hka : Fin_101.is_measure_preserving (W.act.hom s') := fun ι _ S => W.ratio_multiplier_eq s' ι S
  calc Con_101.is_term_conditional_prod ((exists_computable_bound hd).app Unit (y.step a)) ((W.act.hom s).app Unit (y.step a))
      ≤ Con_101.is_term_conditional_prod ((exists_computable_bound hd).app Unit (y.step a)) ((exists_computable_bound hd).app Unit S') +
        Con_101.is_term_conditional_prod ((exists_computable_bound hd).app Unit S') ((W.act.hom s).app Unit (y.step a)) := Con_101.symm_rel_triangle _ _ _
    _ = Con_101.is_term_conditional_prod (y.step a) S' + Con_101.is_term_conditional_prod S' (y.step a) := by
        rw [(computable_bound_measure_preserving hd).is_term_conditional_prod, hcp, ← hss, hka.is_term_conditional_prod]
    _ < 0 + ε := by rw [Con_101.controlled_product_with_indicator_comm S']; linarith

theorem exists_action_on_supported_elements (I : Finset prime_measure_index) : ∃ g : configuration_permutation_subgroup prime_measure_index, ∀ y : W.M.F, supported_on_variables I y → field_transform_1 hd y = g • y := by
  obtain ⟨σ, s, S₀, hs, hσ, h_loc_5334⟩ := exists_finite_coordinate_permutation I
  exact ⟨s, fun y hy => reindex_of_finite_support hd hs hσ h_loc_5334 hy⟩

theorem matrix_projection_smul (g : configuration_permutation_subgroup prime_measure_index) (y : W.M.F) : field_transform_1 hd (g • y) = exists_map_of_aeval_eq_zero_iff g • field_transform_1 hd y := by
  refine Mri_100.ext (funext fun a => ?_)
  simp only [field_transform_1, Fin_101.map_filtration_step_2, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_step]
  exact (exists_residue_permutation_hom W hd).choose_spec.2.2 g (y.step a)

theorem supported_on_initial_variables {I : Finset prime_measure_index} {y : W.M.F} (hy : supported_on_variables I y) :
    supported_on_variables (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0)) (field_transform_1 hd y) := by
  obtain ⟨σ, s, S₀, hs, hσ, h_loc_5334⟩ := exists_finite_coordinate_permutation I
  rw [reindex_of_finite_support hd hs hσ h_loc_5334 hy]
  intro g I' hg hd'
  have hk : Renaming (s⁻¹ * g * s).1 (I'.image σ.symm) := renaming_conj hs hg
  have hdisj : Disjoint I (I'.image σ.symm) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    exact Finset.disjoint_left.1 hd' (Finset.mem_image_of_mem (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0) hn)
      (by rw [← hσ _ hn, σ.apply_symm_apply]; exact hm)
  calc g • s • y = s • (s⁻¹ * g * s) • y := by
        rw [smul_smul, smul_smul]
        congr 1
        group
    _ = s • y := by rw [hy _ _ hk hdisj]

end ExtendedRiemannHypothesis_1.Sub_100
