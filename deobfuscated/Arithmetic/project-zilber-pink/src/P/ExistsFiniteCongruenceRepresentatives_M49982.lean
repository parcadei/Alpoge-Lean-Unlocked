module
public import P.FixedSubspaceFamily_M16644
public import P.WeightedFiberEstimate_M51880
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.ExistsSeparatingVectorOverBase_M76118
public import P.FiniteIteratedGaloisFamily_M38009
public import P.BoundedDescendingFiltration_M31210
public import P.CoordinateActionEq_M05376
public import P.HeightLeTwiceRadius_M74073
public import P.FramePredicateRename_M01681
public import P.ExistsCommonExceptionalInteger_M40893
public import P.ExistsLipschitzRemainder_M12605
public import P.DisjointAverageNormDistBounds_M28661
public import P.ResidueWeightEqSucc_M71103
public import P.SmulStepBounds_M47387
public import P.DistNormalizeLeOfZero_M88122
public import P.MapPreservesBilinearForm_M69934

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace NumberFieldGalois_5
open Ari_102

theorem generated_sublattice_mono_1 {R : Type} [CommRing R] {M : int_102 R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : int_102.GeneratedSublattice U ι S) : int_102.GeneratedSublattice V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem generated_sublattice_map {R : Type} [CommRing R] {M N : int_102 R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : int_102.GeneratedSublattice U ι S) : int_102.GeneratedSublattice V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.map_polynomial_action]; exact .map t ha
  | comap t _ hb => rw [φ.matrix_identity_2]; exact .comap t hb

theorem exists_finite_congruence_representatives_1 (I : Finset prime_measure_index) : ∀ (k : ℕ) (I₀ : Finset prime_measure_index),
    ∃ (g : Fin k → configuration_permutation_subgroup prime_measure_index) (J : Fin k → Finset prime_measure_index),
      (∀ j, ∃ I', I ⊆ I' ∧ (exists_integral_tuple_of_valuation_bound I').move (g j).1 = exists_integral_tuple_of_valuation_bound (J j) ∧ (exists_common_exceptional_integer I').move (g j).1 = exists_common_exceptional_integer (J j)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ ∀ j, Disjoint (J j) I₀
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | k + 1, I₀ => by
    obtain ⟨g, J, hm, hd, h0⟩ := exists_finite_congruence_representatives_1 I k I₀
    obtain ⟨I', g', hdisj, -, hf, ho⟩ :=
      Ari_102.FiniteRenaming.move_exceptional_integer_1 (I ∪ I₀ ∪ Finset.univ.biUnion J)
    have blo_104 : ∀ j, Disjoint (J j) I' := fun j =>
      Finset.disjoint_of_subset_left
        ((Finset.subset_biUnion_of_mem J (Finset.mem_univ j)).trans Finset.subset_union_right) hdisj
    refine ⟨Fin.snoc (α := fun _ => configuration_permutation_subgroup prime_measure_index) g g', Fin.snoc (α := fun _ => Finset prime_measure_index) J I', ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact ⟨_, Finset.subset_union_left.trans Finset.subset_union_left, by simpa using hf,
          by simpa using ho⟩
      · simpa using hm j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa using (blo_104 j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using blo_104 i
        | cast j =>
          simpa using hd i j (fun e => hij (by rw [e]))
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using (Finset.disjoint_of_subset_left
          (Finset.subset_union_right.trans Finset.subset_union_left) hdisj).symm
      · simpa using h0 j

theorem map_finset_sum_character_2 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (f : X → ℝ) (h0 : f 0 = 0)
    (log_height_add_le_of_finrank_le : ∀ x y, f (x ⊞₂ y) = f x + f y) {σ : Type} (s : Finset σ) (u : σ → X) :
    f (prime_power_fiber_scaling_finset_sum s u) = ∑ i ∈ s, f (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList s (fun i => f (u i))]
  generalize s.toList = l
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, log_height_add_le_of_finrank_le, ih]

theorem step_mem_sublattice {L' : Type} [CompleteValuedLattice L'] {D : Set L'} (hD : IsBoundedSublattice D) {S : L'} (hS : S ∈ D) (t : ℝ) :
    (Mri_100.algebraic_independent_of_adjoin_eq_top S).step t ∈ D := by
  rw [Mri_100.single_step_apply]
  split_ifs
  exacts [hD.top, hS, hD.bot]

theorem sum_step_mem_sublattice {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)
    {D : Set (h.W.M.Sub Unit)} (hD : IsBoundedSublattice D) {k : ℕ} (u : Fin k → h.W.M.F)
    (hu : ∀ j t, (u j).step t ∈ D) (t : ℝ) : (prime_power_fiber_scaling_finset_sum Finset.univ u).step t ∈ D := by
  have hc : BoxCone {y : h.W.M.F | ∀ t, y.step t ∈ D} :=
    ⟨fun t => hD.zero_step t, fun c y hy => hD.smul_step_bounds c hy, fun x hx y hy => hD.sum_step_eq_finset_sup hx hy⟩
  exact (hc.prime_power_fiber_scaling_finset_sum (fun j _ => hu j)) t

end NumberFieldGalois_5

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem exists_disjoint_index_sets {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.FixedSubspaceFamily k A) :
    ∃ extension_set_of_finset : ℝ, ∀ I₀ : Finset prime_measure_index, ∃ (T : Fin k → h.W.M.Sub Unit) (J : Fin k → Finset prime_measure_index),
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ (∀ j, Disjoint (J j) I₀) ∧
      ∀ j, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F (J j)) Unit (T j) ∧
        Con_101.is_term_conditional_prod (T j) (A j) ≤ 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) ∧ -h.finite_model_statistic (T j) ≤ extension_set_of_finset := by
  have hε : (0 : ℝ) < 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    positivity
  choose adjoint_relation_of_local_coordinates h_arg_14 h_le_6911 using fun j => h.dense Unit (A j) _ hε
  choose I hI using fun j => eventual_residue_model_bound (W := h.W) (h_arg_14 j)
  refine ⟨∑ j, |h.finite_model_statistic (adjoint_relation_of_local_coordinates j)|, fun I₀ => ?_⟩
  obtain ⟨g, J, hm, hdisj, h0⟩ := NumberFieldGalois_5.exists_finite_congruence_representatives_1 (Finset.univ.biUnion I) k I₀
  refine ⟨fun j => (h.W.act.hom (g j)).app Unit (adjoint_relation_of_local_coordinates j), J, hdisj, h0, fun j => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨I', h_le_57, hf, ho⟩ := hm j
    refine NumberFieldGalois_5.generated_sublattice_map _ (fun S hS => action_mem_configuration_subspaces hf ho hS) ?_
    exact NumberFieldGalois_5.generated_sublattice_mono_1
      (residue_model_set_mono ((Finset.subset_biUnion_of_mem I (Finset.mem_univ j)).trans h_le_57)) (hI j)
  · have hfix := hA.fixed j (g j)
    calc Con_101.is_term_conditional_prod ((h.W.act.hom (g j)).app Unit (adjoint_relation_of_local_coordinates j)) (A j)
        = Con_101.is_term_conditional_prod ((h.W.act.hom (g j)).app Unit (adjoint_relation_of_local_coordinates j)) ((h.W.act.hom (g j)).app Unit (A j)) := by
          rw [hfix]
      _ ≤ Con_101.is_term_conditional_prod (adjoint_relation_of_local_coordinates j) (A j) :=
          Con_101.controlled_product_le_of_monotone_val_preserving (OrderHomClass.mono _)
            (fun a => by rw [Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier]; exact h.W.ratio_multiplier_eq _ _ _) _ _
      _ = Con_101.is_term_conditional_prod (A j) (adjoint_relation_of_local_coordinates j) := Con_101.controlled_product_with_indicator_comm _ _
      _ ≤ _ := (h_le_6911 j).le
  · have exists_weighted_homogeneous_monic_relation : h.finite_model_statistic ((h.W.act.hom (g j)).app Unit (adjoint_relation_of_local_coordinates j)) = h.finite_model_statistic (adjoint_relation_of_local_coordinates j) := by
      simp only [Ext.finite_model_statistic]
      rw [h.eqv_mul_vec, h.deg.act _ _ (h.generated_sublattice_restrict_scalars _ (h_arg_14 j))]
    rw [exists_weighted_homogeneous_monic_relation]
    exact (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun i => |h.finite_model_statistic (adjoint_relation_of_local_coordinates i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))

theorem exists_prime_sum_bound : ∃ c : ℝ, ∀ (x : h.W.M.F) (I₀ : Finset prime_measure_index), x.mul_volume_ball_le_lintegral_of_circle_average = 0 →
    ∃ (φ : h.W.M.F) (J : Finset prime_measure_index), h.type_a_weight_parity_condition φ ∧ φ.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ supported_on_variables J φ ∧ Disjoint J I₀ ∧
      filtration_level_condition φ (8 * (Fintype.card h.D : ℝ) ^ 2 * isi_100 (exi_148 x)) ∧ mem_polar_cone_1 (x ⊞₂ φ) ∧
      h.height_1 φ ≤ c * isi_100 (exi_148 x) := by
  classical
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    exact_mod_cast this
  generalize hd : (Fintype.card h.D : ℝ) = d at exists_normalized_moment_derivative ⊢
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by linarith
  obtain ⟨k, hk, A, hA⟩ := h.exists_fixed_subspace_family
  have entry_bound_and_exists_pullback : (k : ℝ) ≤ d := by rw [← hd]; exact_mod_cast hk
  obtain ⟨extension_set_of_finset, hT⟩ := h.exists_disjoint_index_sets hA
  obtain ⟨T, J, -, -, h_loc_547⟩ := hT ∅
  rw [hd] at h_loc_547
  set hlo_141 := Finset.univ.biUnion J with h_arg_5016
  have h_loc_371 : configuration_subspaces configuration_space.EventualResidueModel h.W.F hlo_141 ⊆ h.W.arithmetic_bounds_of_common_scale := by
    rintro U ⟨y, a, hy, -, rfl⟩
    exact ⟨y, a, hy, rfl⟩
  have h_loc_17646 : ∀ j, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F hlo_141) Unit (T j) := fun j =>
    NumberFieldGalois_5.generated_sublattice_mono_1 (residue_model_set_mono (Finset.subset_biUnion_of_mem J (Finset.mem_univ j))) (h_loc_547 j).1
  have h_loc_15221 : ∀ j, h.W.GeneratedSublattice (T j) := fun j => NumberFieldGalois_5.generated_sublattice_mono_1 h_loc_371 (h_loc_17646 j)
  obtain ⟨F, h_loc_4252, hF⟩ := GaloisStabilizers.exists_local_integral_chart h T h_loc_15221
  set c' : ℝ := ∑ U ∈ F, |h.finite_model_statistic U| with hc'
  have h_ne_zero_1184 : 0 ≤ c' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_5286 : ∀ U ∈ F, -h.finite_model_statistic U ≤ c' := fun U hU =>
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun U => |h.finite_model_statistic U|) (fun _ _ => abs_nonneg _) hU)
  refine ⟨16 * d ^ 2 * c', fun x I₀ hx => ?_⟩
  set θ := isi_100 (exi_148 x) with hθ
  have h_ne_zero_1249 : 0 ≤ θ := dist_nonneg
  have hlg : ∀ i, 1 / d ≤ val (A i) := fun i => by
    rw [Fin_101.val_eq_ratio_multiplier, ← hd]; exact h.inv_card_le_rank_multiplier _ (hA.fixed i) (hA.ne_bot i)
  have h_loc_8549 : ∀ i, 0 < val (A i) := fun i => lt_of_lt_of_le (by positivity) (hlg i)
  have h_loc_1669 : ∀ i, 1 ≤ val (A i) * d := fun i => (div_le_iff₀ has_matrix_derivative_at_ratio).1 (hlg i)
  have h_le_8669 : ∀ i, |matrix_family_bilinear_form x (Mri_100.algebraic_independent_of_adjoin_eq_top (A i))| ≤ θ := fun i => (h.bilinear_form_add_residual hA x x).2.2 i
  have hb : ∀ i, |matrix_family_bilinear_form x (Mri_100.algebraic_independent_of_adjoin_eq_top (A i)) / val (A i)| ≤ d * θ := by
    intro i
    rw [abs_div, abs_of_pos (h_loc_8549 i), div_le_iff₀ (h_loc_8549 i)]
    calc |matrix_family_bilinear_form x (Mri_100.algebraic_independent_of_adjoin_eq_top (A i))| ≤ θ * 1 := by rw [mul_one]; exact h_le_8669 i
      _ ≤ θ * (val (A i) * d) := mul_le_mul_of_nonneg_left  (h_loc_1669 i) h_ne_zero_1249
      _ = d * θ * val (A i) := by ring
  have height_bihomogeneous_le : ∀ i j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
      Con_101.is_term_conditional_prod (T j) (A j) / val (A i) := by
    intro i j
    have hl := h_loc_8549 i
    rw [Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hmono : val (T i ⊓ A i) ≤ val (A i) := Con_101.strict.monotone inf_le_right
      have hrel : val (A i) - val (T i ⊓ A i) ≤ Con_101.is_term_conditional_prod (T i) (A i) := by
        have : val (A i) ≤ val (T i ⊔ A i) := Con_101.strict.monotone le_sup_right
        unfold Con_101.is_term_conditional_prod; linarith
      rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one hl]; exact hmono),
        one_sub_div hl.ne']
      exact div_le_div_of_nonneg_right hrel hl.le
    · rw [sub_zero, abs_of_nonneg (div_nonneg (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _) hl.le)]
      apply div_le_div_of_nonneg_right _ hl.le
      have hbot : T j ⊓ A i ⊓ A j = ⊥ := by rw [inf_assoc, hA.disjoint_span_image_1 i j hij, inf_bot_eq]
      have orbit_height := Con_101.sym_101 (T j ⊓ A i) (A j)
      rw [hbot, CompleteValuedLattice.val_bot] at orbit_height
      have h1 : val (T j ⊓ A i ⊔ A j) ≤ val (T j ⊔ A j) :=
        Con_101.strict.monotone (sup_le_sup_right inf_le_left _)
      have h2 : val (T j ⊓ A j) ≤ val (A j) := Con_101.strict.monotone inf_le_right
      unfold Con_101.is_term_conditional_prod; linarith
  have h_loc_2413 : ∀ i, ∑ j, |(fun i j => val (T j ⊓ A i) / val (A i) : Matrix (Fin k) (Fin k) ℝ) i j -
      (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10 := by
    intro i
    have h_loc_5629 : ∀ j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
        d * (1 / (10 * d ^ 2)) := by
      intro j
      refine (height_bihomogeneous_le i j).trans ?_
      rw [div_le_iff₀ (h_loc_8549 i)]
      calc Con_101.is_term_conditional_prod (T j) (A j) ≤ 1 / (10 * d ^ 2) * 1 := by rw [mul_one]; exact (h_loc_547 j).2.1
        _ ≤ 1 / (10 * d ^ 2) * (val (A i) * d) := mul_le_mul_of_nonneg_left (h_loc_1669 i) (by positivity)
        _ = d * (1 / (10 * d ^ 2)) * val (A i) := by ring
    calc _ ≤ ∑ _j : Fin k, d * (1 / (10 * d ^ 2)) := Finset.sum_le_sum fun j _ => h_loc_5629 j
      _ = k * (d * (1 / (10 * d ^ 2))) := by simp
      _ ≤ d * (d * (1 / (10 * d ^ 2))) := mul_le_mul_of_nonneg_right entry_bound_and_exists_pullback (by positivity)
      _ = 1 / 10 := by
          have := has_matrix_derivative_at_ratio.ne'
          first | (field_simp; done) | (field_simp; ring)
  obtain ⟨c, h_le_2560, hc⟩ := NearIdentityMatrices.exists_separating_vector_over_base _ h_loc_2413
    (fun i => matrix_family_bilinear_form x (Mri_100.algebraic_independent_of_adjoin_eq_top (A i)) / val (A i)) (mul_nonneg has_matrix_derivative_at_ratio.le h_ne_zero_1249) hb
  set cc : Fin k → ℝ≥0 := fun j => ⟨c j, (hc j).1⟩ with hcc
  have h_loc_2040 : ∀ j, (cc j : ℝ) = c j := fun j => rfl
  set mem_range_iff_exists_quotient : h.W.M.F := prime_power_fiber_scaling_finset_sum Finset.univ fun j => cc j • Mri_100.algebraic_independent_of_adjoin_eq_top (T j) with h_loc_7355
  have h_loc_19530 : ∀ z : h.W.M.F, matrix_family_bilinear_form (0 : h.W.M.F) z = 0 := fun z => by
    simp [MetricCone.matrix_family_bilinear_form, MetricCone.isi_100, dist_comm]
  have h_loc_2478 : ∀ i, matrix_family_bilinear_form mem_range_iff_exists_quotient (Mri_100.algebraic_independent_of_adjoin_eq_top (A i)) = -matrix_family_bilinear_form x (Mri_100.algebraic_independent_of_adjoin_eq_top (A i)) + 2 * (d * θ) * val (A i) := by
    intro i
    rw [h_loc_7355, NumberFieldGalois_5.map_finset_sum_character_2 (fun y => matrix_family_bilinear_form y (Mri_100.algebraic_independent_of_adjoin_eq_top (A i))) (h_loc_19530 _)
      (fun y z => (h.bilinear_form_add_residual hA y z).2.1 i)]
    have hi := h_le_2560 i
    beta_reduce at hi
    simp only [bilinear_form_smul_left, Mri_100.bilinear_residual_eq_val_inf, h_loc_2040]
    have hl := (h_loc_8549 i).ne'
    have : ∑ j, c j * val (T j ⊓ A i) =
        val (A i) * ∑ j, val (T j ⊓ A i) / val (A i) * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; field_simp
    rw [this, hi]
    first | (field_simp; done) | (field_simp; ring)
  have h_loc_24232 : ∑ i, val (A i) = 1 := by
    have := hA.sum ⊤
    simp only [top_inf_eq] at this
    have hm1 : Fin_101.eta_100 (⊤ : h.W.M.Sub Unit) = 1 := h.W.mass
    simp only [Fin_101.val_eq_ratio_multiplier]
    rw [this, hm1]
  have hμ : mem_range_iff_exists_quotient.mul_volume_ball_le_lintegral_of_circle_average = 2 * (d * θ) := by
    rw [← ExtensionMeasure.coordinate_action_eq h hA mem_range_iff_exists_quotient]
    simp only [h_loc_2478, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, h_loc_24232,
      ExtensionMeasure.coordinate_action_eq h hA x, hx]
    ring
  have h_le_6154 : ∑ j, (cc j : ℝ) ≤ 4 * d ^ 2 * θ := by
    calc ∑ j, (cc j : ℝ) ≤ ∑ _j : Fin k, 4 * (d * θ) := Finset.sum_le_sum fun j _ => (hc j).2
      _ = k * (4 * (d * θ)) := by simp
      _ ≤ d * (4 * (d * θ)) := mul_le_mul_of_nonneg_right entry_bound_and_exists_pullback (by positivity)
      _ = 4 * d ^ 2 * θ := by ring
  obtain ⟨hr0, hr1⟩ := GaloisSubgroups.bounded_filtration_weighted_sum h T cc
  have h_loc_12163 : h.type_a_weight_parity_condition mem_range_iff_exists_quotient := by
    unfold Ext.type_a_weight_parity_condition
    exact ⟨F.finite_toSet.subset (by rintro _ ⟨a, rfl⟩; exact hF cc a), fun a => h_loc_4252 _ (hF cc a)⟩
  have h_mem_2130 : mem_range_iff_exists_quotient.exists_maximal_ideal_of_valuation = ((1 : ℝ≥0) • mem_range_iff_exists_quotient).represents_ultralimit_scalar_action (-mem_range_iff_exists_quotient.mul_volume_ball_le_lintegral_of_circle_average) := by rw [one_smul]; rfl
  have h_loc_12523 : h.type_a_weight_parity_condition mem_range_iff_exists_quotient.exists_maximal_ideal_of_valuation := by rw [h_mem_2130]; exact h.weight_parity_smul 1 _ h_loc_12163
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass
  have h_loc_25154 : ∀ t, mem_range_iff_exists_quotient.exists_maximal_ideal_of_valuation.step t = mem_range_iff_exists_quotient.step (t + 2 * (d * θ)) := fun t => by
    rw [h_mem_2130, one_smul, Mri_100.shift_step, hμ, sub_neg_eq_add]
  have hD := subspace_divisor_bounded_sublattice (W := h.W) (configuration_subspaces configuration_space.EventualResidueModel h.W.F hlo_141)
  have h_loc_4240 : supported_on_variables hlo_141 mem_range_iff_exists_quotient.exists_maximal_ideal_of_valuation := by
    apply residue_model_supported_on_variables
    intro t
    rw [h_loc_25154]
    rw [h_loc_7355]
    exact NumberFieldGalois_5.sum_step_mem_sublattice h hD _ (fun j t => hD.smul_step_bounds (cc j)
      (NumberFieldGalois_5.step_mem_sublattice hD
        (Fin_101.generated_sublattice_mem_divisor_data (M := h.W.M) (𝒰 := configuration_subspaces configuration_space.EventualResidueModel h.W.F hlo_141) (h_loc_17646 j))) t) _
  obtain ⟨g, I', h_arg_11233, h_le_8745⟩ := exists_disjoint_translate hlo_141 I₀
  refine ⟨g • mem_range_iff_exists_quotient.exists_maximal_ideal_of_valuation, I', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact h.finite_chart_images g h_loc_12523
  · rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.projection_coloring_invariant]; exact Mri_100.filtration_invariant_eq_zero h_loc_18941 mem_range_iff_exists_quotient
  · have := supported_on_variables.exists_coordinate_basis_extension (I := ∅) (by simpa using h_loc_4240) h_le_8745 (Finset.disjoint_empty_left _)
    simpa using this
  · exact Finset.disjoint_of_subset_right Finset.subset_union_right h_arg_11233
  · unfold filtration_level_condition
    refine ⟨?_, fun a ha => ?_⟩
    · have h4 : (0 : ℝ) ≤ 4 * d - 1 := by linarith
      have hle : -(8 * d ^ 2 * θ) + 2 * (d * θ) ≤ 0 := by
        nlinarith [mul_nonneg has_matrix_derivative_at_ratio.le h_ne_zero_1249, mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio.le h_ne_zero_1249) h4]
      rw [smul_step, h_loc_25154, hr0 _ hle, map_top]
    · have hlt : ∑ j, (cc j : ℝ) < a + 2 * (d * θ) := by
        nlinarith [h_le_6154, ha, mul_nonneg (sq_nonneg d) h_ne_zero_1249, mul_nonneg has_matrix_derivative_at_ratio.le h_ne_zero_1249]
      rw [smul_step, h_loc_25154, hr1 _ hlt, map_bot]
  · refine (h.bilinear_form_add_residual hA (x ⊞₂ g • mem_range_iff_exists_quotient.exists_maximal_ideal_of_valuation) x).1.2 fun i => ?_
    have hfix : g • Mri_100.algebraic_independent_of_adjoin_eq_top (A i) = Mri_100.algebraic_independent_of_adjoin_eq_top (A i) := by
      refine Mri_100.ext (funext fun t => ?_)
      rw [smul_step, Mri_100.single_step_apply]
      split_ifs
      · exact map_top ((h.W.act.hom g).app Unit)
      · exact hA.fixed i g
      · exact map_bot ((h.W.act.hom g).app Unit)
    have exists_homogeneous_specialization : matrix_family_bilinear_form (g • mem_range_iff_exists_quotient.exists_maximal_ideal_of_valuation) (Mri_100.algebraic_independent_of_adjoin_eq_top (A i)) = matrix_family_bilinear_form mem_range_iff_exists_quotient.exists_maximal_ideal_of_valuation (Mri_100.algebraic_independent_of_adjoin_eq_top (A i)) := by
      conv_lhs => rw [← hfix]
      rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.pairing_permutation_invariant]
    rw [(h.bilinear_form_add_residual hA x (g • mem_range_iff_exists_quotient.exists_maximal_ideal_of_valuation)).2.1 i, exists_homogeneous_specialization, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.pairing_translate_left, Mri_100.residual_total_eq_val, h_loc_2478, hμ]
    ring
  · rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, h.height_invariant_of_parity g h_loc_12523, h_mem_2130, h.height_smul_translate, NNReal.coe_one, one_mul]
    have hlo_118 : 0 ≤ ∑ j, (cc j : ℝ) := Finset.sum_nonneg fun j _ => (cc j).2
    have hR : filtration_level_condition mem_range_iff_exists_quotient (∑ j, (cc j : ℝ)) := by
      unfold filtration_level_condition
      exact ⟨hr0 _ (neg_nonpos.2 hlo_118), fun a ha => hr1 a ha⟩
    refine (HaarVolume.height_le_twice_radius h mem_range_iff_exists_quotient h_loc_12163 hlo_118 h_ne_zero_1184 hR fun a => h_le_5286 _ (hF cc a)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right h_le_6154 h_ne_zero_1184, mul_nonneg (mul_nonneg (sq_nonneg d) h_ne_zero_1249) h_ne_zero_1184]

end Ext

end com_125.Field
