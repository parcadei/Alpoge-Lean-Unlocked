module
public import P.ThetaTripleProfileSmul_M86371
public import P.PrimePowerMulCircuit_M91208
public import P.InterpolantZero_M29110

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidueMeasure_1
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime]

section h_arg_5907
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem prime_profile_pairing_comm (γ γ' : ℝ → ℝ≥0) : pri_101 p γ γ' = pri_101 p γ' γ := by
  simp only [pri_101, mul_comm]

theorem prime_profile_pairing_zero (γ : ℝ → ℝ≥0) : pri_101 p γ 0 = 0 := by
  simp [pri_101]

theorem prime_profile_pairing_sum_right {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ)
    (hf : ∀ i ∈ s, InseparableResidueComparison p (f i)) : pri_101 p γ (∑ i ∈ s, f i) = ∑ i ∈ s, pri_101 p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prime_profile_pairing_zero]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, prime_profile_pairing_add_right_1 hf.1.1 (InseparableResidueComparison.pol_100 hf.2).1 hγ.1, ih hf.2]

abbrev tendsto_centered_value_log (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • window_indicator η l

omit [Fact p.Prime] in
theorem half_le_lower_factor (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : l / 2 ≤ lo η l := by
  unfold lo
  nlinarith [h.exists_quartic_decomposition, h.eta_lt_quarter]

theorem profile_pairing_eq_square_mul (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) :
    pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l) = lo η l ^ 2 * det_scaled_evaluations_eq_smul η := by
  have exists_complex_extension_of_integral : 0 ≤ lo η l := le_trans (by linarith [h.exists_quartic_decomposition]) (half_le_lower_factor h)
  have e : ∀ μ, (tendsto_centered_value_log η l μ : ℝ) * tendsto_centered_value_log η l μ = lo η l ^ 2 * (window_indicator η l μ : ℝ) := fun μ => by
    by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ, Real.coe_toNNReal _ exists_complex_extension_of_integral, sq]
  simp only [pri_101, e, MeasureTheory.integral_const_mul, h.window_indicator_moments.1]

theorem distinct_lines_orthogonal {l' : ℝ} (h : specialize_at_vanishing_parameter η l ≤ lo η l') : pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l') = 0 := by
  have e : ∀ μ, (tendsto_centered_value_log η l μ : ℝ) * tendsto_centered_value_log η l' μ = 0 := fun μ => by
    by_cases hμ : μ ∈ exists_group_factorization η l
    · have : μ ∉ exists_group_factorization η l' := fun h' => lt_irrefl μ ((hμ.2.trans_le h).trans h'.1)
      simp [window_indicator, this]
    · simp [window_indicator, hμ]
  unfold pri_101
  rw [MeasureTheory.integral_congr_ae (.of_forall e), MeasureTheory.integral_zero]

theorem pairing_sum_eq_sum_self_pairings {Λ : Finset ℝ} (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) (hI : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) :
    pri_101 p (∑ l ∈ Λ, tendsto_centered_value_log η l) (∑ l ∈ Λ, tendsto_centered_value_log η l) =
      ∑ l ∈ Λ, pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l) := by
  have pf : ∀ l ∈ Λ, InseparableResidueComparison p (tendsto_centered_value_log η l) := fun l hl => (residue_comparison_of_window_subset (hI l hl)).smul _
  rw [prime_profile_pairing_sum_right (InseparableResidueComparison.pol_100 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [prime_profile_pairing_comm, prime_profile_pairing_sum_right (pf l hl) pf]
  refine Finset.sum_eq_single l (fun l' hl' ne => ?_) (absurd hl)
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [prime_profile_pairing_comm]
    exact distinct_lines_orthogonal (h.disjoint_span_image_1 l' hl' l hl lt)
  · exact distinct_lines_orthogonal (h.disjoint_span_image_1 l hl l' hl' lt)

theorem centered_profile_le_recursive_bound {U : Set ℝ} (h : exists_group_factorization η l ⊆ U) : tendsto_centered_value_log η l ≤ recursive_weight_bound U := by
  intro μ
  by_cases hμ : μ ∈ exists_group_factorization η l
  · simp [window_indicator, recursive_weight_bound, hμ, h hμ]
    exact Real.toNNReal_le_toNNReal hμ.1.le
  · simp [window_indicator, hμ]

theorem linear_coefficient_le_profile_pairing (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) {t : ℝ} (ht : 0 < t) (mem_base_of_mem_dvr_localizations : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η) ≤ 4 * t * pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l) ∧
      2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η ≤ 8 * t * pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l) := by
  rw [profile_pairing_eq_square_mul h]
  have eta_pos := h.eta_pos
  have eta_lt_quarter := h.eta_lt_quarter
  have exists_square_decomposition_of_quartic := h.exists_quartic_decomposition
  have hw : 2 * η / 3 ≤ det_scaled_evaluations_eq_smul η := by
    have := Real.one_sub_inv_le_log_of_pos
      (div_pos (by linarith) (by linarith) : 0 < (1 + η / 2) / (1 - η / 4))
    have key : (1 - η / 4) / (1 + η / 2) ≤ 1 - 2 * η / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [inv_div] at this
    unfold det_scaled_evaluations_eq_smul
    linarith
  have hL : 15 / 16 * l ≤ lo η l := by unfold lo; nlinarith
  set L := lo η l
  have hl : l ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  have h_le_1167 : η * η ≤ t ^ 2 * η := mul_le_mul_of_nonneg_right hη eta_pos.le
  have wei_121 : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, ?_⟩
  · calc _ = η * η * l ^ 2 * (2 * det_scaled_evaluations_eq_smul η) := by ring
      _ ≤ t ^ 2 * (3 / 2 * det_scaled_evaluations_eq_smul η) * (2 * L ^ 2) * (2 * det_scaled_evaluations_eq_smul η) := by gcongr; nlinarith
      _ ≤ _ := by
        nlinarith [mul_nonneg (by positivity :      0 ≤ t ^ 2 * L ^ 2 * det_scaled_evaluations_eq_smul η ^ 2)
          (by nlinarith : 0 ≤ 16 * L ^ 2 - 6)]
  · have := mul_le_mul hl (by nlinarith : η * η ≤ t / 4) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this wei_121]
end h_arg_5907

variable {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

omit [W.IsDense] in
private theorem cone_add_add_swap {ℒ : Set W.M.F} (h : AdditivePairingCone ℒ) {a b c d : W.M.F} (ha : a ∈ ℒ) (hb : b ∈ ℒ)
    (hc : c ∈ ℒ) (hd : d ∈ ℒ) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.indep_pair_reassoc ha hb (h.box _ hc _ hd), ← h.indep_pair_reassoc hb hc hd, binary_sum_comm b c, h.indep_pair_reassoc hc hb hd,
    ← h.indep_pair_reassoc ha hc (h.box _ hb _ hd)]

theorem exists_common_pairing_cone {A B : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 A B)) :
    ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧
    (∀ {γ j}, InseparableResidueComparison p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, InseparableResidueComparison p γ → InseparableResidueComparison p γ' → j ≤ n → j' ≤ n →
      matrix_family_bilinear_form (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : siegel_uniformization_1 fun ω α => ![A, B] α ω := by
    convert hE.comp (uniform_fibers_of_equiv (finTwoArrowEquiv _).symm) using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, ske_100⟩ := S.exists_additive_pairing_cone_2 two
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)),
    mem 1 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩))⟩, fun hγ hγ' hj hj' =>
    ske_100 0 1 _ _ (by decide) (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)) (.gen (.inl ⟨_, _, hγ', hj', rfl⟩))⟩

theorem paired_family_add (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    {A B : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 A B)) :
    S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨eval_det_mul_det_mem, h_loc_23199, -⟩ := uniform_pair_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := exists_common_pairing_cone S hE
  rw [S.translate_eq_phase_mul hγ hγ' hj eval_det_mul_det_mem, S.translate_eq_phase_mul hγ hγ' hj' h_loc_23199]
  exact cone_add_add_swap flat (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2

theorem matrix_family_bilinear_form_nonneg (hγ : InseparableResidueComparison p γ) {j : ℕ} (hj : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E)
    {u : W.M.F} (hu : admissible_parameter u) : 0 ≤ matrix_family_bilinear_form u (S.G γ n j E) := by
  rw [matrix_family_pairing_comm]
  exact bilinear_form_nonneg_of_equivariant (S.equivariant_filtration_of_le hγ hj) (S.g_mono_of_inseparable_residue_comparison hγ hγ le_rfl le_rfl hj) hE hu

variable {m : ℕ} {X Y : characteristic_locus → ZMod (p ^ (m + 1))}

abbrev projective_filtration_family (γ : ℝ → ℝ≥0) (X Y : characteristic_locus → ZMod (p ^ (m + 1))) : OnePoint (padic_matrix_set_transform p) → W.M.F :=
  reduction_pair_map (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev projective_reduction_family (γ : ℝ → ℝ≥0) (X Y : characteristic_locus → ZMod (p ^ (m + 1))) : OnePoint (padic_matrix_set_transform p) → W.M.F :=
  residue_endpoint_data (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev weighted_residue_average (γ : ℝ → ℝ≥0) (X Y : characteristic_locus → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  paired_residue_value_1 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : siegel_uniformization_1 (exi_114 X Y))
include hE

omit [W.IsDense] in
private theorem siegel_uniformization_shear (c : ℕ) :
    siegel_uniformization_1 (exi_114 (fun ω => X ω + (c : ZMod (p ^ (m + 1))) * Y ω) Y) := by
  simpa using PrimeResidueMeasures.siegel_uniformization_unit_shear hE 1 c

omit [W.IsDense] in
theorem uniformization_add_left : siegel_uniformization_1 (exi_114 (fun ω => X ω + Y ω) Y) := by
  simpa using siegel_uniformization_shear hE 1

theorem projective_filtration_add (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (v) :
    projective_filtration_family S (γ + γ') X Y v = projective_filtration_family S γ X Y v ⊞₂ projective_filtration_family S γ' X Y v := by
  obtain ⟨h_loc_6993, h_loc_7414, -⟩ := uniform_pair_iff.1 hE
  simp only [projective_filtration_family, reduction_pair_map]
  rw [paired_family_add S hγ hγ' le_rfl m.le_succ (uniformization_add_left hE), S.translate_eq_phase_mul hγ hγ' le_rfl h_loc_6993,
    S.translate_eq_phase_mul hγ hγ' le_rfl h_loc_7414, theta_triple_profile_add]

theorem projective_reduction_add_1 (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (v) :
    projective_reduction_family S (γ + γ') X Y v = projective_reduction_family S γ X Y v ⊞₂ projective_reduction_family S γ' X Y v := by
  obtain ⟨-, h_loc_7414, -⟩ := uniform_pair_iff.1 hE
  simp only [projective_reduction_family, residue_endpoint_data]
  rw [paired_family_add S hγ hγ' le_rfl m.le_succ hE,
    S.translate_eq_phase_mul hγ hγ' le_rfl (uniform_pair_iff.1 (uniformization_add_left hE)).1, S.translate_eq_phase_mul hγ hγ' le_rfl h_loc_7414, theta_triple_profile_add]

omit [W.IsDense] in
theorem projective_family_properties {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, siegel_uniformization_1 E → observable_relation E (exi_114 X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (projective_filtration_family S γ X Y v) ∧ P (projective_reduction_family S γ X Y v) := by
  obtain ⟨h_loc_6993, h_loc_7414, -⟩ := uniform_pair_iff.1 hE
  have top := h (m + 1) le_rfl
  have low := h m m.le_succ Y h_loc_7414 fun _ _ e => congrArg Prod.snd e
  have tX := top X h_loc_6993 fun _ _ e => congrArg Prod.fst e
  have rin_100 := top Y h_loc_7414 fun _ _ e => congrArg Prod.snd e
  have residue_parameter_endomorphism := top _ (uniform_pair_iff.1 (uniformization_add_left hE)).1 fun _ _ e => by
    simp only [exi_114, Prod.mk.injEq] at e
    simp only [e.1, e.2]
  exact ⟨theta_triple_profile_satisfies tX (box _ _ residue_parameter_endomorphism low) rin_100 v, theta_triple_profile_satisfies (box _ _ tX low) residue_parameter_endomorphism rin_100 v⟩

theorem projective_reduction_membership (hγ : InseparableResidueComparison p γ) (v) :
    bou_100 (exi_114 X Y) (projective_filtration_family S γ X Y v) ∧ bou_100 (exi_114 X Y) (projective_reduction_family S γ X Y v) :=
  projective_family_properties S hE (P := fun x => bou_100 (exi_114 X Y) x) (fun _ _ hx hy => (box_cone_and_is_closed_of_bounded_parameters _).1.box _ hx _ hy)
    (fun _ hj _ hle_121 f => ((S.equivariant_filtration_of_le hγ hj).eqv.exists_base_coordinates_of_galois_stable_line hle_121).mono f) v

theorem projective_pairings_nonnegative (hγ : InseparableResidueComparison p γ) {u : W.M.F} (hu : admissible_parameter u) (v) :
    0 ≤ matrix_family_bilinear_form u (projective_filtration_family S γ X Y v) ∧ 0 ≤ matrix_family_bilinear_form u (projective_reduction_family S γ X Y v) :=
  projective_family_properties S hE (P := fun x => 0 ≤ matrix_family_bilinear_form u x)
    (fun _ _ hx hy => (nonneg_bilinear_cone_closed u).1.box _ hx _ hy)
    (fun _ hj _ hle_121 _ => matrix_family_bilinear_form_nonneg S hγ hj hle_121 hu) v

theorem projective_filtration_residue_bound (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (le : γ ≤ γ') :
    isi_100 (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S γ X Y)) ^ 2 ≤
      matrix_family_bilinear_form (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S γ X Y)) (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S γ' X Y)) ∧
    isi_100 (linear_relation_space p (projective_residue_finset p) (projective_reduction_family S γ X Y)) ^ 2 ≤
      matrix_family_bilinear_form (linear_relation_space p (projective_residue_finset p) (projective_reduction_family S γ X Y)) (linear_relation_space p (projective_residue_finset p) (projective_reduction_family S γ' X Y)) := by
  have hd := hγ'.fg_adjoin_and_is_transcendence_basis hγ.1.1
  have sum : γ + (γ' - γ) = γ' := funext fun μ => add_tsub_cancel_of_le (le μ)
  refine ⟨linear_relation_pairing_bound p (r := projective_filtration_family S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_,
    linear_relation_pairing_bound p (r := projective_reduction_family S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_⟩
  · rw [← projective_filtration_add S hE hγ hd, sum]
  · rw [matrix_family_pairing_comm]
    exact (projective_pairings_nonnegative S hE hd ((finite_modification_preserves_boundedness (fun v _ => (projective_reduction_membership S hE hγ v).1) s).parameter_condition_of_local hE.1) v).1
  · rw [← projective_reduction_add_1 S hE hγ hd, sum]
  · rw [matrix_family_pairing_comm]
    exact (projective_pairings_nonnegative S hE hd ((finite_modification_preserves_boundedness (fun v _ => (projective_reduction_membership S hE hγ v).2) s).parameter_condition_of_local hE.1) v).2

private theorem residue_shear_comparison (hγ : InseparableResidueComparison p γ) (s : ZMod p) :
    weighted_residue_average S γ X Y s = (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
      S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
        S.G γ (m + 1) m Y) := by
  have sh := S.prime_power_mul_circuit (i := 0) hγ le_rfl le_rfl (by omega) (s.val : ZMod (p ^ (m + 1))) X Y hE
  rw [pow_zero, one_mul] at sh
  simp only [weighted_residue_average, paired_residue_value_1]
  rw [← sh]

theorem weighted_average_pairing_eq (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (s : ZMod p) :
    matrix_family_bilinear_form (weighted_residue_average S γ X Y s) (weighted_residue_average S γ' X Y s) = (8 * m + 5) * pri_101 p γ γ' := by
  obtain ⟨eval_det_mul_det_mem, h_loc_7414, -⟩ := uniform_pair_iff.1 (siegel_uniformization_shear hE s.val)
  obtain ⟨ℒ, flat, mem, ske_100⟩ := exists_common_pairing_cone S (siegel_uniformization_shear hE s.val)
  have add_two_le_growth : ∀ {x y z w}, x ∈ ℒ → y ∈ ℒ → z ∈ ℒ → w ∈ ℒ →
      matrix_family_bilinear_form (x ⊞₂ y) (z ⊞₂ w) = matrix_family_bilinear_form x z + matrix_family_bilinear_form x w + matrix_family_bilinear_form y z + matrix_family_bilinear_form y w := by
    intro x y z w hx hy hz hw
    rw [flat.add _ hz _ hw _ (flat.box _ hx _ hy), matrix_family_pairing_comm _ z, matrix_family_pairing_comm _ w,
      flat.add _ hx _ hy _ hz, flat.add _ hx _ hy _ hw, matrix_family_pairing_comm z, matrix_family_pairing_comm z, matrix_family_pairing_comm w, matrix_family_pairing_comm w]
    ring
  obtain ⟨map_tensor_action_1, combine_algebra_blocks⟩ := mem hγ le_rfl
  obtain ⟨-, com_124⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [residue_shear_comparison S hE hγ, residue_shear_comparison S hE hγ', add_two_le_growth (flat.box _ map_tensor_action_1 _ combine_algebra_blocks) (flat.box _ map_tensor_action_1 _ com_124)
    (flat.box _ ma' _ mb') (flat.box _ ma' _ mc'), add_two_le_growth map_tensor_action_1 combine_algebra_blocks ma' mb', add_two_le_growth map_tensor_action_1 combine_algebra_blocks ma' mc',
    add_two_le_growth map_tensor_action_1 com_124 ma' mb', add_two_le_growth map_tensor_action_1 com_124 ma' mc', matrix_family_pairing_comm (S.G γ _ _ Y), matrix_family_pairing_comm (S.G γ _ m Y),
    ske_100 hγ hγ' le_rfl le_rfl, ske_100 hγ hγ' le_rfl m.le_succ, ske_100 hγ' hγ le_rfl le_rfl,
    ske_100 hγ' hγ le_rfl m.le_succ]
  have g := fun {j j' E} hj hj' (hle_121 : siegel_uniformization_1 E) => S.gram γ γ' (m + 1) j j' E hγ hγ' hj hj' hle_121
  simp only [DerivationEmbeddingInvariance.G, g le_rfl le_rfl eval_det_mul_det_mem, g le_rfl le_rfl h_loc_7414, g le_rfl m.le_succ h_loc_7414,
    g m.le_succ le_rfl h_loc_7414, g m.le_succ m.le_succ h_loc_7414, min_self, min_eq_right m.le_succ,
    min_eq_left m.le_succ]
  push_cast
  ring

theorem norm_sq_eq_prime_pairing_mul (hγ : InseparableResidueComparison p γ) (s : ZMod p) : isi_100 (weighted_residue_average S γ X Y s) ^ 2 = (8 * m + 5) * pri_101 p γ γ := by
  rw [← pairing_self_eq_norm_sq, weighted_average_pairing_eq S hE hγ hγ s]

theorem weighted_residue_average_sq_identity (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (s : ZMod p) :
    dist (weighted_residue_average S γ X Y s) (weighted_residue_average S γ' X Y s) ^ 2 = (8 * m + 5) * summable_on_cone_of_polynomial_bound p γ γ' := by
  have e := weighted_average_pairing_eq S hE hγ hγ' s
  have n1 := norm_sq_eq_prime_pairing_mul S hE hγ s
  have power_growth_estimate_of_le_pow := norm_sq_eq_prime_pairing_mul S hE hγ' s
  rw [matrix_family_bilinear_form] at e
  rw [profile_distance_expansion hγ.1 hγ'.1]
  linarith

theorem weighted_residue_average_add (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (s : ZMod p) :
    weighted_residue_average S (γ + γ') X Y s = weighted_residue_average S γ X Y s ⊞₂ weighted_residue_average S γ' X Y s := by
  obtain ⟨eval_det_mul_det_mem, h_loc_7414, -⟩ := uniform_pair_iff.1 (siegel_uniformization_shear hE s.val)
  obtain ⟨ℒ, flat, mem, -⟩ := exists_common_pairing_cone S (siegel_uniformization_shear hE s.val)
  obtain ⟨map_tensor_action_1, combine_algebra_blocks⟩ := mem hγ le_rfl
  obtain ⟨-, com_124⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [residue_shear_comparison S hE (hγ.add hγ'), residue_shear_comparison S hE hγ, residue_shear_comparison S hE hγ', S.translate_eq_phase_mul hγ hγ' le_rfl eval_det_mul_det_mem,
    S.translate_eq_phase_mul hγ hγ' le_rfl h_loc_7414, S.translate_eq_phase_mul (n := m + 1) hγ hγ' m.le_succ h_loc_7414,
    cone_add_add_swap flat map_tensor_action_1 ma' combine_algebra_blocks mb', cone_add_add_swap flat map_tensor_action_1 ma' com_124 mc']
  exact cone_add_add_swap flat (flat.box _ map_tensor_action_1 _ combine_algebra_blocks) (flat.box _ ma' _ mb') (flat.box _ map_tensor_action_1 _ com_124)
    (flat.box _ ma' _ mc')

theorem sum_bilinear_form_le_of_residue_average {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, InseparableResidueComparison p (f i))
    (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, matrix_family_bilinear_form u (weighted_residue_average S (f i) X Y s) ≤ matrix_family_bilinear_form u (weighted_residue_average S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := norm_sq_eq_prime_pairing_mul S hE InseparableResidueComparison.exists_bounded_local_ideal_expansion s
    rw [prime_profile_pairing_zero, mul_zero, sq_eq_zero_iff, isi_100, dist_eq_zero] at this
    simp [this, matrix_family_bilinear_form, isi_100]
  | insert a t ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weighted_residue_average_add S hE hf.1 (InseparableResidueComparison.pol_100 hf.2)]
    linarith [ih hf.2, pairing_box_add_of_opposite u (weighted_residue_average S (f a) X Y s) (weighted_residue_average S (∑ i ∈ t, f i) X Y s)]

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidueMeasure_1
