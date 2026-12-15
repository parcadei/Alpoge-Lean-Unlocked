module
public import P.ThetaTripleProfileSmul_M14186
public import P.PrimePowerMulCircuit_M37994
public import P.InterpolantZero_M44058

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeResidueMeasure_1
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime]

section h_arg_5907
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem prime_profile_pairing_comm (γ γ' : ℝ → ℝ≥0) : pri_101 p γ γ' = pri_101 p γ' γ := by simp only [pri_101, mul_comm]
theorem prime_profile_pairing_zero (γ : ℝ → ℝ≥0) : pri_101 p γ 0 = 0 := by simp [pri_101]
theorem prime_profile_pairing_sum_right {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (hf : ∀ i ∈ s, InseparableResidueComparison p (f i)) :
    pri_101 p γ (∑ i ∈ s, f i) = ∑ i ∈ s, pri_101 p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prime_profile_pairing_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, InseparableResidueComparison p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, prime_profile_pairing_add_right_1 (hf a (Finset.mem_insert_self a s)).1 (InseparableResidueComparison.pol_100 hs).1 hγ.1,
      ih hs]

abbrev tendsto_centered_value_log (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • window_indicator η l

omit [Fact p.Prime] in
theorem half_le_lower_factor (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : l / 2 ≤ lo η l := by
  rw [lo]
  nlinarith [h.eta_lt_quarter, h.exists_square_decomposition_of_quartic]
theorem profile_pairing_eq_square_mul (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l) = lo η l ^ 2 * det_scaled_evaluations_eq_smul η := by
  have exists_complex_extension_of_integral : 0 ≤ lo η l := by linarith [half_le_lower_factor h, h.exists_square_decomposition_of_quartic]
  rw [← h.window_indicator_moments.1, ← MeasureTheory.integral_const_mul, pri_101]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ, exists_complex_extension_of_integral, pow_two]
theorem distinct_lines_orthogonal {l' : ℝ} (h : specialize_at_vanishing_parameter η l ≤ lo η l') : pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l') = 0 := by
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ exists_group_factorization η l
  · simp [window_indicator, show μ ∉ exists_group_factorization η l' from fun h' => (h'.1.trans hμ.2).not_ge h]
  · simp [window_indicator, hμ]
theorem pairing_sum_eq_sum_self_pairings {Λ : Finset ℝ} (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) (hI : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) :
    pri_101 p (∑ l ∈ Λ, tendsto_centered_value_log η l) (∑ l ∈ Λ, tendsto_centered_value_log η l) = ∑ l ∈ Λ, pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l) := by
  have pf : ∀ l ∈ Λ, InseparableResidueComparison p (tendsto_centered_value_log η l) := fun l hl => (residue_comparison_of_window_subset (hI l hl)).smul _
  rw [prime_profile_pairing_sum_right (InseparableResidueComparison.pol_100 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [prime_profile_pairing_comm, prime_profile_pairing_sum_right (pf l hl) pf]
  refine Finset.sum_eq_single_of_mem l hl fun l' hl' ne => ?_
  rcases ne.lt_or_gt with lt | lt
  · rw [prime_profile_pairing_comm, distinct_lines_orthogonal (h.disjoint_span_image_1 l' hl' l hl lt)]
  · exact distinct_lines_orthogonal (h.disjoint_span_image_1 l hl l' hl' lt)
theorem centered_profile_le_recursive_bound {U : Set ℝ} (h : exists_group_factorization η l ⊆ U) : tendsto_centered_value_log η l ≤ recursive_weight_bound U := fun μ => by
  by_cases hμ : μ ∈ exists_group_factorization η l
  · simpa [window_indicator, recursive_weight_bound, hμ, h hμ] using Real.toNNReal_le_toNNReal hμ.1.le
  · simp [window_indicator, hμ]
theorem linear_coefficient_le_profile_pairing (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) {t : ℝ} (ht : 0 < t) (mem_base_of_mem_dvr_localizations : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η) ≤ 4 * t * pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l) ∧
      2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η ≤ 8 * t * pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l) := by
  have eta_pos := h.eta_pos
  have lie_subspace_compatible_of_equivariance : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [h.abs_entry_list_prod_le.1]
  have mat_110 := half_le_lower_factor h
  have one : 1 ≤ lo η l ^ 2 := one_le_pow₀ (by linarith [h.exists_square_decomposition_of_quartic])
  have sq : l ^ 2 ≤ 4 * lo η l ^ 2 := by nlinarith [h.exists_square_decomposition_of_quartic]
  rw [profile_pairing_eq_square_mul h]
  have low : η / 2 ≤ lo η l ^ 2 * det_scaled_evaluations_eq_smul η := h.abs_entry_list_prod_le.1.trans (le_mul_of_one_le_left lie_subspace_compatible_of_equivariance one)
  have err : 2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η ≤ 8 * η ^ 2 * (lo η l ^ 2 * det_scaled_evaluations_eq_smul η) := by
    nlinarith [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg η) lie_subspace_compatible_of_equivariance)]
  generalize lo η l ^ 2 * det_scaled_evaluations_eq_smul η = P at low err
  have P0 : 0 ≤ P := by linarith
  have h_loc_20941 : η ≤ t := hη.trans (by nlinarith)
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, err.trans ?_⟩, err.trans (mul_le_mul_of_nonneg_right ?_ P0)⟩
  · have : η ^ 2 ≤ t ^ 2 * (2 * P) := by rw [pow_two η]; exact mul_le_mul hη (by linarith) eta_pos.le (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right this P0]
  · nlinarith [h.eta_lt_quarter]
end h_arg_5907

variable {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

theorem exists_common_pairing_cone {A B : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 A B)) : ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧
    (∀ {γ j}, InseparableResidueComparison p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, InseparableResidueComparison p γ → InseparableResidueComparison p γ' → j ≤ n → j' ≤ n → matrix_family_bilinear_form (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : siegel_uniformization_1 fun ω α => ![A, B] α ω := by
    convert hE.comp (uniform_fibers_of_equiv (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, ske_100⟩ := S.exists_additive_pairing_cone_2 two
  have gen : ∀ {γ j} (E : characteristic_locus → ZMod (p ^ n)), InseparableResidueComparison p γ → j ≤ n → Cone (S.exists_finite_bihomogeneous_relations n E) (S.G γ n j E) :=
    fun E hγ hj => .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (gen A hγ hj), mem 1 _ (gen B hγ hj)⟩,
    fun hγ hγ' hj hj' => ske_100 0 1 _ _ Fin.zero_ne_one (gen A hγ hj) (gen B hγ' hj')⟩

theorem paired_family_add (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) {A B : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 (exi_114 A B)) : S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨ℒ, flat, mem, -⟩ := exists_common_pairing_cone S hE
  obtain ⟨hA, hB, -⟩ := uniform_pair_iff.1 hE
  rw [S.translate_eq_phase_mul hγ hγ' hj hA, S.translate_eq_phase_mul hγ hγ' hj' hB,
    flat.partial_add_interchange (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2]

theorem matrix_family_bilinear_form_nonneg (hγ : InseparableResidueComparison p γ) {j : ℕ} (hj : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {u : W.M.F}
    (hu : admissible_parameter u) : 0 ≤ matrix_family_bilinear_form u (S.G γ n j E) :=
  (bilinear_form_nonneg_of_equivariant (S.equivariant_filtration_of_le hγ hj) (S.g_mono_of_inseparable_residue_comparison hγ hγ le_rfl le_rfl hj) hE hu).trans_eq (matrix_family_pairing_comm _ _)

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
theorem uniformization_add_left : siegel_uniformization_1 (exi_114 (fun ω => X ω + Y ω) Y) := by simpa only [one_mul] using PrimeResidueMeasures.uniformization_shear_1 hE 1

theorem projective_filtration_add (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (v) : projective_filtration_family S (γ + γ') X Y v = projective_filtration_family S γ X Y v ⊞₂ projective_filtration_family S γ' X Y v := by
  obtain ⟨hX, hY, -⟩ := uniform_pair_iff.1 hE
  simp only [projective_filtration_family, reduction_pair_map]
  rw [← theta_triple_profile_add, paired_family_add S hγ hγ' le_rfl m.le_succ (uniformization_add_left hE), S.translate_eq_phase_mul hγ hγ' le_rfl hX,
    S.translate_eq_phase_mul hγ hγ' le_rfl hY]
theorem projective_reduction_add_1 (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (v) : projective_reduction_family S (γ + γ') X Y v = projective_reduction_family S γ X Y v ⊞₂ projective_reduction_family S γ' X Y v := by
  obtain ⟨hS, hY, -⟩ := uniform_pair_iff.1 (uniformization_add_left hE)
  simp only [projective_reduction_family, residue_endpoint_data]
  rw [← theta_triple_profile_add, paired_family_add S hγ hγ' le_rfl m.le_succ hE, S.translate_eq_phase_mul hγ hγ' le_rfl hS, S.translate_eq_phase_mul hγ hγ' le_rfl hY]

omit [W.IsDense] in
theorem projective_family_properties {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, siegel_uniformization_1 E → observable_relation E (exi_114 X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (projective_filtration_family S γ X Y v) ∧ P (projective_reduction_family S γ X Y v) := by
  obtain ⟨hX, hY, -⟩ := uniform_pair_iff.1 hE
  have x := h _ le_rfl X hX fun _ _ e => congrArg Prod.fst e
  have y := fun j hj => h j hj Y hY fun _ _ e => congrArg Prod.snd e
  have s := h _ le_rfl _ (uniform_pair_iff.1 (uniformization_add_left hE)).1 fun _ _ e =>
    congrArg (fun a : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => a.1 + a.2) e
  exact ⟨theta_triple_profile_satisfies x (box _ _ s (y _ m.le_succ)) (y _ le_rfl) v, theta_triple_profile_satisfies (box _ _ x (y _ m.le_succ)) s (y _ le_rfl) v⟩

theorem projective_reduction_membership (hγ : InseparableResidueComparison p γ) (v) : bou_100 (exi_114 X Y) (projective_filtration_family S γ X Y v) ∧ bou_100 (exi_114 X Y) (projective_reduction_family S γ X Y v) :=
  projective_family_properties S hE (fun x y hx hy => (box_cone_and_is_closed_of_bounded_parameters _).1.box x hx y hy)
    (fun _ hj _ hle_121 fn => ((S.equivariant_filtration_of_le hγ hj).eqv.exists_base_coordinates_of_galois_stable_line hle_121).mono fn) v
theorem projective_pairings_nonnegative (hγ : InseparableResidueComparison p γ) {u : W.M.F} (hu : admissible_parameter u) (v) :
    0 ≤ matrix_family_bilinear_form u (projective_filtration_family S γ X Y v) ∧ 0 ≤ matrix_family_bilinear_form u (projective_reduction_family S γ X Y v) :=
  projective_family_properties S hE (P := fun x => 0 ≤ matrix_family_bilinear_form u x) (fun x y hx hy => (add_nonneg hx hy).trans (pairing_box_add_of_opposite u x y))
    (fun _ hj _ hle_121 _ => matrix_family_bilinear_form_nonneg S hγ hj hle_121 hu) v

theorem projective_filtration_residue_bound (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (le : γ ≤ γ') :
    isi_100 (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S γ X Y)) ^ 2 ≤ matrix_family_bilinear_form (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S γ X Y)) (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S γ' X Y)) ∧
    isi_100 (linear_relation_space p (projective_residue_finset p) (projective_reduction_family S γ X Y)) ^ 2 ≤ matrix_family_bilinear_form (linear_relation_space p (projective_residue_finset p) (projective_reduction_family S γ X Y)) (linear_relation_space p (projective_residue_finset p) (projective_reduction_family S γ' X Y)) := by
  have com_108 : InseparableResidueComparison p (γ' - γ) := hγ'.fg_adjoin_and_is_transcendence_basis hγ.1.1
  have split : γ' = γ + (γ' - γ) := funext fun μ => (add_tsub_cancel_of_le (le μ)).symm
  constructor
  · refine linear_relation_pairing_bound p (r := projective_filtration_family S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← projective_filtration_add S hE hγ com_108, ← split]
    · exact ((projective_pairings_nonnegative S hE com_108 ((finite_modification_preserves_boundedness (fun v _ => (projective_reduction_membership S hE hγ v).1) s).parameter_condition_of_local hE.1) v).1).trans_eq
        (matrix_family_pairing_comm _ _)
  · refine linear_relation_pairing_bound p (r := projective_reduction_family S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← projective_reduction_add_1 S hE hγ com_108, ← split]
    · exact ((projective_pairings_nonnegative S hE com_108 ((finite_modification_preserves_boundedness (fun v _ => (projective_reduction_membership S hE hγ v).2) s).parameter_condition_of_local hE.1) v).2).trans_eq
        (matrix_family_pairing_comm _ _)

theorem weighted_average_pairing_eq (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (s : ZMod p) :
    matrix_family_bilinear_form (weighted_residue_average S γ X Y s) (weighted_residue_average S γ' X Y s) = (8 * m + 5) * pri_101 p γ γ' := by
  have hle_121 := PrimeResidueMeasures.uniformization_shear_1 hE (s.val : ZMod (p ^ (m + 1)))
  have frame : ∀ {γ}, InseparableResidueComparison p γ → S.G γ (m + 1) (m + 1) X ⊞₂ S.G γ (m + 1) (m + 1) Y =
      S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂ S.G γ (m + 1) (m + 1) Y :=
    fun hγ => by simpa only [pow_zero, one_mul] using (S.prime_power_mul_circuit (i := 0) hγ le_rfl le_rfl le_rfl s.val X Y hE).symm
  obtain ⟨ℒ, flat, mem, ske_100⟩ := exists_common_pairing_cone S hle_121
  obtain ⟨hA, hY, -⟩ := uniform_pair_iff.1 hle_121
  simp only [weighted_residue_average, paired_residue_value_1]
  rw [frame hγ, frame hγ']
  generalize (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) = A at *
  have right : ∀ {z}, z ∈ ℒ → ∀ {γ}, InseparableResidueComparison p γ → matrix_family_bilinear_form z ((S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) m Y)) = 2 * matrix_family_bilinear_form z (S.G γ (m + 1) (m + 1) A) +
        matrix_family_bilinear_form z (S.G γ (m + 1) (m + 1) Y) + matrix_family_bilinear_form z (S.G γ (m + 1) m Y) := fun hz _ hγ => by
    obtain ⟨a, b⟩ := mem hγ le_rfl
    have c := (mem hγ m.le_succ).2
    rw [flat.add _ (flat.box _ a _ b) _ (flat.box _ a _ c) _ hz, flat.add _ a _ b _ hz, flat.add _ a _ c _ hz]
    ring
  obtain ⟨a, b⟩ := mem hγ le_rfl
  have c := (mem hγ m.le_succ).2
  rw [right (flat.box _ (flat.box _ a _ b) _ (flat.box _ a _ c)) hγ', matrix_family_pairing_comm _ (S.G γ' _ _ A),
    matrix_family_pairing_comm _ (S.G γ' _ (m + 1) Y), matrix_family_pairing_comm _ (S.G γ' _ m Y), right (mem hγ' le_rfl).1 hγ, right (mem hγ' le_rfl).2 hγ,
    right (mem hγ' m.le_succ).2 hγ, ske_100 hγ' hγ le_rfl le_rfl, ske_100 hγ' hγ le_rfl m.le_succ,
    matrix_family_pairing_comm (S.G γ' _ (m + 1) Y) (S.G γ _ _ A), matrix_family_pairing_comm (S.G γ' _ m Y) (S.G γ _ _ A), ske_100 hγ hγ' le_rfl le_rfl,
    ske_100 hγ hγ' le_rfl m.le_succ, S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hA,
    S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ le_rfl m.le_succ hY,
    S.gram _ _ _ _ _ _ hγ' hγ m.le_succ le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ m.le_succ m.le_succ hY,
    min_self, min_self, min_eq_right m.le_succ, min_eq_left m.le_succ, prime_profile_pairing_comm γ' γ]
  push_cast
  ring

theorem norm_sq_eq_prime_pairing_mul (hγ : InseparableResidueComparison p γ) (s : ZMod p) : isi_100 (weighted_residue_average S γ X Y s) ^ 2 = (8 * m + 5) * pri_101 p γ γ := by
  rw [← pairing_self_eq_norm_sq, weighted_average_pairing_eq S hE hγ hγ]
theorem weighted_residue_average_sq_identity (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (s : ZMod p) :
    dist (weighted_residue_average S γ X Y s) (weighted_residue_average S γ' X Y s) ^ 2 = (8 * m + 5) * summable_on_cone_of_polynomial_bound p γ γ' := by
  rw [dist_sq_eq_symm_integral, norm_sq_eq_prime_pairing_mul S hE hγ, norm_sq_eq_prime_pairing_mul S hE hγ', weighted_average_pairing_eq S hE hγ hγ', profile_distance_expansion hγ.1 hγ'.1]
  ring
theorem weighted_residue_average_add (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (s : ZMod p) :
    weighted_residue_average S (γ + γ') X Y s = weighted_residue_average S γ X Y s ⊞₂ weighted_residue_average S γ' X Y s := by
  have sum := hγ.add hγ'
  have norm : isi_100 (weighted_residue_average S γ X Y s ⊞₂ weighted_residue_average S γ' X Y s) ^ 2 = (8 * m + 5) * pri_101 p (γ + γ') (γ + γ') := by
    rw [norm_add_sq_1, norm_sq_eq_prime_pairing_mul S hE hγ, norm_sq_eq_prime_pairing_mul S hE hγ', weighted_average_pairing_eq S hE hγ hγ', prime_profile_pairing_add_right_1 hγ.1 hγ'.1 sum.1,
      prime_profile_pairing_comm (γ + γ') γ, prime_profile_pairing_comm (γ + γ') γ', prime_profile_pairing_add_right_1 hγ.1 hγ'.1 hγ.1, prime_profile_pairing_add_right_1 hγ.1 hγ'.1 hγ'.1, prime_profile_pairing_comm γ' γ]
    ring
  refine add_of_eventual_residue_model ((sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 ?_) ?_
  · rw [norm, norm_sq_eq_prime_pairing_mul S hE sum]
  · rw [norm, weighted_average_pairing_eq S hE sum hγ, weighted_average_pairing_eq S hE sum hγ', prime_profile_pairing_add_right_1 hγ.1 hγ'.1 sum.1, mul_add]
theorem sum_bilinear_form_le_of_residue_average {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, InseparableResidueComparison p (f i)) (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, matrix_family_bilinear_form u (weighted_residue_average S (f i) X Y s) ≤ matrix_family_bilinear_form u (weighted_residue_average S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have zero := norm_sq_eq_prime_pairing_mul S hE InseparableResidueComparison.exists_bounded_local_ideal_expansion s
    rw [prime_profile_pairing_zero, mul_zero, pow_eq_zero_iff two_ne_zero, gauge_eq_zero_iff] at zero
    rw [Finset.sum_empty, Finset.sum_empty, zero, bilinear_form_zero_right]
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, InseparableResidueComparison p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weighted_residue_average_add S hE (hf a (Finset.mem_insert_self a t)) (InseparableResidueComparison.pol_100 ht)]
    exact (add_le_add le_rfl (ih ht)).trans (pairing_box_add_of_opposite ..)

end Ari_102.Pri_101.PrimeResidueMeasure_1
