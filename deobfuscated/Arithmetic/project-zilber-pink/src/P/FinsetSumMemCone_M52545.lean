module
public import P.ExistsIterateCloseToConstant_M47972
public import P.BoundedParameterSetOfLoc_M68071
public import P.EntropyLeOfObservable_M67268
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsLipschitzRemainder_M12605
public import P.ExistsRelationWithNonzeroConstant_M69302
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable {K : Type} [Field K] (W : NormalizedMeasureAction K)

theorem dist_le_of_rare_disagreement_1 {Γ : Type} [Fintype Γ] {Z Z' : characteristic_locus → Γ} (h : Loc Z) (h' : Loc Z') {τ T : ℝ}
    (hτ : thi_100 (fun ω => Z ω ≠ Z' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2) (hT : Real.log (Fintype.card Γ) ≤ T) :
    dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') ≤ 2 * exists_uniform_approximation_exponent τ T := by
  set valuation_bound_polynomial_eval := thi_100 (fun ω => Z ω ≠ Z' ω) with hpe
  have h_le_5744 : 0 ≤ valuation_bound_polynomial_eval := by simp only [hpe, thi_100]; exact MeasureTheory.measureReal_nonneg
  have h_le_4907 : 0 ≤ τ := h_le_5744.trans hτ
  have hcard : ∀ Y : characteristic_locus → Γ, (Set.range Y).ncard ≤ Fintype.card Γ := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have h1 := disagreement_log_bound h h' (hcard Z)
  have h2 := disagreement_log_bound h' h (hcard Z')
  have hsym : thi_100 (fun ω => Z' ω ≠ Z ω) = valuation_bound_polynomial_eval := by simp only [hpe, ne_comm]
  have h_loc_7251 : H (exi_114 Z' Z) = H (exi_114 Z Z') := by
    apply le_antisymm
    · exact entropy_le_of_observable (h.exi_114 h') fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
    · exact entropy_le_of_observable (h'.exi_114 h) fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
  have h_loc_10850 : Real.binEntropy valuation_bound_polynomial_eval ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_le_5744, by linarith⟩ ⟨h_le_4907, by linarith⟩ hτ
  have exh_100 : valuation_bound_polynomial_eval * Real.log (Fintype.card Γ) ≤ τ * T :=
    mul_le_mul hτ hT (Real.log_natCast_nonneg _) h_le_4907
  have hA : H (exi_114 Z Z') - H Z' ≤ Real.binEntropy τ + τ * T := by linarith
  have hB : H (exi_114 Z Z') - H Z ≤ Real.binEntropy τ + τ * T := by
    rw [← h_loc_7251]; rw [hsym] at h2; linarith
  calc dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') ≤ √(H (exi_114 Z Z') - H Z') + √(H (exi_114 Z Z') - H Z) := prime_power_shift_estimate h h'
    _ ≤ exists_uniform_approximation_exponent τ T + exists_uniform_approximation_exponent τ T := add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    _ = 2 * exists_uniform_approximation_exponent τ T := by ring

section Box

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type}

theorem smul_finset_sum_character (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => c • u i := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, MetricCone.smul_metric_cone_box, ih]

theorem finset_sum_character_eq_single [DecidableEq σ] (s : Finset σ) (u : σ → X) {j : σ} (hj : j ∈ s)
    (h0 : ∀ i ∈ s, i ≠ j → u i = 0) : prime_power_fiber_scaling_finset_sum s u = u j := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, l.Nodup → (∀ i ∈ l, i ≠ j → u i = 0) →
      List.foldr (· ⊞₂ ·) 0 (l.map u) = if j ∈ l then u j else 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a l ih =>
      intro hnd hz
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2 fun i hi hij => hz i (List.mem_cons_of_mem a hi) hij
      simp only [List.map_cons, List.foldr_cons, ih']
      by_cases ha : a = j
      · subst ha
        simp [hnd.1]
      · rw [hz a (by simp) ha, MetricCone.zero_box_add_1]
        simp [List.mem_cons, Ne.symm ha]
  rw [key s.toList s.nodup_toList fun i hi hij => h0 i (Finset.mem_toList.1 hi) hij]
  simp [hj]

theorem foldr_add_mem_1 {𝒦 : Set X} (h : AdditivePairingCone 𝒦) (l : List σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    List.foldr (· ⊞₂ ·) 0 (l.map u) ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

theorem finset_sum_mem_cone {𝒦 : Set X} (h : AdditivePairingCone 𝒦) (s : Finset σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 :=
  foldr_add_mem_1 h _ hu

theorem add_add_interchange {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {a A b B : X} (ha : a ∈ 𝒦) (hA : A ∈ 𝒦) (hb : b ∈ 𝒦)
    (hB : B ∈ 𝒦) : a ⊞₂ A ⊞₂ (b ⊞₂ B) = a ⊞₂ b ⊞₂ (A ⊞₂ B) := by
  rw [h.indep_pair_reassoc ha hA (h.box _ hb _ hB), ← h.indep_pair_reassoc hA hb hB, binary_sum_comm A b, h.indep_pair_reassoc hb hA hB,
    ← h.indep_pair_reassoc ha hb (h.box _ hA _ hB)]

theorem sum_character_add_reindex {𝒦 : Set X} (h : AdditivePairingCone 𝒦) (s : Finset σ) {u v : σ → X} (hu : ∀ i, u i ∈ 𝒦)
    (wed_100 : ∀ i, v i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum s v = prime_power_fiber_scaling_finset_sum s fun i => u i ⊞₂ v i := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, add_add_interchange h (hu a) (foldr_add_mem_1 h l hu) (wed_100 a) (foldr_add_mem_1 h l wed_100)]

theorem polar_family_comparison_1 {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {z : X} (hz : z ∈ 𝒦) (s : Finset σ) {u : σ → X}
    (hu : ∀ i, u i ∈ 𝒦) : matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum s u) = ∑ i ∈ s, matrix_family_bilinear_form z (u i) := by
  rw [← Finset.sum_map_toList]
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [h.add _ (hu a) _ (foldr_add_mem_1 h l hu) _ hz, ih]

end Box

variable {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, characteristic_locus → Γ j}

omit [Fintype ι] in
theorem foldr_subtype_eq_foldr {I : ι → Finset prime_measure_index} (h_linIndep_45 : ∀ j, DependsOn (Z j) (I j : Set prime_measure_index))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    witt_lift_matrix_condition W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => witt_lift_matrix_condition W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← valuation_matrix_const (W := W) ()]
    exact valuation_matrix_eq_of_same_fibers (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set prime_measure_index) := by
      intro x y hxy
      funext j
      exact h_linIndep_45 j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (independent_sum_and_orthogonality (W := W) (indep_of_disjoint_supports (h_linIndep_45 a) hdl hdis)).1]
    apply valuation_matrix_eq_of_same_fibers
    · intro ω ω' e
      simp only [exi_114, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

theorem tuple_valuation_eq_sum {I : ι → Finset prime_measure_index} (h_linIndep_45 : ∀ j, DependsOn (Z j) (I j : Set prime_measure_index))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) :
    witt_lift_matrix_condition W (fun ω j => Z j ω) = prime_power_fiber_scaling_finset_sum Finset.univ fun j => witt_lift_matrix_condition W (Z j) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← foldr_subtype_eq_foldr W h_linIndep_45 hd _ (Finset.nodup_toList _)]
  apply valuation_matrix_eq_of_same_fibers
  · intro ω ω' e
    funext j
    exact congrFun e ⟨j, Finset.mem_toList.2 (Finset.mem_univ j)⟩
  · intro ω ω' e
    funext j
    exact congrFun e j.1

theorem local_of_coordinatewise_local (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

theorem bilinear_form_coordinate_sum (int_109 : joint_observable_condition Z) (hL : ∀ j, Loc (Z j)) {j k : ι} (hjk : j ≠ k) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W (Z j)) (witt_lift_matrix_condition W (Z k)) = 0 := by
  obtain ⟨g, I, hd, h_linIndep_45⟩ := int_109.exists_reindex_disjoint_dependencies
  rw [← bilinear_form_smul_invariant_1 g, smul_local_observable g (hL j), smul_local_observable g (hL k)]
  exact (independent_sum_and_orthogonality (indep_of_disjoint_supports (h_linIndep_45 j) (h_linIndep_45 k) (hd hjk))).2

private theorem map_finset_sum_2 (c : Core W) {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) :
    c.exi_102 (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => c.exi_102 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    exact c.relation_at_zero
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, c.map_pair_add, ih]

theorem core_approximation_eq (c : Core W) (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : c.exi_102 (exists_iterate_close_to_constant c.W' Z t) = exists_iterate_close_to_constant W Z t := by
  unfold exists_iterate_close_to_constant
  rw [map_finset_sum_2]
  congr 1
  funext j
  rw [c.map_nnreal_smul, c.map_valuation_matrix_of_loc (hL j)]

theorem exists_additive_pairing_cone_1 (c : Core W) (int_109 : joint_observable_condition Z) (hL : ∀ j, Loc (Z j)) :
    ∃ 𝒦 : Set c.W'.M.F, AdditivePairingCone 𝒦 ∧ ∀ j, witt_lift_matrix_condition c.W' (Z j) ∈ 𝒦 := by
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := c.W') int_109 (x := fun j => witt_lift_matrix_condition c.W' (Z j))
    fun j => ⟨mem_polar_cone_of_local (hL j), bounded_parameter_set_of_loc (hL j)⟩
  exact ⟨𝒦, h_loc_5357, hmem⟩

theorem bilinear_form_weighted_sum {𝒦 : Set W.M.F} (h_loc_5357 : AdditivePairingCone 𝒦) (hmem : ∀ j, witt_lift_matrix_condition W (Z j) ∈ 𝒦) {z : W.M.F} (hz : z ∈ 𝒦)
    (s : ι → ℝ≥0) : matrix_family_bilinear_form z (exists_iterate_close_to_constant W Z s) = ∑ j, (s j : ℝ) * matrix_family_bilinear_form z (witt_lift_matrix_condition W (Z j)) := by
  unfold exists_iterate_close_to_constant
  rw [polar_family_comparison_1 h_loc_5357 hz _ fun i => h_loc_5357.smul _ _ (hmem i)]
  simp only [MetricCone.matrix_family_bilinear_form_smul_right]

theorem close_to_constant_smul (c : ℝ≥0) (t : ι → ℝ≥0) : exists_iterate_close_to_constant W Z (c • t) = c • exists_iterate_close_to_constant W Z t := by
  simp only [exists_iterate_close_to_constant, smul_finset_sum_character, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem iterate_single [DecidableEq ι] (j : ι) (c : ℝ≥0) : exists_iterate_close_to_constant W Z (Pi.single j c) = c • witt_lift_matrix_condition W (Z j) := by
  unfold exists_iterate_close_to_constant
  rw [finset_sum_character_eq_single _ _ (Finset.mem_univ j) fun i _ hij => by simp [Pi.single_apply, hij]]
  simp

theorem iterate_add_3 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (int_109 : joint_observable_condition Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    exists_iterate_close_to_constant W Z (t + t') = exists_iterate_close_to_constant W Z t ⊞₂ exists_iterate_close_to_constant W Z t' := by
  obtain ⟨c⟩ := degree_bound_of_fiberwise_lifting hK W
  obtain ⟨𝒦, h_loc_5357, hmem⟩ := exists_additive_pairing_cone_1 W c int_109 hL
  rw [← core_approximation_eq W c hL, ← core_approximation_eq W c hL, ← core_approximation_eq W c hL, ← c.map_pair_add]
  congr 1
  unfold exists_iterate_close_to_constant
  rw [sum_character_add_reindex h_loc_5357 _ (fun i => h_loc_5357.smul _ _ (hmem i)) fun i => h_loc_5357.smul _ _ (hmem i)]
  congr 1
  funext j
  rw [Pi.add_apply, MetricCone.smul_add_smul_same]

theorem bilinear_form_convex_lifts (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (int_109 : joint_observable_condition Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    matrix_family_bilinear_form (exists_iterate_close_to_constant W Z t) (exists_iterate_close_to_constant W Z t') = ∑ j, (t j : ℝ) * t' j * H (Z j) := by
  obtain ⟨c⟩ := degree_bound_of_fiberwise_lifting hK W
  obtain ⟨𝒦, h_loc_5357, hmem⟩ := exists_additive_pairing_cone_1 W c int_109 hL
  rw [← core_approximation_eq W c hL, ← core_approximation_eq W c hL, (c.preserves_pairing_and_invariant _ _).1]
  have hm : exists_iterate_close_to_constant c.W' Z t ∈ 𝒦 := finset_sum_mem_cone h_loc_5357 _ fun i => h_loc_5357.smul _ _ (hmem i)
  rw [bilinear_form_weighted_sum c.W' h_loc_5357 hmem hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MetricCone.matrix_family_pairing_comm, bilinear_form_weighted_sum c.W' h_loc_5357 hmem (hmem k), Finset.sum_eq_single k]
  · rw [MetricCone.pairing_self_eq_norm_sq, local_value_sq_eq (hL k)]
    ring
  · intro j _ hjk
    rw [bilinear_form_coordinate_sum c.W' int_109 hL (Ne.symm hjk), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem first_iterate_eq_joint_value (int_109 : joint_observable_condition Z) (hL : ∀ j, Loc (Z j)) : exists_iterate_close_to_constant W Z 1 = witt_lift_matrix_condition W (fun ω j => Z j ω) := by
  obtain ⟨g, I, hd, h_linIndep_45⟩ := int_109.exists_reindex_disjoint_dependencies
  apply MulAction.injective g
  simp only [exists_iterate_close_to_constant, smul_finset_sum_character_1, Pi.one_apply, one_smul]
  rw [smul_local_observable g (local_of_coordinatewise_local hL)]
  have h1 : (fun j => g • witt_lift_matrix_condition W (Z j)) = fun j => witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j)) := funext fun j => smul_local_observable g (hL j)
  rw [h1]
  exact (tuple_valuation_eq_sum W (Z := fun j => prime_power_lift_condition_reindex g (Z j)) h_linIndep_45 hd).symm

end com_125
