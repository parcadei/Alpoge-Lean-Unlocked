module
public import P.FinsetSumMemCone_M52545

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable {K : Type} [Field K] (W : NormalizedMeasureAction K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, characteristic_locus → Γ j}

theorem fold_add_of_support_pair {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} [DecidableEq σ]
    (u : σ → X) {i j : σ} (hij : i ≠ j) (hu : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    ∀ l : List σ, l.Nodup →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if i ∈ l then u i else 0) ⊞₂ (if j ∈ l then u j else 0)
  | [], _ => by simp
  | a :: t, hl => by
    have ha : a ∉ t := (List.nodup_cons.1 hl).1
    have ih := fold_add_of_support_pair u hij hu t (List.nodup_cons.1 hl).2
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih]
    by_cases hai : a = i
    · subst hai
      have h_ne_28 : j ≠ a := Ne.symm hij
      simp [ha, h_ne_28]
    · by_cases haj : a = j
      · subst haj
        have hia : i ≠ a := Ne.symm hai
        simp only [ha, hia, false_or, if_false, true_or, if_true, box_zero_eq_top]
        exact binary_sum_comm _ _
      · have hia : i ≠ a := Ne.symm hai
        have h_ne_28 : j ≠ a := Ne.symm haj
        simp [hu a hai haj, hia, h_ne_28]

theorem sum_iterates_eq_iterate_sum (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (int_109 : joint_observable_condition Z) (hL : ∀ j, Loc (Z j)) {κ : Type} (s : Finset κ) (τ : κ → ι → ℝ≥0) :
    prime_power_fiber_scaling_finset_sum s (fun i => exists_iterate_close_to_constant W Z (τ i)) = exists_iterate_close_to_constant W Z (∑ i ∈ s, τ i) := by
  have h0 : exists_iterate_close_to_constant W Z 0 = 0 := by simpa using close_to_constant_smul W (Z := Z) (0 : ℝ≥0) (0 : ι → ℝ≥0)
  have key : ∀ l : List κ, (l.map fun i => exists_iterate_close_to_constant W Z (τ i)).foldr (· ⊞₂ ·) 0 = exists_iterate_close_to_constant W Z (l.map τ).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a t ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih, iterate_add_3 W hK int_109 hL]
  unfold prime_power_fiber_scaling_finset_sum
  rw [key]
  congr 1
  exact Finset.sum_map_toList s τ

theorem pair_sum_eq_two_singletons [DecidableEq ι] (int_109 : joint_observable_condition Z) (hL : ∀ j, Loc (Z j)) {i j : ι} (hij : i ≠ j) :
    witt_lift_matrix_condition W (exi_114 (Z i) (Z j)) = exists_iterate_close_to_constant W Z (Pi.single i 1 + Pi.single j 1) := by
  have hR : exists_iterate_close_to_constant W Z (Pi.single i 1 + Pi.single j 1) = witt_lift_matrix_condition W (Z i) ⊞₂ witt_lift_matrix_condition W (Z j) := by
    unfold exists_iterate_close_to_constant prime_power_fiber_scaling_finset_sum
    rw [fold_add_of_support_pair _ hij ?_ _ (Finset.nodup_toList _)]
    · simp [Pi.single_apply, hij, Ne.symm hij]
    · intro k hki hkj
      simp [Pi.single_apply, hki, hkj]
  rw [hR]
  obtain ⟨g, I, hd, h_linIndep_45⟩ := int_109.exists_reindex_disjoint_dependencies
  have key := (independent_sum_and_orthogonality (W := W) (indep_of_disjoint_supports (h_linIndep_45 i) (h_linIndep_45 j) (hd hij))).1
  have wed_100 : prime_power_lift_condition_reindex g (exi_114 (Z i) (Z j)) = exi_114 (prime_power_lift_condition_reindex g (Z i)) (prime_power_lift_condition_reindex g (Z j)) := rfl
  rw [← wed_100, ← smul_local_observable g ((hL i).exi_114 (hL j)), ← smul_local_observable g (hL i), ← smul_local_observable g (hL j), ← smul_box_add] at key
  exact MulAction.injective g key

theorem iterate_reindex [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (int_109 : joint_observable_condition Z) (hL : ∀ j, Loc (Z j)) {κ : Type} [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) :
    witt_lift_matrix_condition W (fun ω k => Z (e k) ω) = exists_iterate_close_to_constant W Z (∑ k, Pi.single (e k) 1) := by
  obtain ⟨g, I, hd, h_linIndep_45⟩ := int_109.exists_reindex_disjoint_dependencies
  have h_loc_10063 : ∀ j, Loc (prime_power_lift_condition_reindex g (Z j)) := fun j => (hL j).prime_power_lift_condition_reindex g
  have hY : joint_observable_condition fun j => prime_power_lift_condition_reindex g (Z j) := FiniteMeasureModels.independent_of_disjoint_dependencies h_linIndep_45 hd
  have h_mem_1290 : joint_observable_condition fun k => prime_power_lift_condition_reindex g (Z (e k)) :=
    FiniteMeasureModels.independent_of_disjoint_dependencies (fun k => h_linIndep_45 (e k)) fun a b hab => hd (he.ne hab)
  have exists_residue_derivation_bounds : witt_lift_matrix_condition W (fun ω k => prime_power_lift_condition_reindex g (Z (e k)) ω) =
      exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z j)) (∑ k, Pi.single (e k) 1) := by
    rw [← sum_iterates_eq_iterate_sum W hK hY h_loc_10063 Finset.univ,
      show witt_lift_matrix_condition W (fun ω k => prime_power_lift_condition_reindex g (Z (e k)) ω) = exists_iterate_close_to_constant W (fun k => prime_power_lift_condition_reindex g (Z (e k))) 1 from
        (first_iterate_eq_joint_value W h_mem_1290 fun k => h_loc_10063 (e k)).symm]
    simp only [iterate_single]
    unfold exists_iterate_close_to_constant
    simp
  have h_loc_17884 : witt_lift_matrix_condition W (fun ω k => prime_power_lift_condition_reindex g (Z (e k)) ω) = g • witt_lift_matrix_condition W (fun ω k => Z (e k) ω) :=
    (smul_local_observable g (Loc.wei_100 fun k => hL (e k))).symm
  have h_loc_6512 : ∀ t : ι → ℝ≥0, exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z j)) t = g • exists_iterate_close_to_constant W Z t := by
    intro t
    unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character_1]
    congr 1
    funext j
    rw [smul_comm, smul_local_observable g (hL j)]
  refine MulAction.injective g ?_
  show g • _ = g • _
  rw [← h_loc_17884, ← h_loc_6512]
  exact exists_residue_derivation_bounds

theorem iterate_dist_sq_le_sum (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) {Z' : ∀ j, characteristic_locus → Γ j} (h_loc_13196 : joint_observable_condition fun j => exi_114 (Z j) (Z' j)) (hL : ∀ j, Loc (Z j))
    (hL' : ∀ j, Loc (Z' j)) (t : ι → ℝ≥0) :
    dist (exists_iterate_close_to_constant W Z t) (exists_iterate_close_to_constant W Z' t) ^ 2 ≤ ∑ j, (t j : ℝ) ^ 2 * dist (witt_lift_matrix_condition W (Z j)) (witt_lift_matrix_condition W (Z' j)) ^ 2 := by
  obtain ⟨g, I, hd, h_linIndep_45⟩ := h_loc_13196.exists_reindex_disjoint_dependencies
  have h1 : ∀ j, DependsOn (prime_power_lift_condition_reindex g (Z j)) (I j : Set prime_measure_index) := fun j _ _ h => congrArg Prod.fst (h_linIndep_45 j h)
  have h2 : ∀ j, DependsOn (prime_power_lift_condition_reindex g (Z' j)) (I j : Set prime_measure_index) := fun j _ _ h => congrArg Prod.snd (h_linIndep_45 j h)
  have h_loc_10063 : ∀ j, Loc (prime_power_lift_condition_reindex g (Z j)) := fun j => (hL j).prime_power_lift_condition_reindex g
  have h_loc_2705 : ∀ j, Loc (prime_power_lift_condition_reindex g (Z' j)) := fun j => (hL' j).prime_power_lift_condition_reindex g
  have h_le_3682 : joint_observable_condition fun j => prime_power_lift_condition_reindex g (Z j) := FiniteMeasureModels.independent_of_disjoint_dependencies h1 hd
  have h_loc_6919 : joint_observable_condition fun j => prime_power_lift_condition_reindex g (Z' j) := FiniteMeasureModels.independent_of_disjoint_dependencies h2 hd
  have h_loc_6512 : ∀ V : ∀ j, characteristic_locus → Γ j, (∀ j, Loc (V j)) → exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (V j)) t = g • exists_iterate_close_to_constant W V t := by
    intro V hV
    unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character_1]
    congr 1
    funext j
    rw [smul_comm, smul_local_observable g (hV j)]
  have hF : ∀ j, dist (witt_lift_matrix_condition W (Z j)) (witt_lift_matrix_condition W (Z' j)) = dist (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z' j))) := by
    intro j
    rw [← smul_local_observable g (hL j), ← smul_local_observable g (hL' j), _root_.dist_smul]
  rw [← _root_.dist_smul g (exists_iterate_close_to_constant W Z t) (exists_iterate_close_to_constant W Z' t), ← h_loc_6512 Z hL, ← h_loc_6512 Z' hL']
  simp only [hF]
  have h_loc_4251 : ∀ j, (t j : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z' j))) ≤
      matrix_family_bilinear_form (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) (exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z' j)) t) := by
    intro j
    have hsum : ∑ k, matrix_family_bilinear_form (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) (t k • witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z' k))) =
        (t j : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z' j))) := by
      rw [Finset.sum_eq_single j]
      · rw [matrix_family_bilinear_form_smul_right]
      · intro k _ hkj
        rw [matrix_family_bilinear_form_smul_right, (independent_sum_and_orthogonality (W := W) (indep_of_disjoint_supports (h1 j) (h2 k) (hd (Ne.symm hkj)))).2, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [← hsum]
    unfold exists_iterate_close_to_constant
    exact sum_bilinear_form_le _ _ _
  have hab : ∑ j, (t j : ℝ) ^ 2 * matrix_family_bilinear_form (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z' j))) ≤
      matrix_family_bilinear_form (exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z j)) t) (exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z' j)) t) := by
    have hb : ∑ j, matrix_family_bilinear_form (exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z' j)) t) (t j • witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) ≤
        matrix_family_bilinear_form (exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z' j)) t) (exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z j)) t) := by
      conv_rhs => rw [show exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z j)) t =
        prime_power_fiber_scaling_finset_sum Finset.univ (fun j => t j • witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) from rfl]
      exact sum_bilinear_form_le _ _ _
    calc ∑ j, (t j : ℝ) ^ 2 * matrix_family_bilinear_form (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z' j)))
        = ∑ j, (t j : ℝ) * ((t j : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z' j)))) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, (t j : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) (exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z' j)) t) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h_loc_4251 j) (t j).2
      _ = ∑ j, matrix_family_bilinear_form (exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z' j)) t) (t j • witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) :=
          Finset.sum_congr rfl fun j _ => by rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm]
      _ ≤ _ := hb
      _ = _ := matrix_family_pairing_comm _ _
  have hna : isi_100 (exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (prime_power_lift_condition_reindex g (Z j)) := by
    rw [← pairing_self_eq_norm_sq, bilinear_form_convex_lifts W hK h_le_3682 h_loc_10063]
  have hnb : isi_100 (exists_iterate_close_to_constant W (fun j => prime_power_lift_condition_reindex g (Z' j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (prime_power_lift_condition_reindex g (Z' j)) := by
    rw [← pairing_self_eq_norm_sq, bilinear_form_convex_lifts W hK h_loc_6919 h_loc_2705]
  have hr : ∀ j, (t j : ℝ) ^ 2 * dist (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z' j))) ^ 2 =
      (t j : ℝ) * t j * H (prime_power_lift_condition_reindex g (Z j)) + (t j : ℝ) * t j * H (prime_power_lift_condition_reindex g (Z' j)) -
        2 * ((t j : ℝ) ^ 2 * matrix_family_bilinear_form (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z j))) (witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (Z' j)))) := by
    intro j
    rw [dist_sq_eq_symm_integral, local_value_sq_eq (h_loc_10063 j), local_value_sq_eq (h_loc_2705 j)]
    ring
  rw [dist_sq_eq_symm_integral, hna, hnb, Finset.sum_congr rfl fun j _ => hr j, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hab]

end com_125
