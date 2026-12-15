module

public import P.ExistsResidueSpecialization_M80458

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.frame_relation_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {σ X : Type} [DecidableEq σ] [MetricSpace X] [MetricCone X] [Had_100 X]

def weighted_sum_on_count_fibre (s : Finset σ) (u : σ → X) (A : Finset σ) : X :=
  prime_power_fiber_scaling_finset_sum s fun j => if j ∈ A then u j else 0

theorem fold_box_add_zero_right (l : List σ) (v : σ → X) (z : X) (wed_100 : ∀ j ∈ l, v j = 0) :
    (l.map v).foldr (· ⊞₂ ·) z = z := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [wed_100 a List.mem_cons_self, ih fun j hj => wed_100 j (List.mem_cons_of_mem a hj), zero_box_add_1]

theorem fibre_sum_drop_eq_fold (s : Finset σ) (u : σ → X) (n : ℕ) :
    weighted_sum_on_count_fibre s u (s.toList.drop n).toFinset = ((s.toList.drop n).map u).foldr (· ⊞₂ ·) 0 := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : List.Disjoint (s.toList.take n) (s.toList.drop n) := List.disjoint_take_drop hnd le_rfl
  unfold weighted_sum_on_count_fibre prime_power_fiber_scaling_finset_sum
  conv_lhs => rw [← List.take_append_drop n s.toList]
  rw [List.map_append, List.foldr_append, fold_box_add_zero_right]
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    simp [List.mem_toFinset.2 hj]
  · intro j hj
    have : j ∉ s.toList.drop n := fun h => hdis hj h
    simp [List.mem_toFinset, this]

theorem weighted_fibre_sum_insert (s : Finset σ) (Q : Finset σ → Prop) (h0 : Q ∅)
    (exists_square_parameter_configuration : ∀ (A : Finset σ) (k : σ), A ⊆ s → k ∈ s → k ∉ A →
      (∀ (Y : Type) [MetricSpace Y] [MetricCone Y] [Had_100 Y] (u : σ → Y),
        weighted_sum_on_count_fibre s u (insert k A) = u k ⊞₂ weighted_sum_on_count_fibre s u A) →
      Q A → Q (insert k A)) : Q s := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have key : ∀ m n : ℕ, n + m = s.toList.length → Q (s.toList.drop n).toFinset := by
    intro m
    induction m with
    | zero =>
      intro n hn
      rw [Nat.add_zero] at hn
      subst hn
      rw [List.drop_length, List.toFinset_nil]
      exact h0
    | succ m ih =>
      intro n hn
      have hlt : n < s.toList.length := by omega
      have hd : s.toList.drop n = s.toList[n] :: s.toList.drop (n + 1) := List.drop_eq_getElem_cons hlt
      have h_loc_135 : (s.toList.drop n).Nodup := hnd.sublist (List.drop_sublist _ _)
      rw [hd] at h_loc_135
      have hk : s.toList[n] ∉ (s.toList.drop (n + 1)).toFinset := by
        rw [List.mem_toFinset]; exact (List.nodup_cons.1 h_loc_135).1
      have hsub : (s.toList.drop (n + 1)).toFinset ⊆ s := by
        intro j hj
        rw [List.mem_toFinset] at hj
        exact Finset.mem_toList.1 (List.mem_of_mem_drop hj)
      have galois_compatibility_of_surjective_hom : s.toList[n] ∈ s := Finset.mem_toList.1 (List.getElem_mem hlt)
      have h_mem_1598 : (s.toList.drop n).toFinset = insert s.toList[n] (s.toList.drop (n + 1)).toFinset := by
        rw [hd, List.toFinset_cons]
      rw [h_mem_1598]
      refine exists_square_parameter_configuration _ _ hsub galois_compatibility_of_surjective_hom hk (fun Y _ _ _ u => ?_) (ih (n + 1) (by omega))
      rw [← h_mem_1598, fibre_sum_drop_eq_fold, fibre_sum_drop_eq_fold, hd, List.map_cons, List.foldr_cons]
  have := key s.toList.length 0 (by omega)
  simpa using this

theorem count_fibre_empty (s : Finset σ) (u : σ → X) : weighted_sum_on_count_fibre s u ∅ = 0 := by
  unfold weighted_sum_on_count_fibre prime_power_fiber_scaling_finset_sum
  exact fold_box_add_zero_right _ _ _ fun j _ => by simp

theorem weighted_sum_on_self (s : Finset σ) (u : σ → X) : weighted_sum_on_count_fibre s u s = prime_power_fiber_scaling_finset_sum s u := by
  unfold weighted_sum_on_count_fibre
  exact finset_sum_character_congr_1 fun i hi => by simp [hi]

theorem sum_le_bilinear_form_finset_sum (s : Finset σ) (u : σ → X) (z : X) : ∑ j ∈ s, matrix_family_bilinear_form z (u j) ≤ matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum s u) := by
  rw [← weighted_sum_on_self s u]
  refine weighted_fibre_sum_insert s (fun A => ∑ j ∈ A, matrix_family_bilinear_form z (u j) ≤ matrix_family_bilinear_form z (weighted_sum_on_count_fibre s u A)) ?_ ?_
  · simp [count_fibre_empty]
  · intro A k _ _ h_loc_24641 local_valuation_transfer_of_variable_family hQ
    show ∑ j ∈ insert k A, matrix_family_bilinear_form z (u j) ≤ matrix_family_bilinear_form z (weighted_sum_on_count_fibre s u (insert k A))
    rw [Finset.sum_insert h_loc_24641, local_valuation_transfer_of_variable_family X u]
    linarith [pairing_box_add_of_opposite z (u k) (weighted_sum_on_count_fibre s u A)]

theorem dist_sum_le_sum_dist_1 (s : Finset σ) (u v : σ → X) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ j ∈ s, dist (u j) (v j) := by
  rw [← weighted_sum_on_self s u, ← weighted_sum_on_self s v]
  refine weighted_fibre_sum_insert s (fun A => dist (weighted_sum_on_count_fibre s u A) (weighted_sum_on_count_fibre s v A) ≤ ∑ j ∈ A, dist (u j) (v j)) ?_ ?_
  · simp [count_fibre_empty]
  · intro A k _ _ h_loc_24641 local_valuation_transfer_of_variable_family hQ
    show dist (weighted_sum_on_count_fibre s u (insert k A)) (weighted_sum_on_count_fibre s v (insert k A)) ≤ ∑ j ∈ insert k A, dist (u j) (v j)
    rw [Finset.sum_insert h_loc_24641, local_valuation_transfer_of_variable_family X u, local_valuation_transfer_of_variable_family X v]
    linarith [dist_translate_scaled_sum (u k) (weighted_sum_on_count_fibre s u A) (v k) (weighted_sum_on_count_fibre s v A)]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.frame_relation_condition

end
