import P.SkolemPositivityCriterion_M16422

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

open scoped Classical in
def homogeneous_coordinate_coeff {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : ℂ) : ℂ[X] :=
  ∑ i, if β i = b then Q i else 0

theorem homogeneous_coordinate_coeff_apply_of_injective {s : ℕ} {β : Fin s → ℂ} (Q : Fin s → ℂ[X]) (hβ : Function.Injective β)
    (j : Fin s) : homogeneous_coordinate_coeff β Q (β j) = Q j := by
  unfold homogeneous_coordinate_coeff
  rw [Finset.sum_eq_single j (fun i _ hij => ite_eq_right fun h => hij (hβ h))
    (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]

theorem homogeneous_coeff_eq_zero_of_not_mem {s : ℕ} {β : Fin s → ℂ} (Q : Fin s → ℂ[X]) {b : ℂ}
    (hb : ¬ ∃ i, β i = b) : homogeneous_coordinate_coeff β Q b = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hb ⟨i, h⟩

theorem sum_grouped_exp_poly {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (S : Finset ℂ)
    (hS : ∀ i, β i ∈ S) (m : ℕ) :
    ∑ b ∈ S, (homogeneous_coordinate_coeff β Q b).eval (m : ℂ) * b ^ m = expPolySum_1 β Q m := by
  classical
  unfold homogeneous_coordinate_coeff expPolySum_1
  simp_rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [apply_ite (Polynomial.eval (m : ℂ)), Polynomial.eval_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (hS i)]

theorem integral_relation_of_relatively_closed (h_loc_10636 : skolem_positivity_property) (S : Finset ℂ) (hS : (0 : ℂ) ∉ S)
    (R : ℂ → ℂ[X]) (h : ∀ m : ℕ, ∑ b ∈ S, (R b).eval (m : ℂ) * b ^ m = 0) :
    ∀ b ∈ S, R b = 0 := by
  intro b hb
  let e : S ≃ Fin S.card := S.equivFin
  have key := h_loc_10636 S.card (fun i => (e.symm i : ℂ)) (fun i => R (e.symm i))
    (Subtype.val_injective.comp e.symm.injective)
    (fun i hi => hS (by rw [← hi]; exact (e.symm i).2))
    (fun m => by
      show ∑ i, (R (e.symm i : ℂ)).eval (m : ℂ) * ((e.symm i : ℂ)) ^ m = 0
      rw [Equiv.sum_comp e.symm (fun x : S => (R x).eval (m : ℂ) * (x : ℂ) ^ m),
        Finset.sum_coe_sort S (fun b => (R b).eval (m : ℂ) * b ^ m)]
      exact h m)
  simpa using key (e ⟨b, hb⟩)

theorem class_form_terms_unique (h_loc_10636 : skolem_positivity_property) {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : IsClassForm_1 u L r β Q) (h' : IsClassForm_1 u L r β' Q') (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have h_loc_11548 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, h'.2.1⟩
  have hz := integral_relation_of_relatively_closed h_loc_10636 S h0 (fun b => homogeneous_coordinate_coeff β Q b - homogeneous_coordinate_coeff β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, sum_grouped_exp_poly β Q S hmem,
        sum_grouped_exp_poly β' Q' S h_loc_11548, ← h.2.2.2 m, ← h'.2.2.2 m, sub_self])
    (β i) (hmem i)
  have heq : homogeneous_coordinate_coeff β' Q' (β i) = Q i := by
    rw [← homogeneous_coordinate_coeff_apply_of_injective Q h.1 i]
    exact (sub_eq_zero.mp hz).symm
  by_cases hb : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hb
    exact ⟨j, hj, by rw [← homogeneous_coordinate_coeff_apply_of_injective Q' h'.1 j, hj, heq]⟩
  · exact absurd (heq.symm.trans (homogeneous_coeff_eq_zero_of_not_mem Q' hb)) (h.2.2.1 i)

theorem skolem_positivity_condition_holds : skolem_positivity_condition_6 := by
  intro h_loc_10636 h_le_2249 k H a u hu r hr s β Q complex_function_pairing
  obtain ⟨s', β', Q', h_loc_6303, exists_weighted_homogeneous_monic_relation, scaled_root_bound, hconj⟩ := h_le_2249 k H a u hu r hr
  have back : ∀ j, ∃ i, β i = β' j ∧ Q i = Q' j := class_form_terms_unique h_loc_10636 h_loc_6303 complex_function_pairing
  choose f hf1 hf2 using class_form_terms_unique h_loc_10636 complex_function_pairing h_loc_6303
  have finj : Function.Injective f := fun i i' hii => complex_function_pairing.1 (by rw [← hf1 i, ← hf1 i', hii])
  refine ⟨?_, ⟨complex_function_pairing.2.1, fun i j hij m hm => ?_⟩, fun i => ?_⟩
  · calc ∑ i, ((Q i).natDegree + 1)
          = ∑ j ∈ Finset.univ.image f, ((Q' j).natDegree + 1) := by
            rw [Finset.sum_image fun x _ y _ hxy => finj hxy]
            simp_rw [hf2]
      _ ≤ ∑ j, ((Q' j).natDegree + 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ k := exists_weighted_homogeneous_monic_relation
  · rw [← hf1 i, ← hf1 j]
    exact scaled_root_bound.2 (f i) (f j) (fun h => hij (finj h)) m hm
  · obtain ⟨j', h_arg_1256, h_arg_11297⟩ := hconj (f i)
    obtain ⟨j, hj1, hj2⟩ := back j'
    exact ⟨j, by rw [hj1, h_arg_1256, hf1], by rw [hj2, h_arg_11297, hf2]⟩

end w_arith.Roth_1.Positivity_1
