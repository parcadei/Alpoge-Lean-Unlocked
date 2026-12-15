module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

private theorem exists_minimal_zero_sum {R ι : Type} [AddCommGroup R] [Fintype ι]
    [DecidableEq ι] (y : ι → R) (hsum : ∑ i, y i = 0) (eva_108 : ∃ i, y i ≠ 0) :
    ∃ I : Finset ι, finite_family_additive_condition y I := by
  classical
  set S : Finset ι := Finset.univ.filter (fun i => y i ≠ 0) with hS
  have h_mem_2436 : ∑ i ∈ S, y i = 0 := by
    rw [hS, Finset.sum_filter_ne_zero]
    exact hsum
  have h_loc_22759 : S.Nonempty := by
    obtain ⟨i, hi⟩ := eva_108
    exact ⟨i, by simp [hS, hi]⟩
  set C : Finset (Finset ι) :=
    S.powerset.filter (fun J => J.Nonempty ∧ ∑ i ∈ J, y i = 0) with hC
  have h_ne_38 : C.Nonempty := ⟨S, by simp [hC, h_loc_22759, h_mem_2436]⟩
  obtain ⟨I, h_le_1228, h_arg_5144⟩ := C.exists_min_image Finset.card h_ne_38
  simp only [hC, Finset.mem_filter, Finset.mem_powerset] at h_le_1228
  obtain ⟨hIS, h_loc_5459, h_loc_22080⟩ := h_le_1228
  have hnz : ∀ i ∈ I, y i ≠ 0 := fun i hi => by
    have := hIS hi
    simpa [hS] using this
  refine ⟨I, ?_, hnz, h_loc_22080, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by
      have := h_loc_5459.card_pos
      omega)
    exact hnz i (Finset.mem_singleton_self i) (by simpa using h_loc_22080)
  · intro J hJI h_loc_4412 h_mem_2535
    have hJC : J ∈ C := by
      simp only [hC, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hJI.subset.trans hIS, h_loc_4412, h_mem_2535⟩
    have h1 := h_arg_5144 J hJC
    have h2 := Finset.card_lt_card hJI
    omega

private theorem minimal_zero_sum_congr {R ι : Type} [AddCommGroup R] {y z : ι → R}
    {I : Finset ι} (h : ∀ i ∈ I, y i = z i) (hy : finite_family_additive_condition y I) :
    finite_family_additive_condition z I := by
  obtain ⟨hcard, hnz, hsum, stable_subspace_of_commuting_span⟩ := hy
  refine ⟨hcard, fun i hi => ?_, ?_, fun J blo_104 h_loc_4412 => ?_⟩
  · rw [← h i hi]
    exact hnz i hi
  · rw [← Finset.sum_congr rfl h]
    exact hsum
  · rw [← Finset.sum_congr rfl fun i hi => h i (blo_104.subset hi)]
    exact stable_subspace_of_commuting_span J blo_104 h_loc_4412

private theorem exists_zero_sum_partition {R ι : Type} [AddCommGroup R] [DecidableEq R] [Fintype ι]
    [DecidableEq ι] (n : ℕ) :
    ∀ y : ι → R, (Finset.univ.filter (fun i => y i ≠ 0)).card = n → ∑ i, y i = 0 →
      ∃ P : Finset (Finset ι), (∀ I ∈ P, finite_family_additive_condition y I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hcard hsum
  by_cases eva_108 : ∃ i, y i ≠ 0
  swap
  · push Not at eva_108
    exact ⟨∅, by simp, by simp, fun i hi => absurd (eva_108 i) hi⟩
  obtain ⟨I, hI⟩ := exists_minimal_zero_sum y hsum eva_108
  have h_loc_8007 := hI.1
  have h_loc_17582 := hI.2.1
  have h_loc_22080 := hI.2.2.1
  set y' : ι → R := fun i => if i ∈ I then 0 else y i with hy'
  have hsplit : ∀ i, y i = y' i + if i ∈ I then y i else 0 := by
    intro i
    by_cases hi : i ∈ I <;> simp [hy', hi]
  have hsum' : ∑ i, y' i = 0 := by
    have h1 : ∑ i, y i = ∑ i, y' i + ∑ i ∈ I, y i := by
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter]
    rw [h1, h_loc_22080, add_zero] at hsum
    exact hsum
  have hlt : (Finset.univ.filter (fun i => y' i ≠ 0)).card < n := by
    rw [← hcard]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨j, hj⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨j, by simp [h_loc_17582 j hj], by simp [hy', hj]⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases h : i ∈ I
      · simp [hy', h] at hi
      · simpa [hy', h] using hi
  obtain ⟨P', h_arg_6350, h_arg_4364, h_arg_7463⟩ := ih _ hlt y' rfl hsum'
  have hout : ∀ J ∈ P', ∀ j ∈ J, j ∉ I := by
    intro J blo_104 j hj h_le_1637
    exact (h_arg_6350 J blo_104).2.1 j hj (by simp [hy', h_le_1637])
  have h_loc_19329 : ∀ J ∈ P', ∀ j ∈ J, y' j = y j := by
    intro J blo_104 j hj
    simp [hy', hout J blo_104 j hj]
  refine ⟨insert I P', ?_, ?_, ?_⟩
  · intro J blo_104
    rcases Finset.mem_insert.mp blo_104 with blo_104 | blo_104
    · rw [blo_104]
      exact hI
    · exact minimal_zero_sum_congr (h_loc_19329 J blo_104) (h_arg_6350 J blo_104)
  · intro A hA B hB hAB
    rcases Finset.mem_insert.mp hA with hA | hA <;> rcases Finset.mem_insert.mp hB with hB | hB
    · exact absurd (hA.trans hB.symm) hAB
    · rw [hA]
      exact Finset.disjoint_left.mpr fun j h_le_1637 h_le_4432 => hout B hB j h_le_4432 h_le_1637
    · rw [hB]
      exact Finset.disjoint_left.mpr fun j h_inj_43 h_le_1637 => hout A hA j h_inj_43 h_le_1637
    · exact h_arg_4364 A hA B hB hAB
  · intro i hi
    by_cases h_loc_22587 : i ∈ I
    · exact ⟨I, Finset.mem_insert_self I P', h_loc_22587⟩
    · obtain ⟨J, blo_104, h_loc_702⟩ := h_arg_7463 i (by simp [hy', h_loc_22587, hi])
      exact ⟨J, Finset.mem_insert_of_mem blo_104, h_loc_702⟩

theorem finite_index_principle : number_field_coordinate_condition := by
  unfold number_field_coordinate_condition
  intro R _ ι _ _ y hsum
  classical
  exact exists_zero_sum_partition _ y rfl hsum

end w_arith.Roth_1.Subspace_1
