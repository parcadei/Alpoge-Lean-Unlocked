import P.GradedOperatorExpansion_M36065
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open scoped Classical

namespace FiniteFieldSet

variable {L : Type} [Field L] (S : FiniteFieldFamily L) (T : Set S.ι)

theorem residue_comparison_fst_eq (β : S.monodromy_comparison_condition) : (S.adj_100 (S.nonproportional_of_distinct_unit_residues β)).1 = (S.adj_100 β).1 := by
  unfold FiniteFieldFamily.nonproportional_of_distinct_unit_residues
  split_ifs with h
  · exact h.choose_spec.2.2
  · rfl

theorem residue_partner_eq_or_mem (β : S.monodromy_comparison_condition) : S.nonproportional_of_distinct_unit_residues β = β ∨ S.nonproportional_of_distinct_unit_residues β ∈ S.filtration_data_of_injective_cast := by
  unfold FiniteFieldFamily.nonproportional_of_distinct_unit_residues
  split_ifs with h
  · exact Or.inr h.choose_spec.1
  · exact Or.inl rfl

theorem mem_marked_fiber_of_adjoint_ne {γ : S.monodromy_comparison_condition} (h : (S.adj_100 γ).1 ≠ γ.1) : γ ∈ S.filtration_data_of_injective_cast :=
  S.mem_moved_set_iff_1.mpr fun e => h (by rw [e])

variable {S T}

theorem eq_or_conjugate (hK : directional_valuation_condition_2) (hT : S.LowValenceSubset T) {η γ : S.monodromy_comparison_condition} (hη : η ∈ S.filtration_data_of_injective_cast) (hj : (S.adj_100 η).1 ∈ T)
    (hγ : γ ∈ S.filtration_data_of_injective_cast) (he : (S.adj_100 γ).1 = (S.adj_100 η).1) : γ = η ∨ γ = S.nonproportional_of_distinct_unit_residues η := by
  rcases (hT.small _ hj).2 with h1 | h2
  · left
    have h_loc_21736 : S.val (S.adj_100 η).1 ≤ 1 := by omega
    unfold FiniteFieldFamily.val at h_loc_21736
    exact S.adjoint_relation_injective_1 (Finset.card_le_one.mp h_loc_21736 _ (Finset.mem_filter.mpr ⟨S.adjoint_mem_iff.mpr hγ, he⟩) _
      (Finset.mem_filter.mpr ⟨S.adjoint_mem_iff.mpr hη, rfl⟩))
  · obtain ⟨-, -, -, hiff⟩ := (hK L S).2.2.2.1 η hη h2
    rcases (hiff (S.adj_100 γ) (S.adjoint_mem_iff.mpr hγ)).mp he with h | h
    · exact Or.inl (S.adjoint_relation_injective_1 h)
    · exact Or.inr (S.adjoint_relation_injective_1 h)

theorem exists_projective_rep_and_value (hT : S.LowValenceSubset T) {i : S.ι} (hi : i ∈ T) : ∃ γ ∈ S.filtration_data_of_injective_cast, γ.1 = i := by
  have h : 0 < S.val i := by
    have := (hT.small i hi).2
    omega
  unfold FiniteFieldFamily.val at h
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp h
  exact ⟨γ, (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩

theorem partner_not_mem_of_adjoint_mem (hT : S.LowValenceSubset T) {η : S.monodromy_comparison_condition} (hη : η.1 ∉ T) (hj : (S.adj_100 η).1 ∈ T) :
    (S.nonproportional_of_distinct_unit_residues η).1 ∉ T := by
  rcases residue_partner_eq_or_mem S η with h | h
  · rw [h]; exact hη
  · intro hf
    have := hT.exists_uniform_weight_relation (S.adj_100 (S.nonproportional_of_distinct_unit_residues η)) (S.adjoint_mem_iff.mpr h) (by rw [residue_comparison_fst_eq]; exact hj)
    rw [S.pointwise_refl_eq_1] at this
    exact this hf

theorem next_not_mem (hT : S.LowValenceSubset T) {η : S.monodromy_comparison_condition} (hη : η.1 ∉ T) : (S.next T η).1 ∉ T := by
  unfold FiniteFieldFamily.next
  split_ifs with hj
  · exact partner_not_mem_of_adjoint_mem hT hη hj
  · exact hj

theorem mem_marked_fiber_of_fst_mem {η : S.monodromy_comparison_condition} (hη : η.1 ∉ T) (hj : (S.adj_100 η).1 ∈ T) : η ∈ S.filtration_data_of_injective_cast :=
  mem_marked_fiber_of_adjoint_ne S fun e => hη (by rw [← e]; exact hj)

theorem next_of_adjoint_mem {η : S.monodromy_comparison_condition} (hj : (S.adj_100 η).1 ∈ T) : S.next T η = S.nonproportional_of_distinct_unit_residues η := by
  unfold FiniteFieldFamily.next; rw [if_pos hj]

theorem next_of_not_mem {η : S.monodromy_comparison_condition} (hj : (S.adj_100 η).1 ∉ T) : S.next T η = S.adj_100 η := by
  unfold FiniteFieldFamily.next; rw [if_neg hj]

theorem next_next_eq_self (hK : directional_valuation_condition_2) (hT : S.LowValenceSubset T) {η : S.monodromy_comparison_condition} (hη : η.1 ∉ T) :
    S.next T (S.next T η) = η := by
  by_cases hj : (S.adj_100 η).1 ∈ T
  · have h2 : (S.adj_100 (S.nonproportional_of_distinct_unit_residues η)).1 ∈ T := by rw [residue_comparison_fst_eq]; exact hj
    rw [next_of_adjoint_mem hj, next_of_adjoint_mem h2]
    rcases residue_partner_eq_or_mem S η with h | h
    · rw [h, h]
    · rcases eq_or_conjugate hK hT h h2 (mem_marked_fiber_of_fst_mem             hη hj) (residue_comparison_fst_eq S η).symm with h' | h'
      · rw [← h', ← h']
      · exact h'.symm
  · rw [next_of_not_mem hj, next_of_not_mem (by rw [S.pointwise_refl_eq_1]; exact hη), S.pointwise_refl_eq_1]

def place_outside {γ : S.monodromy_comparison_condition} (h : γ.1 ∉ T) : Σ i : {i // i ∉ T}, Place_1 L (S.K i.1) := ⟨⟨γ.1, h⟩, γ.2⟩

theorem uniform_test_injective : Function.Injective (S.uniform_test_estimate T) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨j, hj⟩, Q⟩ h
  simp only [FiniteFieldFamily.uniform_test_estimate, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

def complement_place_map (hT : S.LowValenceSubset T) (β : Σ i : {i // i ∉ T}, Place_1 L (S.K i.1)) : Σ i : {i // i ∉ T}, Place_1 L (S.K i.1) :=
  place_outside (next_not_mem hT (η := S.uniform_test_estimate T β) β.1.2)

def exists_real_invertible_intertwiner (hK : directional_valuation_condition_2) (hT : S.LowValenceSubset T) : S.FinitePlacePairing T where
  adj_100 := complement_place_map hT
  pos := by
    obtain ⟨i⟩ := S.pos
    by_cases hi : i ∈ T
    · obtain ⟨γ, hγ, rfl⟩ := exists_projective_rep_and_value hT hi
      exact ⟨⟨_, hT.exists_uniform_weight_relation γ hγ hi⟩⟩
    · exact ⟨⟨i, hi⟩⟩
  pointwise_refl_eq_1 β := by
    apply uniform_test_injective
    exact next_next_eq_self hK hT (η := S.uniform_test_estimate T β) β.1.2
  fin := by
    refine (Set.Finite.preimage (f := S.uniform_test_estimate T) (Set.injOn_of_injective uniform_test_injective)
      S.filtration_data_of_injective_cast.finite_toSet).subset fun β hβ => ?_
    by_contra hn
    apply hβ
    have h0 : S.adj_100 (S.uniform_test_estimate T β) = S.uniform_test_estimate T β := S.not_mem_iff_fixed.mp hn
    apply uniform_test_injective
    show S.next T (S.uniform_test_estimate T β) = S.uniform_test_estimate T β
    rw [next_of_not_mem (by rw [h0]; exact β.1.2), h0]
  other β h hc := by
    have wed_100 : (S.next T (S.uniform_test_estimate T β)).1 = (S.uniform_test_estimate T β).1 := congrArg Subtype.val hc
    have eva_108 : S.next T (S.uniform_test_estimate T β) ≠ S.uniform_test_estimate T β := fun e => h (uniform_test_injective e)
    by_cases hj : (S.adj_100 (S.uniform_test_estimate T β)).1 ∈ T
    · rw [next_of_adjoint_mem hj] at wed_100 eva_108
      exact hT.level_seven_fiber_relations _ (mem_marked_fiber_of_fst_mem (η := S.uniform_test_estimate T β) β.1.2 hj) hj eva_108 wed_100
    · rw [next_of_not_mem hj] at wed_100 eva_108
      exact S.other _ eva_108 wed_100
  spec _ := rfl

theorem directional_valuation_iff {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (M : AnalyticLocalSection Ω F S) (i : S.ι) (x : Place_1 Ω F) :
    M.DirectionalValuationData i x ↔ (M.sp x).1 = i ∨ (S.adj_100 (M.sp x)).1 = i := by
  constructor
  · rintro ⟨γ, rfl, h | h⟩
    · exact Or.inl (by rw [h])
    · right; rw [h, S.pointwise_refl_eq_1]
  · rintro (h | h)
    · exact ⟨M.sp x, h, Or.inl rfl⟩
    · exact ⟨S.adj_100 (M.sp x), h, Or.inr (S.pointwise_refl_eq_1 _).symm⟩

theorem addition_formula_derivatives (hK : directional_valuation_condition_2) (hT : S.LowValenceSubset T) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    (M : AnalyticLocalSection Ω F S) (x : Place_1 Ω F) : ∃ s : S.monodromy_comparison_condition, s.1 ∉ T ∧ ∀ η : S.monodromy_comparison_condition, η.1 ∉ T →
      ((s = η ∨ s = S.next T η) ↔ if (S.adj_100 η).1 ∈ T then M.DirectionalValuationData (S.adj_100 η).1 x else M.Over x η) := by
  by_cases h0 : (M.sp x).1 ∈ T
  · obtain ⟨δ, hδ, prime_bound_le⟩ := exists_projective_rep_and_value hT h0
    have h_mem_2306 : δ.1 ∈ T := by rw [prime_bound_le]; exact h0
    refine ⟨S.adj_100 δ, hT.exists_uniform_weight_relation δ hδ h_mem_2306, fun η hη => ?_⟩
    by_cases hj : (S.adj_100 η).1 ∈ T
    · rw [if_pos hj, directional_valuation_iff, next_of_adjoint_mem hj]
      constructor
      · rintro (h | h)
        · left; rw [← prime_bound_le, ← h, S.pointwise_refl_eq_1]
        · left; rw [← prime_bound_le, ← residue_comparison_fst_eq S η, ← h, S.pointwise_refl_eq_1]
      · intro h
        have hd : (S.adj_100 (S.adj_100 δ)).1 = (S.adj_100 η).1 := by
          rw [S.pointwise_refl_eq_1, prime_bound_le]
          rcases h with h | h
          · exact h
          · by_cases hm : M.sp x ∈ S.filtration_data_of_injective_cast
            · have : (S.adj_100 (M.sp x)).1 ∈ T := by rw [h]; exact hj
              exact absurd this (hT.exists_uniform_weight_relation _ hm h0)
            · rw [S.not_mem_iff_fixed.mp hm] at h; exact h
        exact eq_or_conjugate hK hT (mem_marked_fiber_of_fst_mem hη hj) hj (S.adjoint_mem_iff.mpr hδ) hd
    · rw [if_neg hj, next_of_not_mem hj]
      show _ ↔ (M.sp x = η ∨ M.sp x = S.adj_100 η)
      constructor
      · rintro (h | h)
        · exact absurd (by rw [← h, S.pointwise_refl_eq_1]; exact h_mem_2306) hj
        · exact absurd (by rw [← S.adjoint_relation_injective_1 h]; exact h_mem_2306) hη
      · rintro (h | h)
        · exact absurd (by rw [← h]; exact h0) hη
        · exact absurd (by rw [← h]; exact h0) hj
  · refine ⟨M.sp x, h0, fun η hη => ?_⟩
    by_cases hj : (S.adj_100 η).1 ∈ T
    · rw [if_pos hj, directional_valuation_iff, next_of_adjoint_mem hj]
      constructor
      · rintro (h | h)
        · right; rw [h]
        · right; rw [h, residue_comparison_fst_eq]
      · rintro (h | h)
        · exact absurd (by rw [h]; exact hj) h0
        · exact eq_or_conjugate hK hT (mem_marked_fiber_of_fst_mem hη hj) hj (mem_marked_fiber_of_fst_mem h0 (by rw [h]; exact hj)) h
    · rw [if_neg hj, next_of_not_mem hj]
      exact Iff.rfl

end FiniteFieldSet

open FiniteFieldSet in
theorem place_incidence_bound : place_compatibility_condition := by
  intro hK L Ω F _ _ _ _ S T hT
  refine ⟨exists_real_invertible_intertwiner hK hT, fun i hi => ?_, fun M => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := exists_projective_rep_and_value hT hi
    exact ⟨place_outside (γ := S.adj_100 γ) (hT.exists_uniform_weight_relation γ hγ hi), by show (S.adj_100 (S.adj_100 γ)).1 = γ.1; rw [S.pointwise_refl_eq_1]⟩
  · have h := fun x => addition_formula_derivatives hK hT M x
    choose s hs h_lt_554 using h
    refine ⟨fun x => place_outside (hs x), fun p β x => ?_⟩
    show place_outside (hs x) = β ∨ place_outside (hs x) = complement_place_map hT β ↔ _
    rw [← h_lt_554 x (S.uniform_test_estimate T β) β.1.2]
    constructor
    · rintro (h | h)
      · left; exact congrArg (S.uniform_test_estimate T) h
      · right; exact congrArg (S.uniform_test_estimate T) h
    · rintro (h | h)
      · left; exact uniform_test_injective h
      · right; exact uniform_test_injective h

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
