module

public import P.TransformMemOfMem_M65676

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteMatrixBounds_1
open Closed_1
variable {T : Closed_1} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem le_of_cofinite_error (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (hX : ∀ n, X ≤ A n)
    (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| le_zero_iff.1 <| ge_of_tendsto' h fun n =>
    (T.toRelativeSubmoduleMeasure.rel_monotone_left (hX n) Y).trans (T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ (hY n))

theorem tendsto_join_distance_zero (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.toRelativeSubmoduleMeasure.rel_finset_sup_le_integral _ _ _

theorem exists_lower_limit_of_bounded_chain (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, add_zero] using hB), fun n => T.strict (h₀ n), hB⟩

theorem exists_upper_bound_rel_tendsto_zero (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, zero_add] using hB), fun n => T.strict (h₀ n), hB⟩

theorem relative_measure_ne_top_1 (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.exists_group_factorization φ S) (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) ≠ ∞ :=
  CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise (N := T.toCommensurableSublatticeFamily) ⟨_, one_action_mem φ hS⟩ ⟨_, scaled_power_mem_lattice φ⟩

theorem successor_join_eq_current (n : ℕ) (S : T.Sub ι) : T.exists_group_factorization (n + 1 : ℕ) S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) = T.exists_group_factorization n S :=
  group_factorization_absorb (Nat.cast_le.2 n.le_succ) S

theorem factorization_rel_tendsto_zero (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.exists_group_factorization n S ≤ T.exists_group_factorization n (A k)) ∧ Tendsto (fun k => T.rel (T.exists_group_factorization n (A k)) (T.exists_group_factorization n S)) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => exists_lower_limit_of_bounded_chain (A := fun k => T.exists_group_factorization n (A k))
    (fun k => one_action_mem n (hA k)) (fun k k' h => group_bound_mono n (anti h)) (relative_measure_ne_top_1 n (hA 0))
    fun k => T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ (filtration_bound_le_factorization n _)
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (le_of_cofinite_error (tendsto_join_distance_zero (lim (n + 1)) _) (fun k => (le n k).trans (successor_join_eq_current n _).ge) fun _ => le_rfl)
    (le_of_cofinite_error (lim n) (fun k => (sup_le_sup_right (le (n + 1) k) _).trans (successor_join_eq_current n _).le)
      fun _ => le_rfl)
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.exists_group_factorization n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem factorization_rel_reverse_tendsto_zero (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι) (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.exists_group_factorization n (A k) ≤ T.exists_group_factorization n S) ∧ Tendsto (fun k => T.rel (T.exists_group_factorization n S) (T.exists_group_factorization n (A k))) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => exists_upper_bound_rel_tendsto_zero (A := fun k => T.exists_group_factorization n (A k))
    (fun k => one_action_mem n (hA k)) (fun k k' h => group_bound_mono n (mono h)) (relative_measure_ne_top_1 n hU)
    fun k => (T.toRelativeSubmoduleMeasure.rel_monotone_left (group_bound_mono n (hAU k)) _).trans
      (T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ (filtration_bound_le_factorization n _))
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (le_of_cofinite_error (lim n) (fun _ => le_rfl)
      fun k => (successor_join_eq_current n _).ge.trans (sup_le_sup_right (le (n + 1) k) _))
    (le_of_cofinite_error (tendsto_join_distance_zero (lim (n + 1)) _) (fun _ => le_rfl) fun k => (successor_join_eq_current n _).le.trans (le n k))
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.exists_group_factorization n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem subspace_sup_eq {s : Set (T.Sub ι)} (h : T.subspace_family_condition s S) : T.subspace_sup s = S := by
  have ex : ∃ S, T.subspace_family_condition s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [subspace_sup, dite_eq_left ex]
  exact le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem subspace_measure_eq {s : Set (T.Sub ι)} (h : T.subobject_family_condition s S) : T.subspace_supremum s = S := by
  have ex : ∃ S, T.subobject_family_condition s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [subspace_supremum, dite_eq_left ex]
  exact le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)

theorem exists_limit_rel_left {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.subspace_family_condition (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel (A t) (T.exists_group_factorization φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := factorization_rel_tendsto_zero (A := fun k => A k) (fun k => hA k)
    fun k k' hk => anti (Nat.cast_le.2 hk)
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => le_of_forall_le_sup hS (hA t) fun n => ?_,
    fun B hB le => le_of_forall_le_sup hB hS fun n => ?_⟩, fun φ => ?_⟩
  · exact (le_factorized_value n S).trans (((h n).1 ⌈t⌉₊).trans (group_bound_mono n (anti (Nat.le_ceil t))))
  · exact le_of_cofinite_error (h n).2 (fun k => (le _ ⟨k, rfl⟩).trans (le_factorized_value n _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (T.toRelativeSubmoduleMeasure.rel_monotone_left ((anti (Nat.floor_le ht)).trans (le_factorized_value _ _)) _).trans
      (T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ (group_factorization_monotone (Nat.le_ceil φ) S))

theorem exists_limit_rel_right {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.subobject_family_condition (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel S (T.exists_group_factorization φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := factorization_rel_reverse_tendsto_zero (A := fun k => A k) (fun k => hA k)
    (fun k k' hk => mono (Nat.cast_le.2 hk)) hU fun k => hAU k
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => le_of_forall_le_sup (hA t) hS fun n => ?_,
    fun B hB le => le_of_forall_le_sup hS hB fun n => ?_⟩, fun φ => ?_⟩
  · exact ((mono (Nat.le_ceil t)).trans (le_factorized_value n _)).trans ((h n).1 ⌈t⌉₊)
  · exact le_of_cofinite_error (h n).2 (fun _ => le_factorized_value n S) fun k => group_bound_mono n (le _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.toRelativeSubmoduleMeasure.rel_monotone_left (le_factorized_value _ S) _).trans (T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _
      ((group_factorization_monotone (Nat.le_ceil φ) _).trans (group_bound_mono φ (mono (Nat.floor_le zero_le)))))

theorem relation_to_origin_finite (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (one_action_mem 0 hS)).1 (T.toRelativeSubmoduleMeasure.rel_monotone_left (le_factorized_value 0 S) _)

theorem mem_subspace_family (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, le, lim⟩ := exists_lower_limit_of_bounded_chain (A := fun n => T.exists_group_factorization n S) (fun n => one_action_mem n hS)
    (fun n n' hn => group_factorization_monotone (Nat.cast_le.2 hn) S) (ENNReal.add_ne_top.2 ⟨(T.fin _ (one_action_mem (0 : ℕ) hS)).1, h⟩)
    fun n => (T.rel_triangle_1 _ (T.o.pow ι) _).trans
      (add_le_add_right (T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ (le_factorized_value n S)) _)
  rwa [le_antisymm (le_of_cofinite_error lim (fun n => le_factorized_value n S) fun _ => le_rfl) (le_of_forall_le_sup (T.matrix_card_le ι hB) hS le)]

end Ari_102.FiniteMatrixBounds_1
