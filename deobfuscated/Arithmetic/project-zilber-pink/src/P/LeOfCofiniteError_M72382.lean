module
public import P.TransformMemOfMem_M65676

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteMatrixBounds_1
open Closed_1
variable {T : Closed_1} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem le_of_cofinite_error (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0))
    (hX : ∀ n, X ≤ A n) (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| nonpos_iff_eq_zero.1 <| ge_of_tendsto' h fun n =>
    (T.rel_monotone_left (hX n) Y).trans (T.rel_antitone_right_1 _ (hY n))

theorem tendsto_join_distance_zero (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.rel_finset_sup_le_integral _ _ X

theorem exists_lower_limit_of_bounded_chain (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, add_zero] using hB), fun n => T.strict (h0 n), hB⟩

theorem exists_upper_bound_rel_tendsto_zero (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, zero_add] using hB), fun n => T.strict (h0 n), hB⟩

theorem relative_measure_ne_top_1 (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.exists_group_factorization φ S) (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) ≠ ∞ :=
  T.rel_ne_top_of_generic_fiberwise ⟨_, one_action_mem φ hS⟩ ⟨_, scaled_power_mem_lattice φ⟩

theorem successor_join_eq_current (n : ℕ) (S : T.Sub ι) : T.exists_group_factorization (n + 1 : ℕ) S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) = T.exists_group_factorization n S :=
  group_factorization_absorb (by exact_mod_cast n.le_succ) S

theorem factorization_rel_tendsto_zero (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.exists_group_factorization n S ≤ T.exists_group_factorization n (A k)) ∧
      Tendsto (fun k => T.rel (T.exists_group_factorization n (A k)) (T.exists_group_factorization n S)) atTop (𝓝 0) := by
  have lim (n : ℕ) := exists_lower_limit_of_bounded_chain (A := fun k => T.exists_group_factorization n (A k)) (fun k => one_action_mem _ (hA k))
    (fun k l h => group_bound_mono _ (anti h)) (relative_measure_ne_top_1 n (hA 0)) fun k =>
      T.rel_antitone_right_1 _ (filtration_bound_le_factorization _ _)
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) := by
    have hs := by simpa only [successor_join_eq_current] using tendsto_join_distance_zero (hlim (n + 1)) (T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι))
    have le k : L (n + 1) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) ≤ T.exists_group_factorization n (A k) :=
      successor_join_eq_current n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (le_of_cofinite_error (B := fun _ => _) hs (hle n) fun _ => le_rfl)
      (le_of_cofinite_error (B := fun _ => _) (hlim n) le fun _ => le_rfl)
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.exists_group_factorization n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem factorization_rel_reverse_tendsto_zero (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.exists_group_factorization n (A k) ≤ T.exists_group_factorization n S) ∧
        Tendsto (fun k => T.rel (T.exists_group_factorization n S) (T.exists_group_factorization n (A k))) atTop (𝓝 0) := by
  have lim (n : ℕ) := exists_upper_bound_rel_tendsto_zero (A := fun k => T.exists_group_factorization n (A k)) (fun k => one_action_mem _ (hA k))
    (fun k l h => group_bound_mono _ (mono h)) (relative_measure_ne_top_1 n hU) fun k =>
      (T.rel_monotone_left (group_bound_mono _ (hAU k)) _).trans (T.rel_antitone_right_1 _ (filtration_bound_le_factorization _ _))
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) := by
    have hs := by simpa only [successor_join_eq_current] using tendsto_join_distance_zero (hlim (n + 1)) (T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι))
    have le k : T.exists_group_factorization n (A k) ≤ L (n + 1) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) :=
      successor_join_eq_current n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (le_of_cofinite_error (A := fun _ => _) (hlim n) (fun _ => le_rfl) le)
      (le_of_cofinite_error (A := fun _ => _) hs (fun _ => le_rfl) (hle n))
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.exists_group_factorization n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem subspace_sup_eq {s : Set (T.Sub ι)} (h : T.subspace_family_condition s S) : T.subspace_sup s = S := by
  have e : ∃ S, T.subspace_family_condition s S := ⟨S, h⟩
  simp only [Closed_1.subspace_sup, e, ↓reduceDIte]
  exact le_antisymm (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1) (e.choose_spec.2.2 _ h.1 h.2.1)

theorem subspace_measure_eq {s : Set (T.Sub ι)} (h : T.subobject_family_condition s S) : T.subspace_supremum s = S := by
  have e : ∃ S, T.subobject_family_condition s S := ⟨S, h⟩
  simp only [Closed_1.subspace_supremum, e, ↓reduceDIte]
  exact le_antisymm (e.choose_spec.2.2 _ h.1 h.2.1) (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1)

theorem exists_limit_rel_left {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.subspace_family_condition (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.exists_group_factorization φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := factorization_rel_tendsto_zero (A := fun k : ℕ => A k) (fun k => hA k)
    fun k l h => anti (Nat.cast_le.2 h)
  refine ⟨S, ⟨hS, ?_, fun B hB hBA => le_of_forall_le_sup hB hS fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact le_of_forall_le_sup hS (hA t) fun n =>
      ((le_factorized_value _ S).trans ((hle n).1 ⌈t⌉₊)).trans (group_bound_mono _ (anti (Nat.le_ceil t)))
  · exact le_of_cofinite_error (B := fun _ => _) (hle n).2
      (fun k => (hBA _ ⟨k, rfl⟩).trans (le_factorized_value _ _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (T.rel_monotone_left ((anti (Nat.floor_le ht)).trans (le_factorized_value _ _)) _).trans
      (T.rel_antitone_right_1 _ (group_factorization_monotone (Nat.le_ceil φ) S))

theorem exists_limit_rel_right {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A)
    (hU : U ∈ T.C ι) (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.subobject_family_condition (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel S (T.exists_group_factorization φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := factorization_rel_reverse_tendsto_zero (A := fun k : ℕ => A k) (fun k => hA k)
    (fun k l h => mono (Nat.cast_le.2 h)) hU fun k => hAU k
  refine ⟨S, ⟨hS, ?_, fun B hB hAB => le_of_forall_le_sup hS hB fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact le_of_forall_le_sup (hA t) hS fun n =>
      ((mono (Nat.le_ceil t)).trans (le_factorized_value _ _)).trans ((hle n).1 ⌈t⌉₊)
  · exact le_of_cofinite_error (A := fun _ => _) (hle n).2 (fun _ => le_factorized_value _ _)
      fun k => group_bound_mono _ (hAB _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.rel_antitone_right_1 _
      ((group_bound_mono _ (mono (Nat.floor_le t.2))).trans (group_factorization_monotone (Nat.le_ceil φ) _))).trans
      (T.rel_monotone_left (le_factorized_value _ S) _)

theorem relation_to_origin_finite (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (one_action_mem 0 hS)).1 (T.rel_monotone_left (le_factorized_value 0 S) _)

theorem mem_subspace_family (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, hBS, hlim⟩ := exists_lower_limit_of_bounded_chain (A := fun n : ℕ => T.exists_group_factorization n S) (fun n => one_action_mem _ hS)
    (fun m n h => group_factorization_monotone (Nat.cast_le.2 h) S) h fun n =>
      (T.rel_antitone_right_1 _ (le_factorized_value _ S)).trans <| (T.rel_sup_left _ S).le.trans <|
        T.rel_monotone_left (T.ackermann_iterate_bound _ (Nat.cast_nonneg 0) _ (T.matrix_card_le ι (T.mem_valuation_subring_of_is_integral_2 ι))) S
  exact le_antisymm (le_of_forall_le_sup (T.matrix_card_le ι hB) hS hBS)
    (le_of_cofinite_error (B := fun _ => B) hlim (fun _ => le_factorized_value _ S) fun _ => le_rfl) ▸ hB

end Ari_102.FiniteMatrixBounds_1
