module

public import P.UniformCriterionIffCongruent_M26108

@[expose] public section

noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteSetMeasure

variable {Γ Δ Θ : Type}

theorem exists_pairwise_disjoint_renamings (I₁ A : Finset prime_measure_index) : ∃ (σ : ℕ → residue_coordinate_space) (J : ℕ → Finset prime_measure_index),
    (∀ i, residue_index_sets_compatible (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose σ J scaled_box_comparison exists_coordinate_basis_extension using exists_disjoint_translate I₁
  let used : ℕ → Finset prime_measure_index := fun n => Nat.rec A (fun _ B => B ∪ J B) n
  have step : ∀ n, used (n + 1) = used n ∪ J (used n) := fun _ => rfl
  have mono : Monotone used := monotone_nat_of_le_succ fun n => step n ▸ Finset.subset_union_left
  have lt : ∀ i i', i < i' → Disjoint (J (used i)) (J (used i')) := fun i i' h =>
    ((scaled_box_comparison (used i')).mono_right (le_trans (le_trans Finset.subset_union_right (mono h))
      Finset.subset_union_right)).symm
  refine ⟨fun i => σ (used i), fun i => J (used i), fun i => exists_coordinate_basis_extension _, fun i => ?_, fun i i' h => ?_⟩
  · exact (scaled_box_comparison (used i)).mono_right (Finset.union_subset_union le_rfl (mono i.zero_le))
  · exact (lt_or_gt_of_ne h).elim (lt i i') fun h' => (lt i' i h').symm

private theorem frame_matrix_congr {A B : characteristic_locus → Prop} (h : ∀ ω, A ω ↔ B ω) : thi_100 A = thi_100 B :=
  congrArg thi_100 (funext fun ω => propext (h ω))

private theorem measure_eq_zero_of_forall_not_1 {A : characteristic_locus → Prop} (h : ∀ ω, ¬A ω) : thi_100 A = 0 := by
  rw [frame_matrix_congr (B := fun _ => False) fun ω => iff_false_intro (h ω)]
  simp [thi_100]

theorem conditional_independence_of_observable {V : characteristic_locus → Θ} {Z : characteristic_locus → Γ} {W : characteristic_locus → Δ} (h : Indep W V) (int_109 : observable_relation Z V) :
    characteristic_locus_compatibility_1 V (exi_114 Z W) Z := by
  have h_loc_9952 : Loc Z := h.2.1.smooth_curve_pair_function int_109
  refine ⟨h.2.1, h_loc_9952.exi_114 h.1, h_loc_9952, fun c ⟨z, w⟩ e => ?_⟩
  by_cases hz : z = e
  · subst hz
    have h₁ := (h.mono (Y := W) (Y' := exi_114 V Z) (fun _ _ e => e) fun _ _ e => Prod.ext e (int_109 _ _ e)).2.2 w (c, z)
    have h₂ := (h.mono (Y := W) (fun _ _ e => e) int_109).2.2 w z
    simp only [Prod.mk.injEq] at h₁ ⊢
    rw [frame_matrix_congr (A := fun ω => V ω = c ∧ (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ V ω = c ∧ Z ω = z)
        fun ω => by tauto, h₁,
      frame_matrix_congr (A := fun ω => (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ Z ω = z) fun ω => by tauto, h₂]
    ring
  · have none : ∀ ω, ¬(exi_114 Z W ω = (z, w) ∧ Z ω = e) := fun ω h => hz ((congrArg Prod.fst h.1).symm.trans h.2)
    rw [measure_eq_zero_of_forall_not_1 none, measure_eq_zero_of_forall_not_1 fun ω h => none ω h.2, zero_mul, mul_zero]

theorem independent_given_unit {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') : characteristic_locus_compatibility_1 Z Z' fun _ => () :=
  ⟨h.1, h.2.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z _ => by simpa [thi_100] using h.2.2 c z⟩

def omit_coordinate (Z : characteristic_locus → Γ) (W : ℕ → characteristic_locus → Δ) (i N : ℕ) : characteristic_locus → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  exi_114 Z fun ω l => W l ω

theorem observable_of_ne_omitted {Z : characteristic_locus → Γ} {W : ℕ → characteristic_locus → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    observable_relation (exi_114 Z (W j)) (omit_coordinate Z W i N) :=
  fun _ _ e => Prod.ext (congrArg Prod.fst e :) (congrFun (congrArg Prod.snd e) ⟨j, hj, hi⟩)

theorem indep_residue_coordinate_family {Z : characteristic_locus → Γ} {W : ℕ → characteristic_locus → Δ} (h : ∀ i, Indep (W i) (exi_114 Z fun ω (l : Fin i) => W l ω))
    (i N : ℕ) : Indep (W i) (omit_coordinate Z W i N) := by
  induction N with
  | zero => exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :) (funext fun l => by omega)
  | succ N ih =>
    by_cases hN : N ≤ i
    · exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :)
        (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, by omega⟩)
    · have new : Indep (W N) (exi_114 (W i) (omit_coordinate Z W i N)) := (h N).mono (fun _ _ e => e) fun _ _ e =>
        Prod.ext (congrFun (congrArg Prod.snd e) ⟨i, by omega⟩) (Prod.ext (congrArg Prod.fst e :)
          (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, l.2.1⟩))
      refine (new.indep_pair_reassoc ih).2.mono (fun _ _ e => e) fun ω ω' e => Prod.ext (congrArg (·.2.1) e) (funext fun l => ?_)
      by_cases hl : l.1 = N
      · have last : W N ω = W N ω' := congrArg Prod.fst e
        exact show W l ω = W l ω' by rw [hl, last]
      · exact congrFun (congrArg (·.2.2) e) ⟨l, by omega, l.2.2⟩

end Ari_102.PrimeLocalAnalysis.FiniteSetMeasure
