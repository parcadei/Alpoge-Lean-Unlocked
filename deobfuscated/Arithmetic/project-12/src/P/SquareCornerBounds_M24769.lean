module

public import P.Core_M38654

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102
universe u

namespace RelativeSubmoduleMeasure
variable {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ι : Type} [Fintype ι]

theorem rel_sup_le_add (A A' B B' : M.toint_102.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.rel_triangle_1 _ (A' ⊔ B) _).trans (add_le_add (M.rel_finset_sup_le_integral _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact M.rel_finset_sup_le_integral _ _ _

theorem relation_inf_le_add (A A' B B' : M.toint_102.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.rel_triangle_1 _ (A' ⊓ B) _).trans (add_le_add (M.rel_inf_le_2 _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact M.rel_inf_le_2 _ _ _

theorem integral_criterion_of_unit_scaling {A A' B B' : M.toint_102.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.rel_monotone_left hA B).trans (M.rel_antitone_right_1 A' hB)

theorem relative_value_le_sup_split {P P' Q X : M.toint_102.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have int_109 : X ⊔ P' ≤ P ⊔ Q := sup_le hX (hP.trans le_sup_left)
  refine (M.rel_monotone_left le_sup_left P').trans
    ((M.rel_triangle_1 (X ⊔ P') ((X ⊔ P') ⊓ (P' ⊔ Q)) P').trans (add_le_add ?_ ?_))
  · rw [M.rel_inf_right]
    exact (M.rel_monotone_left int_109 _).trans (M.rel_finset_sup_le_integral _ _ _)
  · rw [inf_comm, sup_inf_assoc_of_le Q le_sup_right, M.rel_sup_left, inf_comm]

theorem exists_small_rel_interval {P : ℝ → M.toint_102.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  by_contra! hcon
  set p : ℕ → ℝ := fun n => t - (t - s) / (n + 1) with hp
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    simp only [hp]
    gcongr
    linarith
  have hp0 : p 0 = s := by simp [hp]
  have hs : ∀ n, s ≤ p n := fun n => hp0 ▸ hmono.monotone n.zero_le
  have ht : ∀ n, p n ≤ t := fun n => sub_le_self _ (div_nonneg (by linarith) (by positivity))
  have hsum : ∀ n : ℕ, n * ε ≤ M.rel (P s) (P (p n)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hmono n.lt_succ_self
      rw [M.rel_add (hP hn.le) (hP (hs n)), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hcon _ _ (hs n) hn (ht _)).le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  exact hn.not_ge ((hsum n).trans (M.rel_antitone_right_1 _ (hP (ht n))))

def SquareCornerBounds {α : Type} (l : Filter α) (A B : α → M.toint_102.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace SquareCornerBounds
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toint_102.Sub ι}

theorem square_corner_bounds_of_tendsto_zero {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) :
    M.SquareCornerBounds l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf (.of_forall fun _ => zero_le) h

theorem hei_100 (h : ∀ᶠ x in l, A x ≤ B x) : M.SquareCornerBounds l A B :=
  square_corner_bounds_of_tendsto_zero tendsto_const_nhds (h.mono fun _ hx => (M.ree_100 hx).le)

theorem trans (h : M.SquareCornerBounds l A B) (h' : M.SquareCornerBounds l B C) : M.SquareCornerBounds l A C :=
  square_corner_bounds_of_tendsto_zero (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_triangle_1 _ _ _)

theorem mono (h : M.SquareCornerBounds l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) : M.SquareCornerBounds l A B :=
  ((hei_100 hA).trans h).trans (hei_100 hB)

theorem ana_100 (h : M.SquareCornerBounds l A A') (h' : M.SquareCornerBounds l B B') : M.SquareCornerBounds l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  square_corner_bounds_of_tendsto_zero (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_sup_le_add _ _ _ _)

theorem log_quadratic_bound (h : M.SquareCornerBounds l A A') (h' : M.SquareCornerBounds l B B') : M.SquareCornerBounds l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  square_corner_bounds_of_tendsto_zero (by simpa using Tendsto.add h h') (.of_forall fun _ => M.relation_inf_le_add _ _ _ _)

theorem generated_sup_and_bound (h : M.SquareCornerBounds l A C) (h' : M.SquareCornerBounds l B C) : M.SquareCornerBounds l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using h.ana_100 h'

theorem square_corner_bounds_inf (h : M.SquareCornerBounds l A B) (h' : M.SquareCornerBounds l A C) : M.SquareCornerBounds l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using h.log_quadratic_bound h'

theorem square_corner_bounds_sup {J : Type*} {s : Finset J} {F : J → α → M.toint_102.Sub ι} (h : ∀ j ∈ s, M.SquareCornerBounds l (F j) C) :
    M.SquareCornerBounds l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hei_100 (.of_forall fun _ => bot_le)
  | insert j s _ ih =>
    simpa only [Finset.sup_insert] using
      (h j (Finset.mem_insert_self j s)).generated_sup_and_bound (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem corner_bounds_finset_inf {J : Type*} {s : Finset J} {F : J → α → M.toint_102.Sub ι} (h : ∀ j ∈ s, M.SquareCornerBounds l A (F j)) :
    M.SquareCornerBounds l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hei_100 (.of_forall fun _ => le_top)
  | insert j s _ ih =>
    simpa only [Finset.inf_insert] using
      (h j (Finset.mem_insert_self j s)).square_corner_bounds_inf (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem expanded_relation_zero_iff [l.NeBot] {X Y : M.toint_102.Sub ι} (h : M.SquareCornerBounds l (fun _ => X) fun _ => Y) : M.rel X Y = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h
end SquareCornerBounds
end RelativeSubmoduleMeasure

namespace CompleteStrictRank
variable {R : Type} [CommRing R] (M : CompleteStrictRank.{u} R) {ι : Type} [Fintype ι] {A B : M.toint_102.Sub ι}

theorem le_of_relative_measure_arbitrarily_small (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem dir_103 {α : Type} {l : Filter α} [l.NeBot] (h : M.toRelativeSubmoduleMeasure.SquareCornerBounds l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict h.expanded_relation_zero_iff
end CompleteStrictRank

end Ari_102
