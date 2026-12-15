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

theorem rel_sup_le_add (A A' B B' : M.toint_102.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' :=
  (M.rel_triangle_1 _ (A' ⊔ B) _).trans <| add_le_add (M.rel_finset_sup_le_integral A A' B) <| by
    simpa only [sup_comm A'] using M.rel_finset_sup_le_integral B B' A'

theorem relation_inf_le_add (A A' B B' : M.toint_102.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' :=
  (M.rel_triangle_1 _ (A' ⊓ B) _).trans <| add_le_add (M.rel_inf_le_2 A A' B) <| by
    simpa only [inf_comm A'] using M.rel_inf_le_2 B B' A'

theorem integral_criterion_of_unit_scaling {A A' B B' : M.toint_102.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.rel_monotone_left hA B).trans (M.rel_antitone_right_1 A' hB)

theorem relative_value_le_sup_split {P P' Q X : M.toint_102.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have h : X ⊓ ((X ⊔ P') ⊓ Q ⊔ P') = X ⊓ (P' ⊔ Q) := by
    rw [inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc, inf_sup_self, sup_comm]
  rw [← M.rel_sup_right_1 ((X ⊔ P') ⊓ Q) P']
  exact (M.rel_triangle_1 _ _ _).trans <| add_le_add ((M.rel_eq_of_inf_eq h).trans_le <|
    (M.rel_monotone_left hX _).trans (M.rel_finset_sup_le_integral P P' Q)) le_rfl

theorem exists_small_rel_interval {P : ℝ → M.toint_102.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  by_contra! hcon
  have form_nonneg_of_mem : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))
  set d := (t - s) / n
  have hd : 0 < d := div_pos (sub_pos.2 hst) form_nonneg_of_mem
  have hnd : n * d = t - s := mul_div_cancel₀ _ form_nonneg_of_mem.ne'
  have key : ∀ k : ℕ, k ≤ n → k * ε ≤ M.rel (P s) (P (s + k * d)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k : ℝ) + 1) * d ≤ n * d := by gcongr; exact_mod_cast hk
      have h2 : s ≤ s + k * d := le_add_of_nonneg_right (by positivity)
      push_cast
      rw [M.rel_add (hP (by linarith)) (hP h2), add_mul, one_mul]
      exact add_le_add (ih (by omega)) (hcon _ _ h2 (by linarith) (by linarith)).le
  exact not_le.2 hn (by simpa [hnd] using key n le_rfl)

def SquareCornerBounds {α : Type} (l : Filter α) (A B : α → M.toint_102.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace SquareCornerBounds
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toint_102.Sub ι}

theorem square_corner_bounds_of_tendsto_zero {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) : M.SquareCornerBounds l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (.of_forall fun _ => zero_le) h

theorem hei_100 (h : ∀ᶠ x in l, A x ≤ B x) : M.SquareCornerBounds l A B :=
  square_corner_bounds_of_tendsto_zero tendsto_const_nhds (h.mono fun _ hx => (M.ree_100 hx).le)

theorem trans (h : M.SquareCornerBounds l A B) (h' : M.SquareCornerBounds l B C) : M.SquareCornerBounds l A C :=
  square_corner_bounds_of_tendsto_zero (by simpa using h.add h') (.of_forall fun _ => M.rel_triangle_1 _ _ _)

theorem mono (h : M.SquareCornerBounds l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) :
    M.SquareCornerBounds l A B :=
  square_corner_bounds_of_tendsto_zero h ((hA.and hB).mono fun _ hx => M.integral_criterion_of_unit_scaling hx.1 hx.2)

theorem ana_100 (h : M.SquareCornerBounds l A A') (h' : M.SquareCornerBounds l B B') :
    M.SquareCornerBounds l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  square_corner_bounds_of_tendsto_zero (by simpa using h.add h') (.of_forall fun _ => M.rel_sup_le_add _ _ _ _)

theorem log_quadratic_bound (h : M.SquareCornerBounds l A A') (h' : M.SquareCornerBounds l B B') :
    M.SquareCornerBounds l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  square_corner_bounds_of_tendsto_zero (by simpa using h.add h') (.of_forall fun _ => M.relation_inf_le_add _ _ _ _)

theorem generated_sup_and_bound (h : M.SquareCornerBounds l A C) (h' : M.SquareCornerBounds l B C) : M.SquareCornerBounds l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using SquareCornerBounds.ana_100 h h'

theorem square_corner_bounds_inf (h : M.SquareCornerBounds l A B) (h' : M.SquareCornerBounds l A C) : M.SquareCornerBounds l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using SquareCornerBounds.log_quadratic_bound h h'

theorem square_corner_bounds_sup {J : Type*} {s : Finset J} {F : J → α → M.toint_102.Sub ι}
    (h : ∀ j ∈ s, M.SquareCornerBounds l (F j) C) : M.SquareCornerBounds l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hei_100 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).generated_sup_and_bound (ih fun i hi => h i (by simp [hi]))

theorem corner_bounds_finset_inf {J : Type*} {s : Finset J} {F : J → α → M.toint_102.Sub ι}
    (h : ∀ j ∈ s, M.SquareCornerBounds l A (F j)) : M.SquareCornerBounds l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hei_100 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).square_corner_bounds_inf (ih fun i hi => h i (by simp [hi]))

theorem expanded_relation_zero_iff [l.NeBot] {X Y : M.toint_102.Sub ι} (h : M.SquareCornerBounds l (fun _ => X) fun _ => Y) :
    M.rel X Y = 0 :=
  tendsto_const_nhds_iff.mp h
end SquareCornerBounds
end RelativeSubmoduleMeasure

namespace CompleteStrictRank
variable {R : Type} [CommRing R] (M : CompleteStrictRank.{u} R) {ι : Type} [Fintype ι] {A B : M.toint_102.Sub ι}

theorem le_of_relative_measure_arbitrarily_small (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem dir_103 {α : Type} {l : Filter α} [l.NeBot]
    (h : M.toRelativeSubmoduleMeasure.SquareCornerBounds l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict (RelativeSubmoduleMeasure.SquareCornerBounds.expanded_relation_zero_iff h)
end CompleteStrictRank

end Ari_102
