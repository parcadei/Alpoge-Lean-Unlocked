module
public import P.SmulFinsetSumCharacter_M60441
public import P.SquareCornerBounds_M08298
public import P.BoxConeOfObservable_M48550
import P.SumCharacterEqJointCondition_M70864
import P.PrimePowerLiftConditionReindex_M74183
import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.FiniteDecomposition
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem foldr_add_mem_parameter_fiber {Γ ι : Type} (Z : characteristic_locus → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ parameter_fiber_set w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ parameter_fiber_set w.A Z := by
  induction l with
  | nil => exact (box_cone_of_observable w.A Z).zero
  | cons i l ih => exact (box_cone_of_observable w.A Z).box _ (hu i) _ ih

theorem joint_observable_sum_fold {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, characteristic_locus → Γ k} (int_109 : joint_observable_condition Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ parameter_fiber_set w.A (Z k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, MetricCone.box_zero_eq_top]
  | cons i l ih =>
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((dist_character_sum_le_1 w.A int_109 (fun k => hu k i)
      fun k => foldr_add_mem_parameter_fiber (Z k) l (u k) fun j => hu k j).2).symm

theorem fold_box_add_eq_zero {ι : Type} (l : List ι) (f : ι → w.A.M.F) (h : ∀ c ∈ l, f c = 0) :
    (l.map f).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = 0
    rw [h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd), MetricCone.box_zero_eq_top]

theorem fold_box_eq_single {ι : Type} (l : List ι) (hl : l.Nodup) (f : ι → w.A.M.F) {b : ι} (hb : b ∈ l)
    (h0 : ∀ c ∈ l, c ≠ b → f c = 0) : (l.map f).foldr (· ⊞₂ ·) 0 = f b := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = f b
    obtain ⟨nonvanishing_on_closed_ball_of_frequently, hl'⟩ := List.nodup_cons.1 hl
    by_cases hcb : c = b
    · subst hcb
      rw [fold_box_add_eq_zero l f fun d hd => h0 d (List.mem_cons_of_mem _ hd) fun e => nonvanishing_on_closed_ball_of_frequently (e ▸ hd), MetricCone.box_zero_eq_top]
    · have hbl : b ∈ l := by
        rcases List.mem_cons.1 hb with e | e
        · exact absurd e.symm hcb
        · exact e
      rw [h0 c List.mem_cons_self hcb, ih hl' hbl fun d hd => h0 d (List.mem_cons_of_mem _ hd), binary_sum_comm,
        MetricCone.box_zero_eq_top]

theorem square_corner_bounds_weighted_product {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (F : ∀ α : Φ × Fin (r + 1), Inv_100 w (ZMod (q α))) :
    SquareCornerBounds (Inv_100.wei_100 F) (exi_108 (complex_period_condition.scale_box_equiv_1 q) (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 q))
      (Inv_100.wei_100 fun φ => Inv_100.wei_100 fun β : Unit × Fin (r + 1) => F (φ, β.2))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨h_loc_2770, hI⟩ := (joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX
  have hmem : ∀ α, (F α).Y (fun o => X o α) ∈ parameter_fiber_set w.A (fun o => X o α) := fun α =>
    ⟨(F α).fix _ (h_loc_2770 α), (F α).mean _ (h_loc_2770 α)⟩
  have h0 : ∀ α, (0 : w.A.M.F) ∈ parameter_fiber_set w.A (fun o => X o α) := fun α =>
    (box_cone_of_observable w.A _).zero
  set x : ∀ α : Φ × Fin (r + 1), w.A.M.F := fun α => (F α).Y fun o => X o α with hx
  have h_loc_23221 : ∀ (P : Φ × Fin (r + 1) → Prop) [DecidablePred P] α,
      (if P α then x α else 0) ∈ parameter_fiber_set w.A (fun o => X o α) := by
    intro P _ α
    split_ifs
    · exact hmem α
    · exact h0 α
  have hA : prime_power_fiber_scaling_finset_sum Finset.univ x = prime_power_fiber_scaling_finset_sum Finset.univ fun φ : Φ =>
      prime_power_fiber_scaling_finset_sum Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0 := by
    have e := joint_observable_sum_fold hI (Finset.univ : Finset Φ).toList
      (fun α φ => if α.1 = φ then x α else 0) fun α φ => h_loc_23221 (fun β => β.1 = φ) α
    refine (Eq.trans ?_ e).trans rfl
    refine finset_sum_character_congr_1 fun α _ => ?_
    rw [fold_box_eq_single _ (Finset.nodup_toList _) _ (Finset.mem_toList.2 (Finset.mem_univ α.1))
      fun c _ hc => if_neg fun e => hc e.symm, if_pos rfl]
  have hB : ∀ φ : Φ, (prime_power_fiber_scaling_finset_sum Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun β : Unit × Fin (r + 1) => x (φ, β.2) := by
    intro φ
    have e := joint_observable_sum_fold hI (Finset.univ : Finset (Unit × Fin (r + 1))).toList
      (fun α β => if α = (φ, β.2) then x α else 0) fun α β => h_loc_23221 (fun γ => γ = (φ, β.2)) α
    refine (Eq.trans ?_ e).trans ?_
    · refine finset_sum_character_congr_1 fun α _ => ?_
      by_cases hα : α.1 = φ
      · rw [if_pos hα, fold_box_eq_single _ (Finset.nodup_toList _) _
          (Finset.mem_toList.2 (Finset.mem_univ ((), α.2))) fun c _ hc => if_neg fun e => hc ?_]
        · split_ifs with h
          · rfl
          · exact (h (Prod.ext_iff.2 ⟨hα, rfl⟩)).elim
        · exact Prod.ext (Subsingleton.elim _ _) (by rw [e])
      · rw [if_neg hα, fold_box_add_eq_zero _ _ fun c _ => if_neg fun e => hα (by rw [e])]
    · show ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0 =
        ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0
      congr 2
      funext β
      exact (fold_box_eq_single _ (Finset.nodup_toList _) (fun k => if k = (φ, β.2) then x k else 0)
        (Finset.mem_toList.2 (Finset.mem_univ (φ, β.2))) fun c _ hc => if_neg hc).trans (if_pos rfl)
  show prime_power_fiber_scaling_finset_sum Finset.univ x = prime_power_fiber_scaling_finset_sum Finset.univ fun φ : Φ => prime_power_fiber_scaling_finset_sum Finset.univ fun β : Unit × Fin (r + 1) =>
    (F (φ, β.2)).Y fun o => X o (φ, β.2)
  rw [hA]
  exact finset_sum_character_congr_1 fun φ _ => hB φ

end ExtendedRiemannHypothesis_1.Full_1.FiniteDecomposition
