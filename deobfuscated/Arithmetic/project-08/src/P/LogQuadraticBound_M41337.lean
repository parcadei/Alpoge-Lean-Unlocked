module

public import P.CompactChartDensityGluing_M95204

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ) (y : P → double_block_equiv)
  {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem quotient_mk_out_of_le {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out (s := s) x))

open Classical in
private theorem quotient_weight_transfer_eq_sum {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    marked_coordinate_weight S q (fun _ a => Quotient.mk σ a.out) (valuation_transfer_of_weights w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x) then w x else 0 := by
  simp only [marked_coordinate_weight, valuation_transfer_of_weights]
  rw [← sum_const_zero (s := (univ : Finset Ω)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const_zero, ← ite_and]
  obtain ⟨o, ho⟩ := hS
  refine ite_congr_of_iff ⟨fun hz p => ⟨hz.2 p, ?_⟩, fun hz => ⟨fun u hu => ?_, fun p => (hz p).1⟩⟩
  · rw [(hz u).1, (hz q).2 rfl, quotient_mk_out_of_le (h u hu)]
  · rintro rfl
    rw [← hz.1 o ho, hz.2 o, quotient_mk_out_of_le (h o ho)]

omit [Fintype P] in
theorem density_eq_of_nonempty {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = compact_chart_density_gluing y S := by
  have := hS.coe_sort
  rw [G.eval_eq_half_support_integral, half_support_integral_eq_density]

private theorem insert_density_increment {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    weighted_flat_value G w y (group_condition_finset_update κ {q} σ) ≤ weighted_flat_value G w y κ + (compact_chart_density_gluing y (insert q S) - compact_chart_density_gluing y S) * lie_100 σ := by
  classical
  have tell := G.tensor_value_of_common_color (valuation_transfer_of_weights w fun p => Quotient.mk (κ p)) y S hS (fun _ a => Quotient.mk σ a.out)
    (fun z hz u hu v wed_100 => by
      obtain ⟨x, hx⟩ := exists_preimage_of_transfer_ne_zero hz
      rw [hx u, hx v, quotient_mk_out_of_le (h u hu), quotient_mk_out_of_le (h v wed_100)]) q
  rw [density_eq_of_nonempty G y hS, density_eq_of_nonempty G y (insert_nonempty q S), ← Nat.card_eq_fintype_card] at tell
  refine le_trans (G.exists_residue_specialization (BasedComparisonFamily.sub' (fun p (a : Quotient (group_condition_finset_update κ {q} σ p)) =>
    (Quotient.mk (κ p) a.out, Quotient.mk σ a.out)) fun z => Eq.symm ?_) y) tell
  refine (quotient_weight_transfer_eq_sum w hS h q _).trans (sum_congr rfl fun x _ => ite_congr_of_iff (forall_congr' fun p => ?_))
  have hz : z p = Quotient.mk _ x ↔ group_condition_finset_update κ {q} σ p (z p).out x := Quotient.eq_mk_iff_out
  dsimp only
  rw [hz, Quotient.eq, Quotient.eq]
  generalize (z p).out = x'
  by_cases hp : p = q
  · rw [setoid_update_of_mem κ σ (mem_singleton.2 hp)]
    exact and_congr_right fun _ => imp_iff_right hp
  · rw [finset_update_of_not_mem κ σ (notMem_singleton.2 hp)]
    simp [hp]

theorem chart_density_difference_bound {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    weighted_flat_value G w y (group_condition_finset_update κ N σ) ≤ weighted_flat_value G w y κ + (compact_chart_density_gluing y (N ∪ S) - compact_chart_density_gluing y S) * lie_100 σ := by
  induction N using Finset.induction_on with
  | empty => simp [setoid_update_empty]
  | insert q N _ ih =>
    have step := insert_density_increment G w y (κ := group_condition_finset_update κ N σ) (σ := σ) (hS.mono (subset_union_right (s₁ := N)))
      (fun u hu => (mem_union.1 hu).elim (fun hN => by simp [group_condition_finset_update, hN]) fun hu => (setoid_update_le ..).trans (h u hu)) q
    rw [setoid_update_insert, insert_union]
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def invariant_setoid_1 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def invariant_setoid (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem invariant_setoid_top : invariant_setoid_1 Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] in
theorem invariant_setoid_1.log_quadratic_bound {s s' : Setoid Ω} (h : invariant_setoid_1 Γ s) (h' : invariant_setoid_1 Γ s') : invariant_setoid_1 Γ (s ⊓ s') :=
  fun g x x' hx => ⟨h g x x' hx.1, h' g x x' hx.2⟩

omit [Fintype Ω] [Fintype P] in
theorem invariant_setoid_1.group_condition_finset_update (h : ∀ p, invariant_setoid_1 Γ (κ p)) (hσ : invariant_setoid_1 Γ σ) (N : Finset P) (p : P) : invariant_setoid_1 Γ (group_condition_finset_update κ N σ p) := by
  unfold FiniteSetFamilies.group_condition_finset_update
  split_ifs
  exacts [(h p).log_quadratic_bound hσ, h p]

omit [Fintype Ω] in
theorem invariant_setoid.mono {s s' : Setoid Ω} (h : invariant_setoid Γ s) (hs : s ≤ s') : invariant_setoid Γ s' :=
  fun x x' => (h x x').imp fun _ hg => hs hg

@[reducible] def invariant_setoid_1.induced_subobject_action {s : Setoid Ω} (h : invariant_setoid_1 Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def invariant_setoid_1.exists_perm_iff_constant_on_classes {s : Setoid Ω} (h : invariant_setoid_1 Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.induced_subobject_action
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem invariant_setoid_1.quotient_action_mk {s : Setoid Ω} (h : invariant_setoid_1 Γ s) (g : Γ) (x : Ω) :
    h.exists_perm_iff_constant_on_classes g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem invariant_weight_separation (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, invariant_setoid_1 Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : invariant_setoid_1 Γ σ) (hσ' : invariant_setoid Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (q : P) :
    weighted_flat_value G w y κ + (compact_chart_density_gluing y (insert q S) - compact_chart_density_gluing y S) * lie_100 σ ≤ weighted_flat_value G w y (group_condition_finset_update κ {q} σ) := by
  classical
  let := hσ.induced_subobject_action
  have : MulAction.IsPretransitive Γ (Quotient σ) := ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
    (hσ' x x').imp fun _ hg => Quotient.sound hg⟩
  have key := invariant_nonzero_tensor G (I := Quotient σ) (fun p => (hκ p).exists_perm_iff_constant_on_classes) (valuation_transfer_of_weights w fun p => Quotient.mk (κ p))
    (pushforward_ne_zero_of_separating h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g z => ?_) S (fun p hp z a => ?_)
    hu (fun _ a => Quotient.mk σ a.out) (fun g a => ?_) y q
  · rw [half_support_integral_eq_density, half_support_integral_eq_density, ← Nat.card_eq_fintype_card] at key
    refine key.trans (G.exists_residue_specialization (weight_transfer_of_fiber_sum w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
      z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' hx hz => ?_) fun z => ?_) y)
    · have hx' := Quotient.exact hx
      refine ⟨hz.1.trans (Quotient.sound (setoid_update_le κ {q} σ p hx')), fun hp => (hz.2 hp).trans (Quotient.sound ?_)⟩
      have hle : group_condition_finset_update κ {q} σ p ≤ σ := by simp [group_condition_finset_update, hp]
      exact hle hx'
    · rw [quotient_weight_transfer_eq_sum w (singleton_nonempty u) (by simpa using h)]
      exact sum_congr rfl fun x _ => ite_congr_of_iff Iff.rfl
  · rw [valuation_transfer_of_weights, valuation_transfer_of_weights, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulAction.toPerm_apply, hw]
    exact ite_congr_of_iff (forall_congr' fun p => by rw [← (hκ p).quotient_action_mk, Equiv.apply_eq_iff_eq])
  · congr 1
    refine Function.update_eq_self_iff.2 (Quotient.inductionOn₂ a (z p) fun x x' => Quotient.sound ?_)
    rw [hS p hp]
    trivial
  · induction a using Quotient.inductionOn
    rw [(hκ u).quotient_action_mk, quotient_mk_out_of_le h, quotient_mk_out_of_le h]
    rfl

theorem invariant_weight_update_bound (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, invariant_setoid_1 Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : invariant_setoid_1 Γ σ) (hσ' : invariant_setoid Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (N : Finset P) :
    weighted_flat_value G w y κ + (compact_chart_density_gluing y (N ∪ S) - compact_chart_density_gluing y S) * lie_100 σ ≤ weighted_flat_value G w y (group_condition_finset_update κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [setoid_update_empty]
  | insert q N _ ih =>
    have step := invariant_weight_separation G y (κ := group_condition_finset_update κ N σ) hw h0 (invariant_setoid_1.group_condition_finset_update hκ hσ N)
      (fun x x' hx => hsep x x' fun p => setoid_update_le κ N σ p (hx p)) hσ hσ' (S := N ∪ S)
      (fun p hp => by rw [mem_union, not_or] at hp; simp [group_condition_finset_update, hp.1, hS p hp.2])
      (mem_union_right _ hu) ((setoid_update_le ..).trans h) q
    rw [setoid_update_insert, insert_union]
    linarith

end Ari_102.FiniteConfigurations.FiniteSetFamilies
