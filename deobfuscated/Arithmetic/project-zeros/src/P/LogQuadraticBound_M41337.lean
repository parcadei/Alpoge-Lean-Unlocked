module

public import P.CompactChartDensityGluing_M95204

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ)
  (y : P → double_block_equiv) {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem quotient_mk_out_of_le {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out x))

open Classical in
private theorem quotient_weight_transfer_eq_sum {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    marked_coordinate_weight S q (fun _ a => Quotient.mk σ a.out) (valuation_transfer_of_weights w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x)
        then w x else 0 := by
  obtain ⟨o, ho⟩ := hS
  simp only [marked_coordinate_weight, valuation_transfer_of_weights]
  split_ifs with hA
  · refine sum_congr rfl fun x _ => ite_congr_of_iff ⟨fun hx p => ⟨hx p, fun hp => ?_⟩, fun hx p => (hx p).1⟩
    subst hp
    rw [← hA o ho, hx o, quotient_mk_out_of_le (h o ho)]
  · refine (sum_eq_zero fun x _ => ite_eq_right fun hx => hA fun u hu => ?_).symm
    rw [(hx u).1, quotient_mk_out_of_le (h u hu), (hx q).2 rfl]

omit [Fintype P] in
theorem density_eq_of_nonempty {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = compact_chart_density_gluing y S := by
  haveI := hS.to_subtype
  exact (G.eval_eq_half_support_integral _).trans (half_support_integral_eq_density y S)

omit [Fintype Ω] [Fintype P] in
private theorem finset_update_le {N : Finset P} {u : P} (h : u ∉ N → κ u ≤ σ) :
    group_condition_finset_update κ N σ u ≤ σ := by
  by_cases hN : u ∈ N
  · rw [setoid_update_of_mem κ σ hN]; exact inf_le_right
  · rw [finset_update_of_not_mem κ σ hN]; exact h hN

private theorem insert_density_increment {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    weighted_flat_value G w y (group_condition_finset_update κ {q} σ) ≤ weighted_flat_value G w y κ + (compact_chart_density_gluing y (insert q S) - compact_chart_density_gluing y S) * lie_100 σ := by
  classical
  have key := MonotoneTensorFunctional.tensor_value_of_common_color G.toMonotoneTensorFunctional (valuation_transfer_of_weights w fun p => Quotient.mk (κ p)) y S hS
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun x hx u hu v wed_100 => by
      obtain ⟨x₀, hx₀⟩ := exists_preimage_of_transfer_ne_zero hx
      simp only [hx₀, quotient_mk_out_of_le (h u hu), quotient_mk_out_of_le (h v wed_100)]) q
  rw [density_eq_of_nonempty G y (insert_nonempty q S), density_eq_of_nonempty G y hS, Fintype.card_eq_nat_card] at key
  refine (G.exists_residue_specialization (BasedComparisonFamily.sub' (fun p a => (Quotient.mk (κ p) a.out, Quotient.mk σ a.out))
    fun z => ?_) y).trans key
  refine Eq.trans ?_ (quotient_weight_transfer_eq_sum w hS h q _).symm
  refine sum_congr rfl fun x _ => ite_congr_of_iff (forall_congr' fun p => ?_)
  rw [Quotient.eq_mk_iff_out, Quotient.eq, Quotient.eq]
  generalize (z p).out = a
  by_cases hp : p = q
  · subst hp
    rw [setoid_update_of_mem κ σ (mem_singleton_self p)]
    exact Setoid.inf_iff_and.trans (by simp)
  · rw [finset_update_of_not_mem κ σ (by simpa using hp)]
    exact (and_iff_left fun hq => (hp hq).elim).symm

theorem chart_density_difference_bound {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    weighted_flat_value G w y (group_condition_finset_update κ N σ) ≤ weighted_flat_value G w y κ + (compact_chart_density_gluing y (N ∪ S) - compact_chart_density_gluing y S) * lie_100 σ := by
  induction N using Finset.induction_on with
  | empty => simp [setoid_update_empty]
  | insert q N hq ih =>
    have step := insert_density_increment G w y (κ := group_condition_finset_update κ N σ) (hS.mono subset_union_right)
      (fun u hu => finset_update_le fun hN => h u ((mem_union.1 hu).resolve_left hN)) q
    rw [← setoid_update_insert, ← insert_union] at step
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def invariant_setoid_1 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def invariant_setoid (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem invariant_setoid_top : invariant_setoid_1 Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] [Fintype P] in
theorem invariant_setoid_1.group_condition_finset_update (h : ∀ p, invariant_setoid_1 Γ (κ p)) (hσ : invariant_setoid_1 Γ σ) (N : Finset P) (p : P) :
    invariant_setoid_1 Γ (group_condition_finset_update κ N σ p) := by
  unfold FiniteSetFamilies.group_condition_finset_update
  split_ifs
  · exact fun g x x' hx => Setoid.inf_iff_and.2
      ⟨h p g x x' (Setoid.inf_iff_and.1 hx).1, hσ g x x' (Setoid.inf_iff_and.1 hx).2⟩
  · exact h p

omit [Fintype Ω] in
theorem invariant_setoid.mono {s s' : Setoid Ω} (h : invariant_setoid Γ s) (hs : s ≤ s') : invariant_setoid Γ s' :=
  fun x x' => let ⟨g, hg⟩ := h x x'; ⟨g, hs hg⟩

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

private theorem invariant_weight_separation (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, invariant_setoid_1 Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : invariant_setoid_1 Γ σ)
    (hσ' : invariant_setoid Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (q : P) :
    weighted_flat_value G w y κ + (compact_chart_density_gluing y (insert q S) - compact_chart_density_gluing y S) * lie_100 σ ≤ weighted_flat_value G w y (group_condition_finset_update κ {q} σ) := by
  classical
  letI := hσ.induced_subobject_action
  haveI : MulAction.IsPretransitive Γ (Quotient σ) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
      let ⟨g, hg⟩ := hσ' x x'; ⟨g, Quotient.sound hg⟩⟩
  have hg := invariant_nonzero_tensor G (fun p => (hκ p).exists_perm_iff_constant_on_classes) (valuation_transfer_of_weights w fun p => Quotient.mk (κ p))
    (pushforward_ne_zero_of_separating h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g x => by
    unfold valuation_transfer_of_weights
    rw [← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x' _ => ?_
    simp only [MulAction.toPerm_apply, hw, ← invariant_setoid_1.quotient_action_mk (hκ _), EmbeddingLike.apply_eq_iff_eq]
    exact ite_congr_of_iff Iff.rfl) S (fun v wed_100 x a => by
    rw [Function.update_eq_self_iff.2 (Quotient.inductionOn₂ (motive := (· = ·)) a (x v) fun b c =>
      Quotient.sound (Setoid.eq_top_iff.1 (hS v wed_100) b c))]) hu
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun g x => Quotient.inductionOn x fun b =>
      (quotient_mk_out_of_le h (g • b)).trans (congrArg (g • ·) (quotient_mk_out_of_le h b)).symm) y q
  rw [half_support_integral_eq_density, half_support_integral_eq_density, Fintype.card_eq_nat_card] at hg
  refine hg.trans (G.exists_residue_specialization (weight_transfer_of_fiber_sum w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
    z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' e hz => ?_)
    fun z => (quotient_weight_transfer_eq_sum w (singleton_nonempty u)
      (fun v wed_100 => by rw [mem_singleton.1 wed_100]; exact h) q z).trans
        (sum_congr rfl fun _ _ => ite_congr_of_iff Iff.rfl)) y)
  have hl := Quotient.exact e
  refine ⟨hz.1.trans (Quotient.sound (setoid_update_le κ {q} σ p hl)), fun hp => (hz.2 hp).trans ?_⟩
  rw [setoid_update_of_mem κ σ (mem_singleton.2 hp)] at hl
  exact Quotient.sound (Setoid.inf_iff_and.1 hl).2

theorem invariant_weight_update_bound (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, invariant_setoid_1 Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : invariant_setoid_1 Γ σ)
    (hσ' : invariant_setoid Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (N : Finset P) :
    weighted_flat_value G w y κ + (compact_chart_density_gluing y (N ∪ S) - compact_chart_density_gluing y S) * lie_100 σ ≤ weighted_flat_value G w y (group_condition_finset_update κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [setoid_update_empty]
  | insert q N hq ih =>
    have step := invariant_weight_separation G y hw h0 (invariant_setoid_1.group_condition_finset_update hκ hσ N) (fun x x' hx =>
      hsep x x' fun p => setoid_update_le κ N σ p (hx p)) hσ hσ' (S := N ∪ S) (fun p hp => by
        rw [mem_union, not_or] at hp; rw [finset_update_of_not_mem κ σ hp.1, hS p hp.2])
      (mem_union_right N hu) (finset_update_le fun _ => h) q
    rw [← setoid_update_insert, ← insert_union] at step
    linarith

end Ari_102.FiniteConfigurations.FiniteSetFamilies
