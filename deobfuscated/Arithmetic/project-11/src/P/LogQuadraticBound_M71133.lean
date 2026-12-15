module

public import P.ExistsSamePowerClassesGenerated_M52006

@[expose] public section

open Filter Topology MeasureTheory
noncomputable section
namespace Ari_102.MeasureIdeals
variable {L : Type*} [CompleteValuedLattice L] {K : Sublattice L}

structure CentralComplementPair (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

theorem split_iff_valuation_additive {S e e' : L} (h : Disjoint e e') : S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  have add := Con_101.sym_101 (S ⊓ e) (S ⊓ e')
  rw [(h.mono inf_le_right inf_le_right).eq_bot, CompleteValuedLattice.val_bot, add_zero] at add
  rw [← add]
  exact ⟨congrArg val, fun e => (Con_101.eq_of_le_of_val_ge (sup_le inf_le_left inf_le_left) e.le).symm⟩

namespace CentralComplementPair
variable {e e' f f' : L}

theorem symm (h : CentralComplementPair K e e') : CentralComplementPair K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : CentralComplementPair K ⊤ ⊥ := ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem le_central_complement_of_disjoint (h : CentralComplementPair K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' := by
  rw [h.cut S hS, d.eq_bot, bot_sup_eq]
  exact inf_le_right

theorem central_complement_unique (h : CentralComplementPair K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine Con_101.eq_of_le_of_val_ge (h.le_central_complement_of_disjoint hf c.disjoint.symm) ?_
  have h₁ := Con_101.sym_101 e f
  have h₂ := Con_101.sym_101 e e'
  rw [c.sup_eq_top, c.inf_eq_bot] at h₁
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot] at h₂
  linarith

theorem dist_le_of_approximates_linear (h : CentralComplementPair K e e') (g : CentralComplementPair K f f') (le : e ≤ f) : f' ≤ e' :=
  h.le_central_complement_of_disjoint g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem join_inf_central_eq_join (h : CentralComplementPair K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) : (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  have split : S ⊔ T = (S ⊓ e ⊔ T ⊓ e) ⊔ (S ⊓ e' ⊔ T ⊓ e') := by
    rw [sup_sup_sup_comm, ← h.cut S hS, ← h.cut T hT]
  rw [split, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem log_quadratic_bound (h : CentralComplementPair K e e') (g : CentralComplementPair K f f') : CentralComplementPair K (e ⊓ f) (e' ⊔ f') := by
  have part : (e' ⊔ f') ⊓ e = f' ⊓ e := by
    rw [h.join_inf_central_eq_join h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq]
  have cut : ∀ S ∈ K, S = S ⊓ (e ⊓ f) ⊔ S ⊓ (e' ⊔ f') := fun S hS => by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = (S ⊓ e ⊓ f ⊔ S ⊓ e ⊓ f') ⊔ S ⊓ e' := by rw [← g.cut _ (K.inf_mem hS h.mem), ← h.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
        (le_sup_of_le_right (inf_le_inf_left S le_sup_left))
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem', .of_eq ?_ ?_, cut⟩
  · rw [inf_comm, ← inf_assoc, part, inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · have top : ⊤ ∈ K := h.isCompl.sup_eq_top ▸ K.sup_mem h.mem h.mem'
    simpa only [top_inf_eq] using (cut ⊤ top).symm

theorem ana_100 (h : CentralComplementPair K e e') (g : CentralComplementPair K f f') : CentralComplementPair K (e ⊔ f) (e' ⊓ f') := (h.symm.log_quadratic_bound g.symm).symm

theorem central_complement_pair_monotone_limit (closed : Con_101.is_algebraic_of_mem_adjoin_1 (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, CentralComplementPair K (e n) (e' n))
    (mono : Monotone e) : CentralComplementPair K (⨆ n, e n) (⨅ n, e' n) := by
  have anti : Antitone e' := fun m n l => (h m).dist_le_of_approximates_linear (h n) (mono l)
  have compl : IsCompl (⨆ n, e n) (⨅ n, e' n) := by
    refine .of_eq ?_ ?_
    · rw [inf_comm, CompleteValuedLattice.inf_sup_of_directed mono.directed_le, iSup_eq_bot]
      exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le _ n)).eq_bot
    · rw [CompleteValuedLattice.sup_iinf_directed anti.directed_ge, iInf_eq_top]
      exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup _ n)).eq_top
  refine ⟨closed fun ε hε => ?_, closed fun ε hε => ?_, compl, fun S hS => (split_iff_valuation_additive compl.disjoint).2 ?_⟩
  · obtain ⟨n, hn⟩ := ((CompleteValuedLattice.tendsto_val_isup_of_monotone mono).eventually_const_lt (sub_lt_self _ hε)).exists
    exact ⟨e n, (h n).mem, by rw [Con_101.controlled_product_with_indicator_comm, Con_101.relative_value_eq_sub_of_le (le_iSup e n)]; linarith⟩
  · obtain ⟨n, hn⟩ := ((CompleteValuedLattice.tendsto_val_iinf anti).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
    exact ⟨e' n, (h n).mem', by rw [Con_101.relative_value_eq_sub_of_le (iInf_le e' n)]; linarith⟩
  · have up := CompleteValuedLattice.tendsto_val_isup_of_monotone (a := fun n => S ⊓ e n) fun _ _ l => inf_le_inf_left S (mono l)
    have down := CompleteValuedLattice.tendsto_val_iinf (a := fun n => S ⊓ e' n) fun _ _ l => inf_le_inf_left S (anti l)
    rw [CompleteValuedLattice.inf_sup_of_directed mono.directed_le, inf_iInf]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (split_iff_valuation_additive (h n).isCompl.disjoint).1
      ((h n).cut S hS)) (up.add down)
end CentralComplementPair

def valuation_center (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', CentralComplementPair K e e'}
  supClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.ana_100 g⟩
  infClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.log_quadratic_bound g⟩

theorem iinf_mem_valuation_center (closed : Con_101.is_algebraic_of_mem_adjoin_1 (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ valuation_center K)
    (anti : Antitone e) : ⨅ n, e n ∈ valuation_center K := by
  choose e' he using h
  exact ⟨_, (CentralComplementPair.central_complement_pair_monotone_limit closed (fun n => (he n).symm) fun m n l => (he n).dist_le_of_approximates_linear (he m) (anti l)).symm⟩

theorem h_arg_1091.{u} {L : Type u} [CompleteValuedLattice L] {K : Sublattice L} (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (closed : Con_101.is_algebraic_of_mem_adjoin_1 (K : Set L) ⊆ K) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : Fin_102 Ω L),
      (∀ e ∈ valuation_center K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.filtration_pair_compatible_1 S := by
  let _ : BoundedOrder (valuation_center K) := Subtype.boundedOrder ⟨_, (CentralComplementPair.top hb ht).symm⟩ ⟨_, CentralComplementPair.top hb ht⟩
  let _ : DistribLattice (valuation_center K) := .ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    obtain ⟨_, hc⟩ := c.2
    change a.1 ⊓ (b.1 ⊔ c.1) ≤ a.1 ⊓ b.1 ⊔ a.1 ⊓ c.1
    rw [inf_comm, ha.join_inf_central_eq_join hb.mem hc.mem, inf_comm a.1, inf_comm a.1]
  have : ComplementedLattice (valuation_center K) := ⟨fun ⟨e, e', h⟩ => ⟨⟨e', e, h.symm⟩,
    .of_eq (Subtype.ext h.isCompl.inf_eq_bot) (Subtype.ext h.isCompl.sup_eq_top)⟩⟩
  let _ := DistribLattice.booleanAlgebraOfComplemented (valuation_center K)
  let ι : BoundedLatticeHom (valuation_center K) L := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, basic_eq, range⟩ := exists_cell_representation (ι := ι) Subtype.val_injective fun b mono => by
    choose e' he using fun n => (b n).2
    exact ⟨⟨_, _, CentralComplementPair.central_complement_pair_monotone_limit closed he mono⟩, rfl⟩
  refine ⟨_, _, C, fun e he => ⟨_, measurable_set_generated (⟨e, he⟩ : valuation_center K), basic_eq _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨e, e', he⟩, h₁⟩ := range E
  obtain ⟨⟨f, f', hf⟩, h₂⟩ := range Eᶜ
  have compl := C.cell_compl hE
  rw [h₁, h₂] at compl ⊢
  exact he.central_complement_unique hf.mem compl ▸ he.cut S hS

end Ari_102.MeasureIdeals
