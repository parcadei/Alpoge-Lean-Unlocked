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

private theorem val_sup_of_disjoint {a b : L} (h : Disjoint a b) : val (a ⊔ b) = val a + val b := by
  have := Con_101.sym_101 a b
  rwa [h.eq_bot, CompleteValuedLattice.val_bot, add_zero] at this

private theorem mem_of_tendsto_val (closed : Con_101.is_algebraic_of_mem_adjoin_1 (K : Set L) ⊆ K) {a : ℕ → L} {b : L}
    (ha : ∀ n, a n ∈ K) (hd : ∀ n, Con_101.is_term_conditional_prod b (a n) ≤ |val (a n) - val b|)
    (t : Tendsto (fun n => val (a n)) atTop (𝓝 (val b))) : b ∈ K :=
  closed fun ε hε =>
    let ⟨n, hn⟩ := Metric.tendsto_atTop.1 t ε hε
    ⟨a n, ha n, (hd n).trans_lt (hn n le_rfl)⟩

theorem split_iff_valuation_additive {S e e' : L} (h : Disjoint e e') :
    S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  rw [← val_sup_of_disjoint (h.mono inf_le_right inf_le_right)]
  exact ⟨fun h' => h' ▸ rfl, fun h' =>
    (Con_101.eq_of_le_of_val_ge (sup_le inf_le_left inf_le_left) h'.le).symm⟩

namespace CentralComplementPair
variable {e e' f f' : L}

theorem symm (h : CentralComplementPair K e e') : CentralComplementPair K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : CentralComplementPair K ⊤ ⊥ :=
  ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem le_central_complement_of_disjoint (h : CentralComplementPair K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' :=
  (h.cut S hS).le.trans (sup_le (d.eq_bot.trans_le bot_le) inf_le_right)

theorem central_complement_unique (h : CentralComplementPair K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine Con_101.eq_of_le_of_val_ge (h.le_central_complement_of_disjoint hf c.disjoint.symm) ?_
  have := congrArg val (c.sup_eq_top.trans h.isCompl.sup_eq_top.symm)
  rw [val_sup_of_disjoint c.disjoint, val_sup_of_disjoint h.isCompl.disjoint] at this
  linarith

theorem dist_le_of_approximates_linear (h : CentralComplementPair K e e') (g : CentralComplementPair K f f') (le : e ≤ f) : f' ≤ e' :=
  h.le_central_complement_of_disjoint g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem join_inf_central_eq_join (h : CentralComplementPair K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) :
    (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  conv_lhs => rw [h.cut S hS, h.cut T hT, sup_sup_sup_comm]
  rw [sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem log_quadratic_bound (h : CentralComplementPair K e e') (g : CentralComplementPair K f f') : CentralComplementPair K (e ⊓ f) (e' ⊔ f') := by
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem',
    ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩, fun S hS => ?_⟩
  · rw [inf_comm, ← inf_assoc, h.join_inf_central_eq_join h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq,
      inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · refine g.isCompl.sup_eq_top.ge.trans (sup_le ((h.cut f g.mem).le.trans ?_) ?_)
    · exact sup_le_sup (inf_comm f e).le (inf_le_right.trans le_sup_left)
    · exact le_sup_right.trans le_sup_right
  · refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = S ⊓ f ⊓ e ⊔ S ⊓ f ⊓ e' ⊔ S ⊓ f' := by
          rw [← h.cut _ (K.inf_mem hS g.mem), ← g.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup ((inf_assoc S f e).trans_le (inf_le_inf_left S (inf_comm f e).le))
          ((inf_le_inf_right e' inf_le_left).trans (inf_le_inf_left S le_sup_left)))
          (le_sup_of_le_right (inf_le_inf_left S le_sup_right))

theorem ana_100 (h : CentralComplementPair K e e') (g : CentralComplementPair K f f') : CentralComplementPair K (e ⊔ f) (e' ⊓ f') :=
  (h.symm.log_quadratic_bound g.symm).symm

theorem central_complement_pair_monotone_limit (closed : Con_101.is_algebraic_of_mem_adjoin_1 (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, CentralComplementPair K (e n) (e' n))
    (mono : Monotone e) : CentralComplementPair K (⨆ n, e n) (⨅ n, e' n) := by
  have anticommute : Antitone e' := fun m n hmn => (h m).dist_le_of_approximates_linear (h n) (mono hmn)
  have disjoint_span_image_1 : Disjoint (⨆ n, e n) (⨅ n, e' n) := by
    rw [disjoint_iff, inf_comm, CompleteValuedLattice.inf_sup_of_directed mono.directed_le, iSup_eq_bot]
    exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le e' n)).eq_bot
  refine ⟨mem_of_tendsto_val closed (fun n => (h n).mem) (fun n => ?_) (CompleteValuedLattice.tendsto_val_isup_of_monotone mono),
    mem_of_tendsto_val closed (fun n => (h n).mem') (fun n => ?_) (CompleteValuedLattice.tendsto_val_iinf anticommute),
    ⟨disjoint_span_image_1, ?_⟩, fun S hS => (split_iff_valuation_additive disjoint_span_image_1).2 <| tendsto_nhds_unique (l := atTop)
      (tendsto_const_nhds.congr fun n =>
        (split_iff_valuation_additive (h n).isCompl.disjoint).1 ((h n).cut S hS)) ?_⟩
  · rw [Con_101.controlled_product_with_indicator_comm, Con_101.relative_value_eq_sub_of_le (le_iSup e n), abs_sub_comm]
    exact le_abs_self _
  · rw [Con_101.relative_value_eq_sub_of_le (iInf_le e' n)]
    exact le_abs_self _
  · rw [codisjoint_iff, CompleteValuedLattice.sup_iinf_directed anticommute.directed_ge, iInf_eq_top]
    exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup e n)).eq_top
  · rw [CompleteValuedLattice.inf_sup_of_directed mono.directed_le, inf_iInf]
    exact (CompleteValuedLattice.tendsto_val_isup_of_monotone fun m n hmn => inf_le_inf_left S (mono hmn)).add
      (CompleteValuedLattice.tendsto_val_iinf fun m n hmn => inf_le_inf_left S (anticommute hmn))
end CentralComplementPair

def valuation_center (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', CentralComplementPair K e e'}
  supClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.ana_100 hb⟩
  infClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.log_quadratic_bound hb⟩

theorem iinf_mem_valuation_center (closed : Con_101.is_algebraic_of_mem_adjoin_1 (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ valuation_center K)
    (anti : Antitone e) : ⨅ n, e n ∈ valuation_center K := by
  choose c hc using h
  exact ⟨_, (CentralComplementPair.central_complement_pair_monotone_limit closed (fun n => (hc n).symm)
    fun m n hmn => (hc n).dist_le_of_approximates_linear (hc m) (anti hmn)).symm⟩

theorem h_arg_1091.{u} {L : Type u} [CompleteValuedLattice L] {K : Sublattice L} (hb : ⊥ ∈ K)
    (ht : ⊤ ∈ K) (closed : Con_101.is_algebraic_of_mem_adjoin_1 (K : Set L) ⊆ K) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : Fin_102 Ω L),
      (∀ e ∈ valuation_center K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.filtration_pair_compatible_1 S := by
  let _ : BoundedOrder (valuation_center K) :=
    Subtype.boundedOrder ⟨⊤, (CentralComplementPair.top hb ht).symm⟩ ⟨⊥, CentralComplementPair.top hb ht⟩
  let _ : DistribLattice (valuation_center K) := DistribLattice.ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    exact ((inf_comm (a : L) _).trans (ha.join_inf_central_eq_join b.2.choose_spec.mem c.2.choose_spec.mem)).trans_le
      (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)
  let _ : ComplementedLattice (valuation_center K) := ⟨fun a => by
    obtain ⟨a', ha⟩ := a.2
    exact ⟨⟨a', a, ha.symm⟩, IsCompl.of_eq (Subtype.ext ha.isCompl.inf_eq_bot)
      (Subtype.ext ha.isCompl.sup_eq_top)⟩⟩
  let _ : BooleanAlgebra (valuation_center K) := DistribLattice.booleanAlgebraOfComplemented _
  let ι : BoundedLatticeHom (valuation_center K) L :=
    { toFun := Subtype.val, map_sup' := fun _ _ => rfl, map_inf' := fun _ _ => rfl,
      map_top' := rfl, map_bot' := rfl }
  obtain ⟨C, integral_finset, finite_group_eq⟩ := exists_cell_representation (ι := ι) Subtype.val_injective fun b hmono => by
    choose c hc using fun n => (b n).2
    exact ⟨⟨_, _, CentralComplementPair.central_complement_pair_monotone_limit closed hc fun m n hmn => hmono hmn⟩, rfl⟩
  refine ⟨boolean_measure_space (valuation_center K), inferInstance, C,
    fun e he => ⟨exists_same_power_classes_generated (⟨e, he⟩ : valuation_center K), measurable_set_generated _, integral_finset _⟩, fun S hS E hE => ?_⟩
  obtain ⟨b, hb1⟩ := finite_group_eq E
  obtain ⟨blm_100, hb2⟩ := finite_group_eq Eᶜ
  obtain ⟨b', center_eq_comap_1⟩ := b.2
  have hc := C.cell_compl hE
  rw [hb1] at hc ⊢
  rw [center_eq_comap_1.central_complement_unique (hb2 ▸ blm_100.2.choose_spec.mem) hc]
  exact center_eq_comap_1.cut S hS

end Ari_102.MeasureIdeals
