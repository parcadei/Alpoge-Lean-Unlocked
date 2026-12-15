module

public import P.NormKroneckerEqMul_M25147

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Ari_102.MeasureIdeals
variable {B : Type*} [BooleanAlgebra B]

def boolean_measure_space (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def exists_same_power_classes_generated (b : B) : Set (boolean_measure_space B) := {I | b ∉ I.1}

theorem generated_set_top : exists_same_power_classes_generated (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem power_classes_bottom : exists_same_power_classes_generated (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem boolean_representation_mono {a b : B} (h : a ≤ b) : exists_same_power_classes_generated a ⊆ exists_same_power_classes_generated b := fun I ha hb => ha (I.1.lower h hb)

theorem power_classes_union (a b : B) : exists_same_power_classes_generated (a ⊔ b) = exists_same_power_classes_generated a ∪ exists_same_power_classes_generated b := by
  ext I
  simp only [exists_same_power_classes_generated, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem power_classes_inf (a b : B) : exists_same_power_classes_generated (a ⊓ b) = exists_same_power_classes_generated a ∩ exists_same_power_classes_generated b :=
  (subset_inter (boolean_representation_mono inf_le_left) (boolean_representation_mono inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2

theorem ideal_set_compl (a : B) : exists_same_power_classes_generated aᶜ = (exists_same_power_classes_generated a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (power_classes_inf _ _).symm.trans (by rw [inf_compl_eq_bot, power_classes_bottom, bot_eq_empty])
  · exact (power_classes_union _ _).symm.trans (by rw [sup_compl_eq_top, generated_set_top, top_eq_univ])

theorem boolean_representation_sdiff (a b : B) : exists_same_power_classes_generated (a \ b) = exists_same_power_classes_generated a \ exists_same_power_classes_generated b := by
  rw [_root_.sdiff_eq, power_classes_inf, ideal_set_compl, Set.sdiff_eq]

theorem exists_mem_antitone_ideal_sets {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) : ∃ I, ∀ n, I ∈ exists_same_power_classes_generated (b n) := by
  let I₀ : Order.Ideal B :=
    { carrier := {c | ∃ n, c ≤ (b n)ᶜ}
      lower' := fun _ _ h ⟨n, hn⟩ => ⟨n, h.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := fun c ⟨m, hm⟩ d ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have proper : I₀.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun ⟨n, hn⟩ =>
    ne n (compl_eq_top.1 (top_le_iff.1 hn))
  obtain ⟨I, hI, max⟩ := proper.exists_le_maximal
  refine ⟨⟨I, max.isPrime⟩, fun n hn => max.toIsProper.top_notMem ?_⟩
  rw [← sup_compl_eq_top (x := b n)]
  exact Order.Ideal.sup_mem hn (hI ⟨n, le_rfl⟩)

theorem eq_bot_of_ideal_set_empty {b : B} (h : exists_same_power_classes_generated b = ∅) : b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := exists_mem_antitone_ideal_sets (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)

theorem le_of_boolean_representation_subset {a b : B} (h : exists_same_power_classes_generated a ⊆ exists_same_power_classes_generated b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (eq_bot_of_ideal_set_empty (by rw [boolean_representation_sdiff, Set.sdiff_eq_empty.2 h]))

theorem boolean_representation_injective : Function.Injective (exists_same_power_classes_generated : B → Set (boolean_measure_space B)) :=
  fun _ _ h => (le_of_boolean_representation_subset h.le).antisymm (le_of_boolean_representation_subset h.ge)

theorem is_set_ring_boolean_range : IsSetRing (range (exists_same_power_classes_generated : B → Set (boolean_measure_space B))) where
  empty_mem := ⟨⊥, power_classes_bottom⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, power_classes_union a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, boolean_representation_sdiff a b⟩

instance : MeasurableSpace (boolean_measure_space B) := .generateFrom (range exists_same_power_classes_generated)

theorem measurable_set_generated (b : B) : MeasurableSet (exists_same_power_classes_generated b) := .basic _ ⟨b, rfl⟩

theorem exists_measure_with_prescribed_moment (v : B → ℝ≥0∞) (bot : v ⊥ = 0) (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (boolean_measure_space B), ∀ b, ν (exists_same_power_classes_generated b) = v b := by
  have inv : ∀ b : B, Function.invFun exists_same_power_classes_generated (exists_same_power_classes_generated b) = b := Function.leftInverse_invFun boolean_representation_injective
  let m : AddContent ℝ≥0∞ (range (exists_same_power_classes_generated : B → Set (boolean_measure_space B))) :=
    is_set_ring_boolean_range.addContent_of_union (fun s => v (Function.invFun exists_same_power_classes_generated s))
      (by rw [← power_classes_bottom, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← power_classes_union, inv, inv, inv]
        exact add a b (disjoint_iff.2 (eq_bot_of_ideal_set_empty (by rw [power_classes_inf, h.inter_eq]))))
  have hm : ∀ b, m (exists_same_power_classes_generated b) = v b := fun b => congrArg v (inv b)
  have sub : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum is_set_ring_boolean_range fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero is_set_ring_boolean_range m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl : s = fun n => exists_same_power_classes_generated (b n) := funext fun n => (hb n).symm
      have anticommute : Antitone b := fun i j h => le_of_boolean_representation_subset (anti h)
      obtain ⟨n, hn⟩ : ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := exists_mem_antitone_ideal_sets anticommute ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((anticommute hk).trans_eq hn), bot]
  exact ⟨m.measure is_set_ring_boolean_range.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq is_set_ring_boolean_range.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩

section Cells
variable {L : Type*} [CompleteValuedLattice L] (ι : BoundedLatticeHom B L)

theorem exists_finite_representing_measure : ∃ ν : Measure (boolean_measure_space B), IsFiniteMeasure ν ∧ ∀ b, ν.real (exists_same_power_classes_generated b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := exists_measure_with_prescribed_moment (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, CompleteValuedLattice.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := Con_101.sym_101 (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, CompleteValuedLattice.val_bot,
        add_zero] at e
      rw [← ENNReal.ofReal_add (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _) (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← generated_set_top, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _)]

variable {ι} (inj : Function.Injective ι) {ν : Measure (boolean_measure_space B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (exists_same_power_classes_generated b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem eq_of_representations_ae_eq {a b : B} (h : exists_same_power_classes_generated a =ᵐ[ν] exists_same_power_classes_generated b) : a = b := by
  have le : ∀ {a b : B}, exists_same_power_classes_generated a ≤ᵐ[ν] exists_same_power_classes_generated b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((CompleteValuedLattice.eq_bot_of_val_nonpos_1 ?_).trans ι.map_bot'.symm))
    rw [← hν, boolean_representation_sdiff, Measure.real, ae_le_set.1 h, ENNReal.toReal_zero]
  exact (le h.le).antisymm (le h.symm.le)

theorem measurable_set_ae_representable (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E : Set (boolean_measure_space B)}
    (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] exists_same_power_classes_generated b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [power_classes_bottom]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [ideal_set_compl]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono : Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le : ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union : ⋃ n, exists_same_power_classes_generated (b n) = ⋃ n, exists_same_power_classes_generated (partialSups b n) := by
      refine (iUnion_mono fun n => boolean_representation_mono (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => exists_same_power_classes_generated (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, power_classes_union]
        exact union_subset ih (subset_iUnion (fun n => exists_same_power_classes_generated (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => exists_same_power_classes_generated (partialSups b n)) fun _ _ h => boolean_representation_mono (mono h))
    have lim' := CompleteValuedLattice.tendsto_val_isup_of_monotone (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => boolean_representation_mono (le n)) ?_
      (MeasurableSet.iUnion fun n => measurable_set_generated _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le

omit hν in
theorem exists_cell_representation (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : Fin_102 (boolean_measure_space B) L, (∀ b, C.cell (exists_same_power_classes_generated b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := exists_finite_representing_measure ι
  have rep : ∀ E : Set (boolean_measure_space B), ∃ b, MeasurableSet E → E =ᵐ[ν] exists_same_power_classes_generated b := fun E => by
    by_cases hE : MeasurableSet E
    · exact (measurable_set_ae_representable inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq : ∀ {E : Set (boolean_measure_space B)} {b : B}, MeasurableSet E → E =ᵐ[ν] exists_same_power_classes_generated b → r E = b := fun hE h =>
    eq_of_representations_ae_eq inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (measurable_set_generated b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · exact (congrArg ι (uniq .univ generated_set_top.symm.eventuallyEq)).trans ι.map_top'
  · rw [uniq (hE.inter hF) (power_classes_inf (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (power_classes_union (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells

end Ari_102.MeasureIdeals
