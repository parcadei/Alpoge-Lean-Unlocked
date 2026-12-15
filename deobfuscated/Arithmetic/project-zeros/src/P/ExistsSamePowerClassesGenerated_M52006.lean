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

private theorem basic_open_iff_eval_ne_zero {b : B} {I : boolean_measure_space B} : I ∈ exists_same_power_classes_generated b ↔ b ∉ I.1 := Iff.rfl

attribute [local simp] basic_open_iff_eval_ne_zero

theorem generated_set_top : exists_same_power_classes_generated (⊤ : B) = univ :=
  eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem power_classes_bottom : exists_same_power_classes_generated (⊥ : B) = ∅ :=
  eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem boolean_representation_mono {a b : B} (h : a ≤ b) : exists_same_power_classes_generated a ⊆ exists_same_power_classes_generated b :=
  fun I ha hb => ha (I.1.lower h hb)

theorem power_classes_union (a b : B) : exists_same_power_classes_generated (a ⊔ b) = exists_same_power_classes_generated a ∪ exists_same_power_classes_generated b := by
  ext; simp [imp_iff_not_or]

theorem power_classes_inf (a b : B) : exists_same_power_classes_generated (a ⊓ b) = exists_same_power_classes_generated a ∩ exists_same_power_classes_generated b :=
  Set.ext fun I => (not_congr ⟨I.2.mem_or_mem, fun h => h.elim (I.1.lower inf_le_left)
    (I.1.lower inf_le_right)⟩).trans not_or

theorem ideal_set_compl (a : B) : exists_same_power_classes_generated aᶜ = (exists_same_power_classes_generated a)ᶜ :=
  Set.ext fun I => ⟨fun h ha => ha (I.2.mem_or_compl_mem.resolve_right h),
    fun h hc => h (I.2.toIsProper.notMem_of_compl_mem hc)⟩

theorem boolean_representation_sdiff (a b : B) : exists_same_power_classes_generated (a \ b) = exists_same_power_classes_generated a \ exists_same_power_classes_generated b := by
  rw [_root_.sdiff_eq (x := a), power_classes_inf, ideal_set_compl, Set.sdiff_eq]

theorem exists_mem_antitone_ideal_sets {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) :
    ∃ I, ∀ n, I ∈ exists_same_power_classes_generated (b n) := by
  have blo_104 : Order.IsIdeal {x : B | ∃ n, x ≤ (b n)ᶜ} :=
    { IsLowerSet := fun x y hyx ⟨n, hn⟩ => ⟨n, hyx.trans hn⟩
      Nonempty := ⟨⊥, 0, bot_le⟩
      Directed := fun x ⟨m, hm⟩ y ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))),
        hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have hd : Disjoint (Order.PFilter.principal (⊤ : B) : Set B) (blo_104.toIdeal : Set B) :=
    Set.disjoint_left.2 fun x hx ⟨n, hn⟩ =>
      ne n (compl_eq_top.1 (top_le_iff.1 ((show ⊤ ≤ x from hx).trans hn)))
  obtain ⟨J, h_prime_5, hle, -⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  exact ⟨⟨J, h_prime_5⟩, fun n => h_prime_5.toIsProper.notMem_of_compl_mem
    (hle ((Order.Ideal.mem_toIdeal blo_104).2 ⟨n, le_rfl⟩))⟩

theorem eq_bot_of_ideal_set_empty {b : B} (h : exists_same_power_classes_generated b = ∅) : b = ⊥ := by
  by_contra hb
  obtain ⟨I, hI⟩ := exists_mem_antitone_ideal_sets (b := fun _ => b) antitone_const fun _ => hb
  exact h.subset (hI 0)

theorem le_of_boolean_representation_subset {a b : B} (h : exists_same_power_classes_generated a ⊆ exists_same_power_classes_generated b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (eq_bot_of_ideal_set_empty (by rw [boolean_representation_sdiff, sdiff_eq_empty.2 h]))

theorem boolean_representation_injective : Function.Injective (exists_same_power_classes_generated : B → Set (boolean_measure_space B)) :=
  fun _ _ h => le_antisymm (le_of_boolean_representation_subset h.subset) (le_of_boolean_representation_subset h.symm.subset)

theorem is_set_ring_boolean_range : IsSetRing (range (exists_same_power_classes_generated : B → Set (boolean_measure_space B))) where
  empty_mem := ⟨⊥, power_classes_bottom⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⊔ b, power_classes_union a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a \ b, boolean_representation_sdiff a b⟩

instance : MeasurableSpace (boolean_measure_space B) := .generateFrom (range exists_same_power_classes_generated)

theorem measurable_set_generated (b : B) : MeasurableSet (exists_same_power_classes_generated b) :=
  MeasurableSpace.measurableSet_generateFrom ⟨b, rfl⟩

theorem exists_measure_with_prescribed_moment (v : B → ℝ≥0∞) (bot : v ⊥ = 0)
    (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (boolean_measure_space B), ∀ b, ν (exists_same_power_classes_generated b) = v b := by
  have hC := is_set_ring_boolean_range (B := B)
  let m := Function.extend exists_same_power_classes_generated v 0
  have hm : ∀ b, m (exists_same_power_classes_generated b) = v b := boolean_representation_injective.extend_apply v 0
  have log_height_add_le_of_finrank_le : ∀ {s t : Set (boolean_measure_space B)}, s ∈ range exists_same_power_classes_generated → t ∈ range exists_same_power_classes_generated → Disjoint s t →
      m (s ∪ t) = m s + m t := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hd
    rw [← power_classes_union, hm, hm, hm,
      add a b (disjoint_iff.2 (eq_bot_of_ideal_set_empty ((power_classes_inf a b).trans hd.inter_eq)))]
  let μ := hC.addContent_of_union m (by rw [← power_classes_bottom (B := B), hm, bot]) log_height_add_le_of_finrank_le
  have hμ : ∀ b, μ (exists_same_power_classes_generated b) = v b := fun b => hm b
  have hσ : μ.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC fun f hf hU hd =>
      addContent_iUnion_eq_sum_of_tendsto_zero hC μ ?_ ?_ hf hU hd
    · rintro _ ⟨b, rfl⟩
      exact (hμ b).trans_ne (fin b)
    · intro s hs anti hempty
      choose c hc using hs
      have hanti : Antitone c := fun i j hij => le_of_boolean_representation_subset (hc j ▸ hc i ▸ anti hij)
      obtain ⟨n, hn⟩ : ∃ n, c n = ⊥ := by
        by_contra! eva_108
        obtain ⟨I, hI⟩ := exists_mem_antitone_ideal_sets hanti eva_108
        exact hempty.subset (mem_iInter.2 fun n => hc n ▸ hI n)
      refine tendsto_atTop_of_eventually_const (i₀ := n) fun k hk => ?_
      rw [← hc k, hμ, le_bot_iff.1 ((hanti hk).trans hn.le), bot]
  exact ⟨μ.measure hC.isSetSemiring le_rfl hσ,
    fun b => (μ.measure_eq hC.isSetSemiring rfl hσ ⟨b, rfl⟩).trans (hμ b)⟩

section Cells
variable {L : Type*} [CompleteValuedLattice L] (ι : BoundedLatticeHom B L)

theorem exists_finite_representing_measure :
    ∃ ν : Measure (boolean_measure_space B), IsFiniteMeasure ν ∧ ∀ b, ν.real (exists_same_power_classes_generated b) = val (ι b) := by
  have wed_100 : ∀ b, 0 ≤ val (ι b) := fun b => CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _
  have log_height_add_le_of_finrank_le : ∀ a b, Disjoint a b → ENNReal.ofReal (val (ι (a ⊔ b))) =
      ENNReal.ofReal (val (ι a)) + ENNReal.ofReal (val (ι b)) := fun a b hab => by
    rw [SupHomClass.map_sup, ← ENNReal.ofReal_add (wed_100 a) (wed_100 b), ← Con_101.sym_101 (ι a) (ι b),
      ← InfHomClass.map_inf, disjoint_iff.1 hab, BotHomClass.map_bot, CompleteValuedLattice.val_bot, add_zero]
  obtain ⟨ν, hν⟩ := exists_measure_with_prescribed_moment (fun b => ENNReal.ofReal (val (ι b)))
    (by simp [CompleteValuedLattice.val_bot]) log_height_add_le_of_finrank_le (fun _ => ENNReal.ofReal_ne_top)
  exact ⟨ν, ⟨generated_set_top (B := B) ▸ (hν ⊤).trans_lt ENNReal.ofReal_lt_top⟩,
    fun b => by rw [measureReal_def, hν, ENNReal.toReal_ofReal (wed_100 b)]⟩

variable {ι} (inj : Function.Injective ι) {ν : Measure (boolean_measure_space B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (exists_same_power_classes_generated b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem eq_of_representations_ae_eq {a b : B} (h : exists_same_power_classes_generated a =ᵐ[ν] exists_same_power_classes_generated b) : a = b := by
  have key : ∀ {a b : B}, ν (exists_same_power_classes_generated a \ exists_same_power_classes_generated b) = 0 → a ≤ b := fun {a b} h0 => by
    refine sdiff_eq_bot_iff.1 (inj ((CompleteValuedLattice.eq_bot_of_val_nonpos_1 (le_of_eq ?_)).trans
      (BotHomClass.map_bot ι).symm))
    rw [← hν, boolean_representation_sdiff, measureReal_def, h0, ENNReal.toReal_zero]
  obtain ⟨h1, h2⟩ := ae_eq_set.1 h
  exact le_antisymm (key h1) (key h2)

theorem measurable_set_ae_representable (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n))
    {E : Set (boolean_measure_space B)} (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] exists_same_power_classes_generated b := by
  refine MeasurableSpace.generateFrom_induction (range exists_same_power_classes_generated)
    (fun E _ => ∃ b, E =ᵐ[ν] exists_same_power_classes_generated b) (fun _ ⟨b, hb⟩ _ => ⟨b, .of_eq hb.symm⟩)
    ⟨⊥, .of_eq power_classes_bottom.symm⟩ (fun _ _ ⟨b, hb⟩ => ⟨bᶜ, ideal_set_compl b ▸ hb.compl⟩)
    (fun s _ ih => ?_) E hE
  choose b hb using ih
  have hsub : ∀ n, exists_same_power_classes_generated (partialSups b n) ⊆ ⋃ i, exists_same_power_classes_generated (b i) := fun n I hI => by
    have h := mt (partialSups_iff_forall (· ∈ I.1) Order.Ideal.sup_mem_iff).2 hI
    push Not at h
    exact mem_iUnion.2 (h.imp fun _ h => h.2)
  obtain ⟨c, hc⟩ := closed (partialSups b) (partialSups b).monotone
  have hle : ∀ n, partialSups b n ≤ c := fun n => inf_eq_left.1 (inj (by
    rw [InfHomClass.map_inf, hc, inf_eq_left]
    exact le_iSup (fun k => ι (partialSups b k)) n))
  have hlim : Tendsto (fun n => ν.real (exists_same_power_classes_generated (partialSups b n))) atTop
      (𝓝 (ν.real (exists_same_power_classes_generated c))) := by
    simpa only [hν, hc] using CompleteValuedLattice.tendsto_val_isup_of_monotone (a := fun n => ι (partialSups b n))
      ((OrderHomClass.mono ι).comp (partialSups b).monotone)
  refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans (ae_eq_of_subset_of_measure_ge
    (iUnion_subset fun i => boolean_representation_mono ((le_partialSups b i).trans (hle i))) ?_
    (MeasurableSet.iUnion fun i => measurable_set_generated _).nullMeasurableSet
    (measure_ne_top _ _))⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
    (le_of_tendsto' hlim fun n => measureReal_mono (hsub n))

omit hν in
theorem exists_cell_representation (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : Fin_102 (boolean_measure_space B) L, (∀ b, C.cell (exists_same_power_classes_generated b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, hfin, hν⟩ := exists_finite_representing_measure ι
  let g : Set (boolean_measure_space B) → B := fun E => Classical.epsilon fun b => E =ᵐ[ν] exists_same_power_classes_generated b
  have hg : ∀ {E b}, E =ᵐ[ν] exists_same_power_classes_generated b → g E = b := fun {E b} h =>
    eq_of_representations_ae_eq inj hν
      ((Classical.epsilon_spec (p := fun b => E =ᵐ[ν] exists_same_power_classes_generated b) ⟨b, h⟩).symm.trans h)
  have hrep : ∀ {E}, MeasurableSet E → E =ᵐ[ν] exists_same_power_classes_generated (g E) := fun hE =>
    Classical.epsilon_spec (measurable_set_ae_representable inj hν closed hE)
  refine ⟨⟨ν, hfin, fun E => ι (g E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_,
    fun E hE => by rw [measureReal_congr (hrep hE), hν]⟩,
    fun b => congrArg ι (hg (E := exists_same_power_classes_generated b) .rfl), fun E => ⟨g E, rfl⟩⟩
  · rw [hg (b := ⊤) (.of_eq generated_set_top.symm), TopHomClass.map_top]
  · rw [hg (((hrep hE).inter (hrep hF)).trans (.of_eq (power_classes_inf _ _).symm)), InfHomClass.map_inf]
  · rw [hg (((hrep hE).union (hrep hF)).trans (.of_eq (power_classes_union _ _).symm)), SupHomClass.map_sup]
end Cells

end Ari_102.MeasureIdeals
