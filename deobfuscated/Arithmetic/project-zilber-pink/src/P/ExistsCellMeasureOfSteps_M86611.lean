module

public import P.LogQuadraticBound_M71133

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102.MeasureIdeals
variable {L : Type*} [CompleteValuedLattice L]

theorem iinf_step_of_tendsto_below (x : Mri_100 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a)
    (lim : Tendsto u atTop (𝓝 a)) : ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm ?_ (le_iInf fun n => x.anti (lt n).le)
  rw [x.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (lt_mem_nhds hb)).exists
  exact (iInf_le _ n).trans (x.anti hn.le)

theorem isup_step_of_tendsto_above (x : Mri_100 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n)
    (lim : Tendsto u atTop (𝓝 a)) : ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) ?_
  refine iSup₂_le fun b hb => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hb)).exists
  exact (x.anti hn.le).trans (le_iSup (fun n => x.step (u n)) n)

theorem iinf_rational_step_below (x : Mri_100 L) (a : ℝ) :
    ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm ?_ (le_iInf fun q => x.anti q.2.le)
  rw [x.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn (show b < a from hb)
  exact (iInf_le _ ⟨q, hqa⟩).trans (x.anti hbq.le)

theorem iinf_nat_step_eq_bot (x : Mri_100 L) : ⨅ n : ℕ, x.step n = ⊥ := by
  rw [eq_bot_iff, ← x.bot]
  exact le_iInf fun a => (iInf_le _ ⌈a⌉₊).trans (x.anti (Nat.le_ceil a))

theorem isup_neg_nat_step_eq_top (x : Mri_100 L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  rw [eq_top_iff, ← x.top]
  exact iSup_le fun a =>
    (x.anti (neg_le.1 (Nat.le_ceil (-a)))).trans (le_iSup (fun n : ℕ => x.step (-n)) _)

theorem step_compatibility_of_closed_sublattice {K : Sublattice L} (closed : Con_101.is_algebraic_of_mem_adjoin_1 (K : Set L) ⊆ K) {x x' : Mri_100 L}
    (h : Mri_100.compatible_ring_filtrations x x') (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K)
    (the_104 : ∀ S ∈ K, Mri_100.filtration_pair_compatible_1 x x' S) (a : ℝ) : x.step a ∈ valuation_center K := by
  have hA : {t : ℝ | x.exists_computable_theta_level {t} ≠ 0}.Countable :=
    (Measure.countable_meas_level_set_pos measurable_id).mono fun _ => pos_iff_ne_zero.2
  obtain ⟨u, mono, hu, lim⟩ := (hA.dense_compl ℝ).exists_seq_strictMono_tendsto a
  rw [← iinf_step_of_tendsto_below x (fun n => (hu n).1) lim]
  refine iinf_mem_valuation_center closed (fun n => ?_) fun m n hmn => x.anti (mono.monotone hmn)
  have hn : x.exists_computable_theta_level {u n} = 0 := not_not.1 (hu n).2
  exact ⟨x'.step (-u n), hx _, hx' _, h.is_compl_step_of_mass_zero hn,
    fun S hS => (h.com_101 S).1 (the_104 S hS) _ hn⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : Fin_102 Ω L)

theorem cell_iinter_eq_iinf {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  rw [← hf.iInter_comp E, C.cell_iinter fun n => hE (f n)]
  exact hf.iInf_comp fun i => C.cell (E i)

theorem measure_eq_zero_of_cell_bot {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 := by
  have h0 : C.ν.real E = 0 := by rw [← C.val_cell E hE, h, CompleteValuedLattice.val_bot]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0

theorem cell_eq_compl_of_is_compl {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have hc := C.cell_compl hE
  have le : C.cell F ≤ C.cell Eᶜ := C.cell_mono_of_ae_le hF hE.compl <| ae_le_set.2 <| by
    rw [sdiff_compl]
    exact measure_eq_zero_of_cell_bot C (hF.inter hE) (by rw [C.cell_inter _ _ hF hE, h.symm.inf_eq_bot])
  refine Con_101.eq_of_le_of_val_ge le ?_
  linarith [h.sup_eq_top ▸ h.inf_eq_bot ▸ Con_101.sym_101 (C.cell E) (C.cell F),
    hc.sup_eq_top ▸ hc.inf_eq_bot ▸ Con_101.sym_101 (C.cell E) (C.cell Eᶜ)]

theorem exists_measurable_ereal_realization (x : Mri_100 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E hE h_loc_15537 using fun q : ℚ => hx q
  let F : ℚ → Set Ω := fun q => ⋂ r : {r : ℚ // r ≤ q}, E r
  have h_monic_9 : ∀ q, MeasurableSet (F q) := fun _ => .iInter fun r => hE r
  have hFc : ∀ q : ℚ, C.cell (F q) = x.step q := fun q => by
    have : Nonempty {r : ℚ // r ≤ q} := ⟨⟨q, le_rfl⟩⟩
    simp only [F, cell_iinter_eq_iinf C fun r : {r : ℚ // r ≤ q} => hE r, h_loc_15537]
    exact le_antisymm (iInf_le_of_le ⟨q, le_rfl⟩ le_rfl)
      (le_iInf fun r => x.anti (by exact_mod_cast r.2))
  let g : Ω → EReal := fun ω => ⨆ q : ℚ, if ω ∈ F q then ((q : ℝ) : EReal) else ⊥
  have h_loc_4613 : ∀ a : ℝ, {ω | (a : EReal) ≤ g ω} = ⋂ p : {p : ℚ // (p : ℝ) < a}, F p := fun a => by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h p => ?_, fun h => not_lt.1 fun hlt => ?_⟩
    · obtain ⟨q, hq⟩ := lt_iSup_iff.1 ((EReal.coe_lt_coe_iff.2 p.2).trans_le h)
      split_ifs at hq with hω
      exacts [mem_iInter.2 fun r => mem_iInter.1 hω ⟨r, r.2.trans (by exact_mod_cast hq.le)⟩,
        absurd hq not_lt_bot]
    · obtain ⟨p, hp1, hp2⟩ := EReal.lt_iff_exists_rat_btwn.1 hlt
      exact lt_irrefl _ (hp1.trans_le (le_iSup_of_le p (by simp [h ⟨p, by exact_mod_cast hp2⟩])))
  refine ⟨g, .iSup fun q => .ite (h_monic_9 q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {p : ℚ // (p : ℝ) < a} := nonempty_subtype.2 (exists_rat_lt a)
  simp only [h_loc_4613 a, cell_iinter_eq_iinf C fun p : {p : ℚ // (p : ℝ) < a} => h_monic_9 p, hFc,
    iinf_rational_step_below]

theorem exists_projective_data_at_blowup_stage (x : Mri_100 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, hg, mem_bot_of_is_algebraic⟩ := exists_measurable_ereal_realization C x hx
  have hm : ∀ c : ℝ, MeasurableSet {ω | (c : EReal) ≤ g ω} := fun c =>
    measurableSet_le measurable_const hg
  have hT : MeasurableSet {ω | g ω = ⊤} := hg (measurableSet_singleton _)
  have hB : MeasurableSet {ω | g ω = ⊥} := hg (measurableSet_singleton _)
  have htop : C.cell {ω | g ω = ⊤} = ⊥ := by
    rw [eq_bot_iff, ← iinf_nat_step_eq_bot x]
    exact le_iInf fun n => (mem_bot_of_is_algebraic n).le.trans' <|
      C.cell_mono_of_ae_le hT (hm n) (.of_forall fun ω (h : g ω = ⊤) => show _ ≤ g ω from h ▸ le_top)
  have hbot : C.cell {ω | g ω = ⊥} = ⊥ := by
    have hU := C.cell_countable_union fun n : ℕ => hm (-n)
    simp only [mem_bot_of_is_algebraic, isup_neg_nat_step_eq_top] at hU
    rw [← inf_top_eq (C.cell _), ← hU, ← C.cell_inter _ _ hB (.iUnion fun n => hm _),
      ← C.cell_empty]
    congr 1
    simp +contextual [Set.ext_iff, EReal.natCast_ne_top]
  have ae : ∀ᵐ ω ∂C.ν, g ω ≠ ⊤ ∧ g ω ≠ ⊥ :=
    (measure_eq_zero_iff_ae_notMem.1 (measure_eq_zero_of_cell_bot C hT htop)).and
      (measure_eq_zero_iff_ae_notMem.1 (measure_eq_zero_of_cell_bot C hB hbot))
  refine ⟨fun ω => (g ω).toReal, hg.ereal_toReal, fun a => ?_⟩
  have e : {ω | a ≤ (g ω).toReal} =ᵐ[C.ν] {ω | (a : EReal) ≤ g ω} :=
    (ae.mono fun ω h => by simp [← EReal.coe_le_coe_iff, EReal.coe_toReal h.1 h.2]).set_eq
  have hm' : MeasurableSet {ω | a ≤ (g ω).toReal} :=
    measurableSet_le measurable_const hg.ereal_toReal
  exact mem_bot_of_is_algebraic a ▸ (C.cell_mono_of_ae_le hm' (hm a) e.le).antisymm (C.cell_mono_of_ae_le (hm a) hm' e.symm.le)

theorem cell_superlevel_neg {x x' : Mri_100 L} (h : Mri_100.compatible_ring_filtrations x x')
    (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (mea_102 : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, h_loc_15537⟩ := hx' a
  obtain ⟨v, -, wed_100, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have hv' : ∀ n, MeasurableSet {ω | v n ≤ f ω} := fun n => measurableSet_le measurable_const mea_102
  have hU : ⋃ n, {ω | v n ≤ f ω} = {ω | a ≤ -f ω}ᶜ := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, not_le]
    rw [neg_lt]
    exact ⟨fun ⟨n, hn⟩ => (wed_100 n).trans_le hn,
      fun hω => (lim.eventually (gt_mem_nhds hω)).exists.imp fun _ => le_of_lt⟩
  have hc : IsCompl (C.cell (⋃ n, {ω | v n ≤ f ω})) (C.cell E) := by
    rw [C.cell_countable_union hv', h_loc_15537]
    simpa [cell, isup_step_of_tendsto_above x wed_100 lim] using (h.symm.is_compl_step_of_compatible a).symm
  rw [← h_loc_15537, cell_eq_compl_of_is_compl C (.iUnion hv') hE hc, hU, compl_compl]
end Cells

private def compatible_sublattice {J : Type} {x x' : J → Mri_100 L} (h : Mri_100.Pai_100 x x') : Sublattice L where
  carrier := {S | ∀ j, Mri_100.filtration_pair_compatible_1 (x j) (x' j) S}
  supClosed' _ hS _ hT j := (h.adj_100 j).compatible_pair_lattice_closure.2.2.1 (hS j) (hT j)
  infClosed' _ hS _ hT j := (h.adj_100 j).compatible_pair_lattice_closure.2.2.2.1 (hS j) (hT j)

theorem exists_cell_measure_of_steps {J : Type} {x x' : J → Mri_100 L} (h : Mri_100.Pai_100 x x') :
    ∃ C : Fin_102 (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧
      C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, Mri_100.filtration_pair_compatible_1 (x j) (x' j) S) → C.filtration_pair_compatible_1 S := by
  let K := compatible_sublattice h
  have closed : Con_101.is_algebraic_of_mem_adjoin_1 (K : Set L) ⊆ K := fun S hS j =>
    (h.adj_100 j).compatible_pair_lattice_closure.2.2.2.2 fun ε hε => by
      obtain ⟨T, hT, hd⟩ := hS ε hε
      exact ⟨T, hT j, hd⟩
  obtain ⟨Ω, _, C, hcell, h_le_267⟩ := h_arg_1091 (K := K)
    (fun j => (h.adj_100 j).compatible_pair_lattice_closure.1) (fun j => (h.adj_100 j).compatible_pair_lattice_closure.2.1) closed
  have exists_square_parameter_configuration : ∀ j a, (x j).step a ∈ valuation_center K := fun j =>
    step_compatibility_of_closed_sublattice closed (h.adj_100 j) (fun b i => (h.the_104 i j).1 b) (fun b i => (h.the_104 i j).2 b)
      fun S hS => hS j
  have h_loc_3723 : ∀ j a, (x' j).step a ∈ valuation_center K := fun j =>
    step_compatibility_of_closed_sublattice closed (h.adj_100 j).symm (fun b i => (h.the_104 i j).2 b)
      (fun b i => (h.the_104 i j).1 b) fun S hS => (hS j).symm
  choose f hf hfc using fun j => exists_projective_data_at_blowup_stage C (x j) fun a => hcell _ (exists_square_parameter_configuration j a)
  have hπ : Measurable fun ω j => f j ω := measurable_pi_iff.2 hf
  refine ⟨C.exi_108 _ hπ, fun j a => ⟨hfc j a, cell_superlevel_neg C (h.adj_100 j)
    (fun b => hcell _ (h_loc_3723 j b)) (hf j) (hfc j) a⟩, fun S hS E hE => h_le_267 S hS _ (hπ hE)⟩

end Ari_102.MeasureIdeals
