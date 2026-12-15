module

public import P.LogQuadraticBound_M71133

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102.MeasureIdeals
variable {L : Type*} [CompleteValuedLattice L]

theorem iinf_step_of_tendsto_below (x : Mri_100 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a) (lim : Tendsto u atTop (𝓝 a)) :
    ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun n => x.anti (lt n).le)
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt hb).exists
  exact iInf_le_of_le n (x.anti hn.le)

theorem isup_step_of_tendsto_above (x : Mri_100 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n) (lim : Tendsto u atTop (𝓝 a)) :
    ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) (iSup₂_le fun b hb => ?_)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact le_iSup_of_le n (x.anti hn.le)

theorem iinf_rational_step_below (x : Mri_100 L) (a : ℝ) : ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b < a from hb)
  exact iInf_le_of_le ⟨q, h₂⟩ (x.anti h₁.le)

theorem iinf_nat_step_eq_bot (x : Mri_100 L) : ⨅ n : ℕ, x.step n = ⊥ := by
  refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact iInf_le_of_le n (x.anti hn)

theorem isup_neg_nat_step_eq_top (x : Mri_100 L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact le_iSup_of_le n (x.anti (neg_le.1 hn))

theorem step_compatibility_of_closed_sublattice {K : Sublattice L} (closed : Con_101.is_algebraic_of_mem_adjoin_1 (K : Set L) ⊆ K) {x x' : Mri_100 L} (h : Mri_100.compatible_ring_filtrations x x')
    (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K) (the_104 : ∀ S ∈ K, Mri_100.filtration_pair_compatible_1 x x' S) (a : ℝ) :
    x.step a ∈ valuation_center K := by
  have dense : Dense {t | 0 < x.exists_computable_theta_level {b | id b = t}}ᶜ :=
    (Measure.countable_meas_level_set_pos measurable_id).dense_compl ℝ
  obtain ⟨u, mono, mem, lim⟩ := dense.exists_seq_strictMono_tendsto a
  rw [← iinf_step_of_tendsto_below x (fun n => (mem n).1) lim]
  refine iinf_mem_valuation_center closed (fun n => ?_) fun _ _ l => x.anti (mono.monotone l)
  have null : x.exists_computable_theta_level {u n} = 0 := by simpa using (mem n).2
  exact ⟨_, hx _, hx' _, h.is_compl_step_of_mass_zero null, fun S hS => (h.com_101 S).1 (the_104 S hS) _ null⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : Fin_102 Ω L)

theorem cell_iinter_eq_iinf {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iInter_comp, C.cell_iinter fun n => hE _, ← he.iInf_comp]

theorem measure_eq_zero_of_cell_bot {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 :=
  (measureReal_eq_zero_iff).1 (by rw [← C.val_cell E hE, h, CompleteValuedLattice.val_bot])

theorem cell_eq_compl_of_is_compl {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have h₁ : C.ν (E ∩ F) = 0 := measure_eq_zero_of_cell_bot C (hE.inter hF) (by rw [C.cell_inter E F hE hF, h.inf_eq_bot])
  have h₂ : C.ν (E ∪ F)ᶜ = 0 := measure_eq_zero_of_cell_bot C (hE.union hF).compl (by
    have c := C.cell_compl (hE.union hF)
    rw [C.cell_union E F hE hF, h.sup_eq_top] at c
    exact eq_bot_of_top_isCompl c)
  refine (C.cell_mono_of_ae_le hF hE.compl ?_).antisymm (C.cell_mono_of_ae_le hE.compl hF ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with ω hω hF hE using hω ⟨hE, hF⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₂] with ω hω hE using (not_not.1 hω).resolve_left hE

theorem exists_measurable_ereal_realization (x : Mri_100 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E mea_102 cell using hx
  refine ⟨fun ω => ⨅ q : ℚ, if ω ∈ E q then ⊤ else ((q : ℝ) : EReal),
    .iInf fun q => .ite (mea_102 q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {q : ℚ // (q : ℝ) < a} := (exists_rat_lt a).elim fun q hq => ⟨⟨q, hq⟩⟩
  rw [← iinf_rational_step_below]
  simp only [← cell]
  rw [← cell_iinter_eq_iinf C fun q : {q : ℚ // (q : ℝ) < a} => mea_102 q.1]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, le_iInf_iff, mem_iInter, Subtype.forall]
  refine forall_congr' fun q => ?_
  by_cases hq : ω ∈ E q <;> simp [hq]

theorem exists_projective_data_at_blowup_stage (x : Mri_100 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, mea_102, cell⟩ := exists_measurable_ereal_realization C x hx
  have h_loc_13608 : ∀ a : ℝ, MeasurableSet {ω | a ≤ g ω} := fun a => measurableSet_le measurable_const mea_102
  have high : C.ν (⋂ n : ℕ, {ω | ((n : ℝ) : EReal) ≤ g ω}) = 0 :=
    measure_eq_zero_of_cell_bot C (.iInter fun n => h_loc_13608 n) (by
      simp only [C.cell_iinter fun n : ℕ => h_loc_13608 n, cell, iinf_nat_step_eq_bot])
  have low : C.ν (⋃ n : ℕ, {ω | ((-n : ℝ) : EReal) ≤ g ω})ᶜ = 0 :=
    measure_eq_zero_of_cell_bot C (MeasurableSet.iUnion fun n : ℕ => h_loc_13608 (-n)).compl (by
      have c := C.cell_compl (MeasurableSet.iUnion fun n : ℕ => h_loc_13608 (-n))
      simp only [C.cell_countable_union fun n : ℕ => h_loc_13608 (-n), cell, isup_neg_nat_step_eq_top] at c
      exact eq_bot_of_top_isCompl c)
  have real : ∀ᵐ ω ∂C.ν, ((g ω).toReal : EReal) = g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 high, measure_eq_zero_iff_ae_notMem.1 low] with ω h₁ h₂
    refine EReal.coe_toReal (fun e => h₁ (mem_iInter.2 fun n => le_top.trans e.ge)) fun e => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 h₂)
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hn.trans e.le))
  refine ⟨fun ω => (g ω).toReal, mea_102.ereal_toReal, fun a => ?_⟩
  have h_le_7603 : MeasurableSet {ω | a ≤ (g ω).toReal} := measurableSet_le measurable_const mea_102.ereal_toReal
  rw [← cell]
  refine (C.cell_mono_of_ae_le h_le_7603 (h_loc_13608 a) ?_).antisymm (C.cell_mono_of_ae_le (h_loc_13608 a) h_le_7603 ?_)
  · filter_upwards [real] with ω hω h using (EReal.coe_le_coe_iff.2 h).trans hω.le
  · filter_upwards [real] with ω hω h using EReal.coe_le_coe_iff.1 (le_trans h hω.ge)

theorem cell_superlevel_neg {x x' : Mri_100 L} (h : Mri_100.compatible_ring_filtrations x x') (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (mea_102 : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, e⟩ := hx' a
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have h_loc_13608 : ∀ n, MeasurableSet {ω | u n ≤ f ω} := fun n => measurableSet_le measurable_const mea_102
  have compl := (h.symm.is_compl_step_of_compatible a).symm
  rw [← isup_step_of_tendsto_above x lt lim, ← e] at compl
  simp only [← cell] at compl
  rw [← C.cell_countable_union h_loc_13608] at compl
  rw [← e, cell_eq_compl_of_is_compl C (.iUnion h_loc_13608) hE compl]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, le_neg]
  exact ⟨fun l n => l.trans_lt (lt n), fun l => ge_of_tendsto' lim fun n => (l n).le⟩
end Cells

theorem exists_cell_measure_of_steps {J : Type} {x x' : J → Mri_100 L} (h : Mri_100.Pai_100 x x') :
    ∃ C : Fin_102 (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, Mri_100.filtration_pair_compatible_1 (x j) (x' j) S) → C.filtration_pair_compatible_1 S := by
  have exists_kernel_vector_or_bounded_multiplier := fun j => (h.adj_100 j).compatible_pair_lattice_closure
  let K : Sublattice L :=
    { carrier := {S | ∀ j, Mri_100.filtration_pair_compatible_1 (x j) (x' j) S}
      supClosed' := fun _ hS _ hT j => (exists_kernel_vector_or_bounded_multiplier j).2.2.1 (hS j) (hT j)
      infClosed' := fun _ hS _ hT j => (exists_kernel_vector_or_bounded_multiplier j).2.2.2.1 (hS j) (hT j) }
  have closed : Con_101.is_algebraic_of_mem_adjoin_1 (K : Set L) ⊆ K := fun S hS j =>
    (exists_kernel_vector_or_bounded_multiplier j).2.2.2.2 fun ε hε => (hS ε hε).imp fun _ hT => ⟨hT.1 j, hT.2⟩
  have mem : ∀ j a, (x j).step a ∈ K := fun j a i => (h.the_104 i j).1 a
  have mem' : ∀ j a, (x' j).step a ∈ K := fun j a i => (h.the_104 i j).2 a
  obtain ⟨Ω, _, C, cells, cut⟩ := h_arg_1091 (K := K) (fun j => (exists_kernel_vector_or_bounded_multiplier j).1) (fun j => (exists_kernel_vector_or_bounded_multiplier j).2.1) closed
  have step := fun j a => cells _ (step_compatibility_of_closed_sublattice closed (h.adj_100 j) (mem j) (mem' j) (fun _ hS => hS j) a)
  have step_neg_eq_sublevel := fun j a =>
    cells _ (step_compatibility_of_closed_sublattice closed (h.adj_100 j).symm (mem' j) (mem j) (fun _ hS => (hS j).symm) a)
  choose f mea_102 cell using fun j => exists_projective_data_at_blowup_stage C (x j) (step j)
  exact ⟨C.exi_108 (fun ω j => f j ω) (Measurable.of_eval mea_102),
    fun j a => ⟨cell j a, cell_superlevel_neg C (h.adj_100 j) (step_neg_eq_sublevel j) (mea_102 j) (cell j) a⟩,
    fun S hS E hE => cut S hS _ (Measurable.of_eval mea_102 hE)⟩

end Ari_102.MeasureIdeals
