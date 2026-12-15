module

public import P.ValMono_M81603

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.FiniteSumIntegration
variable {L : Type*} [CompleteValuedLattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι]
  [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem measure_real_iunion_eq_val_isup (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop hs)).congr h) (CompleteValuedLattice.tendsto_val_isup_of_monotone hu)

theorem measure_real_iinter_eq_val_iinf (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun i => (hm i).nullMeasurableSet) hs
      ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)).congr h) (CompleteValuedLattice.tendsto_val_iinf hu)
end Limits

def exists_hermitian_quadratic_potential (x y : Mri_100 L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : Mri_100 L)

theorem hermitian_potential_antitone : Antitone (exists_hermitian_quadratic_potential x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem val_glue_eq_val_product (p : ℝ × ℝ) : (theta_add_two_smul x y).real (Ici p) = val (exists_hermitian_quadratic_potential x y p) :=
  Ici_prod_eq p ▸ measure_upper_rectangle_eq_inf x y p.1 p.2

theorem potential_sup_finset {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    exists_hermitian_quadratic_potential x y p ⊓ s.sup (fun i => exists_hermitian_quadratic_potential x y (f i)) = s.sup fun i => exists_hermitian_quadratic_potential x y (p ⊔ f i) := by
  classical
  simpa [exists_hermitian_quadratic_potential, Finset.sup_image, Function.comp_def] using inf_sup_pairs_eq_sup x.anti y.anti {p} (s.image f)

theorem potential_finset_sup {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (theta_add_two_smul x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => exists_hermitian_quadratic_potential x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert j s hj ih =>
    have e1 := measureReal_union_add_inter (μ := theta_add_two_smul x y) (s := Ici (f j))
      (Finset.measurableSet_biUnion s fun i _ => measurableSet_Ici (a := f i))
      (measure_ne_top _ _) (measure_ne_top _ _)
    have e2 := Con_101.sym_101 (exists_hermitian_quadratic_potential x y (f j)) (s.sup fun i => exists_hermitian_quadratic_potential x y (f i))
    simp only [inter_iUnion₂, Ici_inter_Ici, ih, val_glue_eq_val_product] at e1
    rw [potential_sup_finset] at e2
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem val_union_ici_eq_val_isup {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (theta_add_two_smul x y).real (⋃ i, Ici (f i)) = val (⨆ i, exists_hermitian_quadratic_potential x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  exact measure_real_iunion_eq_val_isup
    (fun _ _ h => iUnion₂_mono' fun i hi => ⟨i, Finset.mem_of_subset h hi, le_rfl⟩)
    (fun _ _ h => biSup_mono fun _ => Finset.mem_of_subset h)
    fun t => by rw [potential_finset_sup, Finset.sup_eq_iSup]

theorem i_sup_potential_inf {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ)
    (g : κ → ℝ × ℝ) :
    (theta_add_two_smul x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) =
      val ((⨆ i, exists_hermitian_quadratic_potential x y (f i)) ⊓ ⨆ k, exists_hermitian_quadratic_potential x y (g k)) := by
  have e1 := measureReal_union_add_inter (μ := theta_add_two_smul x y) (s := ⋃ i, Ici (f i))
    (MeasurableSet.iUnion fun k => measurableSet_Ici (a := g k))
  have spe_100 := val_union_ici_eq_val_isup x y (Sum.elim f g)
  simp only [iUnion_sum, iSup_sum, Sum.elim_inl, Sum.elim_inr] at spe_100
  rw [val_union_ici_eq_val_isup x y f, val_union_ici_eq_val_isup x y g] at e1
  linarith [Con_101.sym_101 (⨆ i, exists_hermitian_quadratic_potential x y (f i)) (⨆ k, exists_hermitian_quadratic_potential x y (g k))]

theorem i_sup_potential_neg_nat (a : ℝ) : ⨆ n : ℕ, exists_hermitian_quadratic_potential x y (a, -n) = x.step a := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h => y.anti (by simpa)
  have htop : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun b =>
    (exists_nat_ge (-b)).elim fun n hn =>
      (y.anti (neg_le.1 hn)).trans (le_iSup (fun n : ℕ => y.step (-n)) n)
  exact (CompleteValuedLattice.inf_sup_of_directed hm.directed_le (x.step a)).symm.trans (by rw [htop, inf_top_eq])

theorem i_union_ici_neg_nat (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => (exists_nat_ge (-p.2)).imp fun n hn => ⟨h, neg_le.1 hn⟩⟩

def UniformSectionFrameBounds (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (UniformSectionFrameBounds c) := inferInstanceAs (Countable {q : ℚ × ℚ // c < q.1 + q.2})

def UniformSectionFrameBounds.field_range_le_of_ratios_generate {c : ℝ} (q : UniformSectionFrameBounds c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem exists_refining_valuation_subring {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : UniformSectionFrameBounds c, q.field_range_le_of_ratios_generate ≤ p := by
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn (show p.1 - (p.1 + p.2 - c) / 2 < p.1 by linarith)
  obtain ⟨q₂, h₂, h₂'⟩ := exists_rat_btwn (show p.2 - (p.1 + p.2 - c) / 2 < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by push_cast; linarith⟩, h₁'.le, h₂'.le⟩

theorem i_union_eq_sum_gt (c : ℝ) : ⋃ q : UniformSectionFrameBounds c, Ici q.field_range_le_of_ratios_generate = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, hq⟩ => (show c < q.field_range_le_of_ratios_generate.1 + q.field_range_le_of_ratios_generate.2 from q.2).trans_le (add_le_add hq.1 hq.2),
    exists_refining_valuation_subring⟩

def mat_110 (c : ℝ) : L := ⨆ q : UniformSectionFrameBounds c, exists_hermitian_quadratic_potential x y q.field_range_le_of_ratios_generate

theorem potential_le_of_lt_sum {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : exists_hermitian_quadratic_potential x y p ≤ mat_110 x y c := by
  obtain ⟨q, hq⟩ := exists_refining_valuation_subring h
  exact (hermitian_potential_antitone x y hq).trans (le_iSup (fun q : UniformSectionFrameBounds c => exists_hermitian_quadratic_potential x y q.field_range_le_of_ratios_generate) q)

theorem absolute_value_estimate_antitone : Antitone (mat_110 x y) := fun _ _ h =>
  iSup_le fun q => potential_le_of_lt_sum x y (h.trans_lt (show _ < q.field_range_le_of_ratios_generate.1 + q.field_range_le_of_ratios_generate.2 from q.2))

theorem measure_step_inter_sum (a c : ℝ) :
    (theta_add_two_smul x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ mat_110 x y c) := by
  simpa only [i_union_ici_neg_nat, i_union_eq_sum_gt, i_sup_potential_neg_nat, mat_110] using
    i_sup_potential_inf x y (fun n : ℕ => (a, (-n : ℝ))) (fun q : UniformSectionFrameBounds c => q.field_range_le_of_ratios_generate)

theorem sum_step_eq_iinf (c : ℝ) : (pol_100 x y).step c = ⨅ c' : Iio c, mat_110 x y c' := by
  rw [sum_split_function]
  apply le_antisymm
  · refine le_iInf fun c' => ?_
    obtain ⟨m, h1, h2⟩ := exists_between c'.2
    exact (iInf₂_le m h2).trans (iSup_le fun a => potential_le_of_lt_sum x y (p := (a, m - a)) (by simpa))
  · refine le_iInf₂ fun c' hc' => (iInf_le _ ⟨c', hc'⟩).trans (iSup_le fun q => ?_)
    have hle : ((q.field_range_le_of_ratios_generate.1, c' - q.field_range_le_of_ratios_generate.1) : ℝ × ℝ) ≤ q.field_range_le_of_ratios_generate :=
      ⟨le_rfl, sub_le_iff_le_add'.2 (show c' < q.field_range_le_of_ratios_generate.1 + q.field_range_le_of_ratios_generate.2 from q.2).le⟩
    exact (hermitian_potential_antitone x y hle).trans (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) q.field_range_le_of_ratios_generate.1)

theorem filtration_measure_sum : theta_add_two_smul x (pol_100 x y) = (theta_add_two_smul x y).map fun p => (p.1, p.1 + p.2) := by
  refine joint_measure_eq_of_upper_rectangles x (pol_100 x y) fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  obtain ⟨d, hd, hdb, hdt⟩ := exists_seq_strictMono_tendsto b
  have hpre : (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ⋂ n, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2}) :=
    ext fun p => ⟨fun h => mem_iInter.2 fun n => ⟨h.1, (hdb n).trans_le h.2⟩,
      fun h => ⟨(mem_iInter.1 h 0).1, le_of_tendsto' hdt fun n => (mem_iInter.1 h n).2.le⟩⟩
  rw [hpre, measure_real_iinter_eq_val_iinf (s := fun n => {p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2})
    (u := fun n => x.step a ⊓ mat_110 x y (d n)) (fun _ => by measurability)
    (fun _ _ h => inter_subset_inter_right _ fun _ hp => (hd.monotone h).trans_lt hp)
    (fun _ _ h => inf_le_inf_left _ (absolute_value_estimate_antitone x y (hd.monotone h)))
    (fun n => measure_step_inter_sum x y a (d n)), ← inf_iInf, sum_step_eq_iinf]
  congr 2
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun n => iInf_le_of_le ⟨d n, hdb n⟩ le_rfl)
  obtain ⟨n, hn⟩ := (hdt.eventually (lt_mem_nhds c'.2)).exists
  exact iInf_le_of_le n (absolute_value_estimate_antitone x y hn.le)

theorem quadratic_error_bound_3 : (pol_100 x y).exists_computable_theta_level = (theta_add_two_smul x y).map fun p => p.1 + p.2 := by
  rw [← coupling_snd_marginal x (pol_100 x y), filtration_measure_sum, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end Ari_102.Mri_100.FiniteSumIntegration
