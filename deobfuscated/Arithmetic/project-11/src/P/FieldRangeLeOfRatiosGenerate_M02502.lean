module

public import P.ValMono_M81603

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.FiniteSumIntegration
variable {L : Type*} [CompleteValuedLattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem measure_real_iunion_eq_val_isup (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (CompleteValuedLattice.tendsto_val_isup_of_monotone hu)

theorem measure_real_iinter_eq_val_iinf (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (CompleteValuedLattice.tendsto_val_iinf hu)
end Limits

def exists_hermitian_quadratic_potential (x y : Mri_100 L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : Mri_100 L)

theorem hermitian_potential_antitone : Antitone (exists_hermitian_quadratic_potential x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem val_glue_eq_val_product (p : ℝ × ℝ) : (theta_add_two_smul x y).real (Ici p) = val (exists_hermitian_quadratic_potential x y p) := by
  rw [exists_hermitian_quadratic_potential, ← measure_upper_rectangle_eq_inf, Ici_prod_Ici]

theorem potential_sup_finset {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    exists_hermitian_quadratic_potential x y p ⊓ s.sup (fun i => exists_hermitian_quadratic_potential x y (f i)) = s.sup fun i => exists_hermitian_quadratic_potential x y (p ⊔ f i) := by
  classical
  have h := inf_sup_pairs_eq_sup x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem potential_finset_sup {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (theta_add_two_smul x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => exists_hermitian_quadratic_potential x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert j s _ ih =>
    have mea_102 := measureReal_union_add_inter (μ := theta_add_two_smul x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have sym_101 := Con_101.sym_101 (exists_hermitian_quadratic_potential x y (f j)) (s.sup fun i => exists_hermitian_quadratic_potential x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at mea_102
    rw [potential_sup_finset] at sym_101
    rw [ih, ih, val_glue_eq_val_product] at mea_102
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem val_union_ici_eq_val_isup {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (theta_add_two_smul x y).real (⋃ i, Ici (f i)) = val (⨆ i, exists_hermitian_quadratic_potential x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine measure_real_iunion_eq_val_isup (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [potential_finset_sup, Finset.sup_eq_iSup]

theorem i_sup_potential_inf {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (theta_add_two_smul x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, exists_hermitian_quadratic_potential x y (f i)) ⊓ ⨆ k, exists_hermitian_quadratic_potential x y (g k)) := by
  have mea_102 := measureReal_union_add_inter (μ := theta_add_two_smul x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have sym_101 := Con_101.sym_101 (⨆ i, exists_hermitian_quadratic_potential x y (f i)) (⨆ k, exists_hermitian_quadratic_potential x y (g k))
  have both := val_union_ici_eq_val_isup x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, val_union_ici_eq_val_isup, val_union_ici_eq_val_isup] at mea_102
  linarith

theorem i_sup_potential_neg_nat (a : ℝ) : ⨆ n : ℕ, exists_hermitian_quadratic_potential x y (a, -n) = x.step a := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [exists_hermitian_quadratic_potential]
  rw [← CompleteValuedLattice.inf_sup_of_directed mono.directed_le, top, inf_top_eq]

theorem i_union_ici_neg_nat (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩

def UniformSectionFrameBounds (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (UniformSectionFrameBounds c) := Subtype.countable

def UniformSectionFrameBounds.field_range_le_of_ratios_generate {c : ℝ} (q : UniformSectionFrameBounds c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem exists_refining_valuation_subring {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : UniformSectionFrameBounds c, q.field_range_le_of_ratios_generate ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem i_union_eq_sum_gt (c : ℝ) : ⋃ q : UniformSectionFrameBounds c, Ici q.field_range_le_of_ratios_generate = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), exists_refining_valuation_subring⟩

def mat_110 (c : ℝ) : L := ⨆ q : UniformSectionFrameBounds c, exists_hermitian_quadratic_potential x y q.field_range_le_of_ratios_generate

theorem potential_le_of_lt_sum {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : exists_hermitian_quadratic_potential x y p ≤ mat_110 x y c :=
  (exists_refining_valuation_subring h).elim fun q hq => le_iSup_of_le q (hermitian_potential_antitone x y hq)

theorem absolute_value_estimate_antitone : Antitone (mat_110 x y) := fun _ _ h => iSup_le fun q => potential_le_of_lt_sum x y (h.trans_lt q.2)

theorem measure_step_inter_sum (a c : ℝ) :
    (theta_add_two_smul x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ mat_110 x y c) := by
  rw [← i_union_ici_neg_nat, ← i_union_eq_sum_gt, i_sup_potential_inf, i_sup_potential_neg_nat, mat_110]

theorem sum_step_eq_iinf (c : ℝ) : (pol_100 x y).step c = ⨅ c' : Iio c, mat_110 x y c' := by
  rw [sum_split_function, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => potential_le_of_lt_sum x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.field_range_le_of_ratios_generate.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem filtration_measure_sum : theta_add_two_smul x (pol_100 x y) = (theta_add_two_smul x y).map fun p => (p.1, p.1 + p.2) :=
  joint_measure_eq_of_upper_rectangles _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), sum_step_eq_iinf, inf_iInf,
      ← measure_real_iinter_eq_val_iinf (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (absolute_value_estimate_antitone x y (Subtype.coe_le_coe.2 l))) fun c' => measure_step_inter_sum x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem quadratic_error_bound_3 : (pol_100 x y).exists_computable_theta_level = (theta_add_two_smul x y).map fun p => p.1 + p.2 := by
  rw [← coupling_snd_marginal x (pol_100 x y), filtration_measure_sum, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end Ari_102.Mri_100.FiniteSumIntegration
