module

public import P.SquareCornerBounds_M94311
public import P.ExistsCellMeasureOfSteps_M56375
import P.CellMono_M14511
import P.CompatibleSubobjectStepDecomposition_M49463
import P.RepresentsUltralimitScalarAction_M58294

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {K : Type} [Field K] {M M' : Fin_101.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure Cou_100 {β : Type} (f : X → β) : Prop where
  mea_102 : ∀ k, MeasurableSet (f ⁻¹' {k})
  lie_102 : (Set.range f).Countable
namespace Cou_100
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem homogeneous_vanishing_degree_bound (hf : Cou_100 f) (T : Set β) : MeasurableSet (f ⁻¹' T) :=
  Fin_100.measurable_preimage_of_countable_range hf.mea_102 hf.lie_102 T
theorem const (k : β) : Cou_100 fun _ : X => k :=
  ⟨fun j => MeasurableSet.const (k ∈ ({j} : Set β)), (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : Cou_100 f) {h : Y → X} (hh : Measurable h) : Cou_100 (f ∘ h) :=
  ⟨fun k => hh (hf.mea_102 k), hf.lie_102.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : Cou_100 f) (φ : β → γ) : Cou_100 fun x => φ (f x) :=
  ⟨fun k => hf.homogeneous_vanishing_degree_bound (φ ⁻¹' {k}), (hf.lie_102.image φ).mono (Set.range_comp φ f).le⟩
private theorem exi_114 (hf : Cou_100 f) (hg : Cou_100 g) : Cou_100 fun x => (f x, g x) :=
  ⟨fun k => (Set.mk_preimage_prod f g ▸ (hf.mea_102 k.1).inter (hg.mea_102 k.2) :
      MeasurableSet ((fun x => (f x, g x)) ⁻¹' {k.1} ×ˢ {k.2})).congr (by rw [Set.singleton_prod_singleton]),
    (hf.lie_102.prod hg.lie_102).mono (Set.range_subset_iff.2 fun x =>
      Set.mk_mem_prod (Set.mem_range_self x) (Set.mem_range_self x))⟩
theorem map₂ (hf : Cou_100 f) (hg : Cou_100 g) (φ : β → γ → δ) : Cou_100 fun x => φ (f x) (g x) :=
  (hf.exi_114 hg).map fun k => φ k.1 k.2
theorem van_100 {h : X → ℤ} (hh : Measurable h) : Cou_100 h :=
  ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem ind_100 {E : Set X} (hE : MeasurableSet E) : Cou_100 (E.indicator (1 : X → K)) := by
  classical
  have prop : Cou_100 fun x => x ∈ E :=
    ⟨fun k => measurable_mem.2 hE (measurableSet_singleton k), Set.to_countable _⟩
  exact prop.map fun q => if q then (1 : K) else 0
end Cou_100

section Cell
variable (C : Fin_102 X (M.Sub Unit))
private theorem exi_105 {e : Set X → Moc_101 M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → res_100 (e E) = C.cell E) {f : X → K} (hf : Cou_100 f) :
    ∃ u : Moc_101 M, ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E := by
  obtain ⟨u, hu⟩ := Fin_101.exi_132 (fun k => k • e (f ⁻¹' {k}))
    ((Fin_100.sum_105 C.ν hf.mea_102).of_nonneg_of_le (fun _ => Fin_101.rel_100 _) fun k =>
      (Fin_101.ratio_multiplier_mono ((int_102.Sub.transform_smul_le k _ ⊤).trans (image _ (hf.mea_102 k)).le)).trans
        (C.val_cell _ (hf.mea_102 k)).le)
  refine ⟨u, fun k E hE h => (sub_eq_zero.1 (eq_zero_of_eventual_rank_bound hu
    ((eventually_ge_atTop {k}).mono fun s hk => ?_))).symm⟩
  have empty : e ∅ = 0 := support_eq_bot_iff_1.1 ((image _ .empty).trans C.cell_empty)
  have sum : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.1 hk) fun j _ hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.mea_102 k) hE, Set.inter_eq_right.2 (show E ⊆ f ⁻¹' {k} from h)]
    rw [smul_mul_assoc, ← inter _ _ (hf.mea_102 j) hE,
      Set.eq_empty_of_forall_notMem (s := _ ∩ E) fun x hx => hj (hx.1.symm.trans (h x hx.2)), empty,
      _root_.smul_zero]
  rw [← sum, ← sub_mul]
  exact (Fin_101.rank_mul_le_both _ _).1
theorem exists_measurable_function_transfer : ∃ F : (X → K) → Moc_101 M, F 1 = 1 ∧
    (∀ f g, Cou_100 f → Cou_100 g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, Cou_100 f → F (a • f) = a • F f) ∧
    (∀ f, Cou_100 f → res_100 (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ Cou_100 f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := Fin_101.exists_multiplicative_probability C
  choose u hu using fun f (hf : Cou_100 f) => exi_105 C inter image hf
  let F : (X → K) → Moc_101 M := fun f => if hf : Cou_100 f then u f hf else 0
  have spec : ∀ {f}, Cou_100 f → ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → F f * e E = k • e E :=
    fun {f} hf => by simpa only [F, dite_eq_left hf] using hu f hf
  have top : ∀ {β : Type} {q : X → β}, Cou_100 q → ⨆ k, res_100 (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.mea_102 k)).trans (Fin_100.supremum_fibre_cells_eq_top C hq.mea_102 hq.lie_102)
  refine ⟨F, ?_, fun f g hf hg => ?_, fun a f hf => Fin_100.ext_100 (top hf) fun k => ?_, fun f hf => ?_,
    fun f hf => dite_eq_right hf⟩
  · simpa [univ] using spec (f := 1) (.const 1) 1 _ .univ fun _ _ => rfl
  · have mea_102 := (hf.exi_114 hg).mea_102
    have fst := fun k => spec hf k.1 _ (mea_102 k) fun _ hx => congrArg Prod.fst hx
    have snd := fun k => spec hg k.2 _ (mea_102 k) fun _ hx => congrArg Prod.snd hx
    refine ⟨Fin_100.ext_100 (top (hf.exi_114 hg)) fun k => ?_, Fin_100.ext_100 (top (hf.exi_114 hg)) fun k => ?_⟩
    · rw [mul_assoc, snd, mul_smul_comm, fst, smul_smul, mul_comm k.2]
      exact spec (hf.map₂ hg (· * ·)) _ _ (mea_102 k) fun _ hx => congrArg (fun k : K × K => k.1 * k.2) hx
    · rw [add_mul, fst, snd, ← add_smul]
      exact spec (hf.map₂ hg (· + ·)) _ _ (mea_102 k) fun _ hx => congrArg (fun k : K × K => k.1 + k.2) hx
  · rw [smul_mul_assoc, spec hf k _ (hf.mea_102 k) fun _ hx => hx, smul_smul]
    exact spec (hf.map (a * ·)) _ _ (hf.mea_102 k) fun _ hx => congrArg (a * ·) hx
  · have cells := Fin_100.cel_100 C hf.mea_102 hf.lie_102 {0}ᶜ
    rw [res_100, ← top hf, Fin_101.transform_i_sup]
    refine (iSup_congr fun k => ?_).trans cells.symm
    rw [← im_real_matrix_mul, spec hf k _ (hf.mea_102 k) fun _ hx => hx]
    by_cases hk : k = 0
    · simp [hk, support_eq_bot_iff_1]
    · rw [Fin_100.restriction_smul hk, iSup_pos (Set.mem_compl_singleton_iff.2 hk), res_100, image _ (hf.mea_102 k)]
def lot_101 (f : X → K) : Moc_101 M := (exists_measurable_function_transfer C).choose f
variable {C} {f g : X → K}
theorem local_transfer_one : lot_101 C 1 = 1 := (exists_measurable_function_transfer C).choose_spec.1
theorem countable_transform_mul (hf : Cou_100 f) (hg : Cou_100 g) : lot_101 C (f * g) = lot_101 C f * lot_101 C g :=
  ((exists_measurable_function_transfer C).choose_spec.2.1 f g hf hg).1
theorem local_transfer_add (hf : Cou_100 f) (hg : Cou_100 g) : lot_101 C (f + g) = lot_101 C f + lot_101 C g :=
  ((exists_measurable_function_transfer C).choose_spec.2.1 f g hf hg).2
theorem local_transfer_smul (a : K) (hf : Cou_100 f) : lot_101 C (a • f) = a • lot_101 C f := (exists_measurable_function_transfer C).choose_spec.2.2.1 a f hf
theorem local_transfer_range_eq_support_cell (hf : Cou_100 f) : res_100 (lot_101 C f) = C.cell {x | f x ≠ 0} := (exists_measurable_function_transfer C).choose_spec.2.2.2.1 f hf
private theorem lot_100 (hf : ¬ Cou_100 f) : lot_101 C f = 0 := (exists_measurable_function_transfer C).choose_spec.2.2.2.2 f hf
theorem loc_110 (hf : Cou_100 f) (hg : Cou_100 g) : Fin_101.exi_111 (lot_101 C f - lot_101 C g) = C.ν.real {x | f x ≠ g x} := by
  have simp : Cou_100 (f - g) := hf.map₂ hg (· - ·)
  have sub : lot_101 C f - lot_101 C g = lot_101 C (f - g) := by rw [sub_eq_iff_eq_add, ← local_transfer_add simp hg, sub_add_cancel]
  rw [sub, ← neg_lt_multiplier_im, local_transfer_range_eq_support_cell simp, ← Fin_101.val_eq_ratio_multiplier, C.val_cell {x | (f - g) x ≠ 0} (simp.homogeneous_vanishing_degree_bound {0}ᶜ)]
  exact congrArg _ (Set.ext fun x => sub_ne_zero)

section h_arg_8376
variable {E E' : Set X}
private theorem transfer_indicator_mul (hE : MeasurableSet E) (hle_121 : MeasurableSet E') :
    lot_101 C (E.indicator (1 : X → K)) * lot_101 C (E'.indicator 1) = lot_101 C ((E ∩ E').indicator 1) := by
  rw [← countable_transform_mul (.ind_100 hE) (.ind_100 hle_121), Set.inter_indicator_one]
private theorem transfer_indicator_eq (hE : MeasurableSet E) :
    lot_101 C (E.indicator (1 : X → K)) * lot_101 C (E.indicator 1) = lot_101 C (E.indicator 1) := by
  rw [transfer_indicator_mul hE hE, Set.inter_self]
private theorem one_sub_transfer_indicator (hE : MeasurableSet E) :
    1 - lot_101 C (E.indicator (1 : X → K)) = lot_101 C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← local_transfer_add (.ind_100 hE.compl) (.ind_100 hE), Set.indicator_compl_add_self, local_transfer_one]
private theorem noi_100 (hE : MeasurableSet E) : res_100 (lot_101 C (E.indicator (1 : X → K))) = C.cell E := by
  rw [local_transfer_range_eq_support_cell (.ind_100 hE)]
  exact congrArg _ (Set.support_indicator.trans (by rw [Function.support_one, Set.inter_univ]))
private theorem loc_107 (hf : Cou_100 f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    lot_101 C f * lot_101 C (E.indicator 1) = k • lot_101 C (E.indicator 1) := by
  rw [← countable_transform_mul hf (.ind_100 hE), ← local_transfer_smul k (.ind_100 hE)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem eqo_104 {β : Type} {q : X → β} (hq : Cou_100 q) {u v : Moc_101 M}
    (h : ∀ k, u * lot_101 C ((q ⁻¹' {k}).indicator 1) = v * lot_101 C ((q ⁻¹' {k}).indicator 1)) : u = v :=
  Fin_100.ext_100 ((iSup_congr fun k => noi_100 (hq.mea_102 k)).trans (Fin_100.supremum_fibre_cells_eq_top C hq.mea_102 hq.lie_102)) h
end h_arg_8376

private theorem ten_100 (hf : Cou_100 f) : Tendsto (fun s : Finset K =>
    Fin_101.exi_111 (lot_101 C f - ∑ k ∈ s, k • lot_101 C ((f ⁻¹' {k}).indicator 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => Fin_101.rel_100 _) (fun s => ?_) (Fin_100.tendsto_complement_cell_zero C hf.mea_102 hf.lie_102)
  have mea_102 := (hf.homogeneous_vanishing_degree_bound (s : Set K)).compl
  have com_108 : lot_101 C f - ∑ k ∈ s, k • lot_101 C ((f ⁻¹' {k}).indicator 1) =
      lot_101 C f * lot_101 C ((f ⁻¹' (s : Set K))ᶜ.indicator 1) := eqo_104 hf fun j => by
    have zero : lot_101 C ((∅ : Set X).indicator (1 : X → K)) = 0 := support_eq_bot_iff_1.1 ((noi_100 .empty).trans C.cell_empty)
    have ske_100 : ∀ k ≠ j, k • lot_101 C ((f ⁻¹' {k}).indicator 1) * lot_101 C ((f ⁻¹' {j}).indicator 1) = 0 := fun k hk => by
      rw [smul_mul_assoc, transfer_indicator_mul (hf.mea_102 k) (hf.mea_102 j), ← Set.preimage_inter,
        (Set.disjoint_singleton.2 hk).inter_eq, Set.preimage_empty, zero, _root_.smul_zero]
    rw [sub_mul, Finset.sum_mul, mul_assoc, transfer_indicator_mul mea_102 (hf.mea_102 j), ← Set.preimage_compl, ← Set.preimage_inter]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun k _ => ske_100 k, smul_mul_assoc, transfer_indicator_eq (hf.mea_102 j),
        loc_107 hf (hf.mea_102 j) fun _ hx => hx, sub_self, Set.inter_singleton_of_notMem (not_not.2 hj),
        Set.preimage_empty, zero, mul_zero]
    · rw [Finset.sum_eq_zero fun k hk => ske_100 k (ne_of_mem_of_not_mem hk hj), sub_zero,
        Set.inter_singleton_of_mem hj]
  rw [com_108, ← noi_100 (K := K) mea_102]
  exact (Fin_101.rank_mul_le_both _ _).2
private theorem tra_121 (hf : Cou_100 f) {S T : M.Sub Unit}
    (h : ∀ k, S.transform_submodule (lot_101 C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.transform_submodule (lot_101 C f) ≤ T :=
  Fin_100.tra_110 (ten_100 hf) fun _ =>
    int_102.Sub.transform_sum_le fun k _ => (int_102.Sub.transform_smul_le k _ S).trans (h k)
private theorem com_114 {S : M.Sub Unit} :
    C.filtration_pair_compatible_1 S ↔ ∀ E, MeasurableSet E → Stab (lot_101 C (E.indicator 1)) S :=
  forall₂_congr fun E hE => by
    rw [← noi_100 (K := K) hE, ← noi_100 (K := K) hE.compl, ← one_sub_transfer_indicator hE]
    exact (int_102.invariant_iff_inf_sup_complement (transfer_indicator_eq hE) S).symm
theorem tra_127 {S : M.Sub Unit} (hS : C.filtration_pair_compatible_1 S) (f : X → K) : Stab (lot_101 C f) S := by
  by_cases hf : Cou_100 f
  · exact tra_121 hf fun k => com_114.1 hS _ (hf.mea_102 k)
  · exact lot_100 (C := C) hf ▸ Stab.exists_bounded_local_ideal_expansion S
theorem com_127 {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (lot_101 C (E.indicator 1)) S) : C.filtration_pair_compatible_1 S :=
  com_114.2 h
private theorem loc_102 {φ : Moc_101 M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (lot_101 C f) φ := by
  by_cases hf : Cou_100 f
  · refine eqo_104 (C := C) hf fun k => ?_
    have comm : Commute (lot_101 C ((f ⁻¹' {k}).indicator 1)) φ := Fin_100.commute_of_stabilizes_complements (transfer_indicator_eq (hf.mea_102 k))
      (by rw [noi_100 (hf.mea_102 k)]; exact h _ (hf.mea_102 k))
      (by rw [one_sub_transfer_indicator (hf.mea_102 k), noi_100 (hf.mea_102 k).compl]; exact h _ (hf.mea_102 k).compl)
    have const := loc_107 (C := C) hf (hf.mea_102 k) fun _ hx => hx
    rw [mul_assoc, ← comm.eq, ← mul_assoc, const, mul_assoc, const, smul_mul_assoc, mul_smul_comm, comm.eq]
  · exact lot_100 (C := C) hf ▸ Commute.zero_left _
private theorem map_107 (ψ : Moc_101 M →ₐ[K] Moc_101 M') {C' : Fin_102 Y (M'.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → res_100 (ψ (lot_101 C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf : Cou_100 f) :
    ψ (lot_101 C f) = lot_101 C' (f ∘ h) := by
  have idem : ∀ E, MeasurableSet E → ψ (lot_101 C (E.indicator 1)) = lot_101 C' ((h ⁻¹' E).indicator 1) := fun E hE =>
    int_102.ide_100 (by rw [← map_mul, transfer_indicator_eq hE]) (transfer_indicator_eq (hh hE)) ((cell E hE).trans (noi_100 (hh hE)).symm)
      (by
        rw [← map_one ψ, ← map_sub, one_sub_transfer_indicator hE, map_one, one_sub_transfer_indicator (hh hE)]
        exact (cell _ hE.compl).trans (noi_100 (hh hE).compl).symm)
  refine eqo_104 (C := C') (hf.comp hh) fun k => ?_
  rw [loc_107 (hf.comp hh) ((hf.comp hh).mea_102 k) fun _ hx => hx, Set.preimage_comp, ← idem _ (hf.mea_102 k),
    ← map_mul, loc_107 hf (hf.mea_102 k) fun _ hx => hx, _root_.map_smul]
private theorem loc_105 {C' : Fin_102 Y (M.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → C.cell E = C'.cell (h ⁻¹' E)) (hf : Cou_100 f) : lot_101 C f = lot_101 C' (f ∘ h) :=
  map_107 (AlgHom.id K _) hh (fun E hE => (noi_100 hE).trans (cell E hE)) hf
theorem tra_104 {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (mea_102 : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, MatrixNormScaling (lot_101 C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : MatrixNormScaling (lot_101 C f) x y c := by
  have le : MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace X› := MeasurableSpace.generateFrom_le mea_102
  refine fun a => tra_121 ⟨fun k => le _ (hf' k), hf⟩ fun k => ?_
  obtain ⟨ε, lim, pos⟩ : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => Nat.one_div_pos_of_nat⟩
  choose A mem small using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := .generateFrom 𝒜) (μ := C.ν.trim le) ring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 univ, by simp⟩ rfl (hf' k)
    (ENNReal.ofReal_pos.2 (pos n))
  refine Fin_100.tra_110 (squeeze_zero (fun _ => Fin_101.rel_100 _) (fun n => ?_) lim) fun n => h _ (mem n) a
  rw [loc_110 (.ind_100 (le _ (hf' k))) (.ind_100 (mea_102 _ (mem n)))]
  refine ENNReal.toReal_le_of_le_ofReal (pos n).le
    (((measure_mono fun x hx => ?_).trans (le_trim le)).trans (small n).le)
  by_cases h₁ : x ∈ f ⁻¹' {k} <;> by_cases h₂ : x ∈ A n <;> simp_all [Set.mem_symmDiff]
end Cell

@[ext] structure Sig_100 (M : Fin_101.{0} K) where
  up : M.F
  exi_145 : M.F
  adj_100 : Mri_100.compatible_ring_filtrations up exi_145

namespace Sig_100
variable (n m : Sig_100 M)
def exi_106 : Sig_100 M := ⟨n.exi_145, n.up, n.adj_100.symm⟩
abbrev filtration_pair_compatible_1 (S : M.Sub Unit) : Prop := Mri_100.filtration_pair_compatible_1 n.up n.exi_145 S
abbrev weighted_witt_matrix_condition (x : M.F) : Prop := Mri_100.weighted_witt_matrix_condition n.up n.exi_145 x
theorem exists_cell_measure_of_steps : ∃ C : Fin_102 ℝ (M.Sub Unit), C.ν = n.up.exists_computable_theta_level ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.exi_145.step a) ∧
    ∀ S, C.filtration_pair_compatible_1 S ↔ n.filtration_pair_compatible_1 S := by
  have comm : Mri_100.Pai_100 (fun _ : Unit => n.up) fun _ => n.exi_145 :=
    ⟨fun _ => n.adj_100, fun _ _ => ⟨n.adj_100.weighted_matrix_condition_self, n.adj_100.weighted_matrix_self⟩⟩
  obtain ⟨C₀, coord, the_104⟩ := comm.exists_cell_measure_of_steps
  let C := C₀.exi_108 (fun q => q ()) (measurable_pi_apply ())
  have up : ∀ a, C.cell (Set.Ici a) = n.up.step a := fun a => (coord () a).1
  have exi_145 : ∀ a, C.cell (Set.Iic (-a)) = n.exi_145.step a := fun a =>
    (congrArg C₀.cell (Set.ext fun q => le_neg)).trans (coord () a).2
  refine ⟨C, (Mri_100.mee_100 _ fun a => ?_).symm, fun a => ⟨up a, exi_145 a⟩, fun S => ⟨fun h => ?_, fun h E hE => ?_⟩⟩
  · rw [← up, C.val_cell _ measurableSet_Ici]
  · refine (n.adj_100.com_101 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [← up, ← exi_145, neg_neg]
    refine (h _ (measurableSet_Ici (a := a))).le.trans (sup_le_sup_left (inf_le_inf_left S ?_) _)
    exact Fin_100.cell_mono C measurableSet_Ici.compl measurableSet_Iic (Set.compl_Ici.le.trans Set.Iio_subset_Iic_self)
  · exact the_104 S (fun _ => h) _ (measurable_pi_apply () hE)
def eli_100 : Fin_102 ℝ (M.Sub Unit) := n.exists_cell_measure_of_steps.choose
private theorem cell_ici_eq_step (a : ℝ) : n.eli_100.cell (Set.Ici a) = n.up.step a := (n.exists_cell_measure_of_steps.choose_spec.2.1 a).1
private theorem cell_nonpositive_ray_eq_descent_step (a : ℝ) : n.eli_100.cell (Set.Iic (-a)) = n.exi_145.step a :=
  (n.exists_cell_measure_of_steps.choose_spec.2.1 a).2
private theorem cell_iic_eq_neg_step (a : ℝ) : n.eli_100.cell (Set.Iic a) = n.exi_145.step (-a) := by rw [← cell_nonpositive_ray_eq_descent_step, neg_neg]
private theorem compatibility_elimination_iff {S : M.Sub Unit} : n.eli_100.filtration_pair_compatible_1 S ↔ n.filtration_pair_compatible_1 S := n.exists_cell_measure_of_steps.choose_spec.2.2 S
private theorem cel_101 {C : Fin_102 ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (exi_145 : ∀ a, C.cell (Set.Iic a) = n.exi_145.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) : n.eli_100.cell E = C.cell E :=
  Fin_100.cell_eq_of_eq_on_Iic (fun a => (n.cell_ici_eq_step a).trans (up a).symm) (fun a => (n.cell_iic_eq_neg_step a).trans (exi_145 a).symm) hE
def fif_100 (f : ℝ → K) : Moc_101 M := lot_101 n.eli_100 f
def com_120 (φ : Moc_101 M) : Prop := ∀ f, Commute (n.fif_100 f) φ
def map {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (n : Sig_100 M) : Sig_100 M' :=
  ⟨induced_element_map h n.up, induced_element_map h n.exi_145, Fin_101.compatible_pair_map_iff _ _ n.adj_100⟩
theorem fil_100 {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (f : ℝ → K) :
    loc_106 Φ (n.fif_100 f) = (n.map h).fif_100 f := by
  by_cases hf : Cou_100 f
  · refine map_107 (loc_106 Φ) measurable_id (fun E hE => ?_) hf
    rw [res_100, ← Φ.app_top, ← transform_submodule_naturality, ← res_100, noi_100 hE]
    exact ((n.map h).cel_101 (C := n.eli_100.map_cell_measure (Φ.app Unit) (h Unit))
      (fun a => congrArg (Φ.app Unit) (n.cell_ici_eq_step a)) (fun a => congrArg (Φ.app Unit) (n.cell_iic_eq_neg_step a)) hE).symm
  · rw [fif_100, fif_100, lot_100 hf, lot_100 hf, map_zero]
theorem fam_101 (f : ℝ → K) : n.exi_106.fif_100 f = n.fif_100 fun a => f (-a) := by
  by_cases hf : Cou_100 f
  · refine loc_105 measurable_neg (fun E hE => n.exi_106.cel_101 (C := n.eli_100.exi_108 _ measurable_neg)
      (fun a => ?_) (fun a => ?_) hE) hf
    · exact (congrArg n.eli_100.cell (Set.ext fun b => le_neg)).trans (n.cell_nonpositive_ray_eq_descent_step a)
    · exact (congrArg n.eli_100.cell (Set.ext fun b => neg_le)).trans (n.cell_ici_eq_step (-a))
  · have hf' : ¬ Cou_100 fun a => f (-a) := fun h => hf (by simpa [Function.comp_def] using h.comp measurable_neg)
    rw [fif_100, fif_100, lot_100 hf, lot_100 hf']
theorem restrict_indicator_eq_up_step (a : ℝ) : res_100 (n.fif_100 ((Set.Ici a).indicator 1)) = n.up.step a :=
  (noi_100 measurableSet_Ici).trans (n.cell_ici_eq_step a)
theorem restrict_indicator_eq_step (a : ℝ) : res_100 (n.fif_100 ((Set.Iic (-a)).indicator 1)) = n.exi_145.step a :=
  (noi_100 measurableSet_Iic).trans (n.cell_nonpositive_ray_eq_descent_step a)
variable {n m}
theorem sta_104 {S : M.Sub Unit} (h : n.filtration_pair_compatible_1 S) (f : ℝ → K) : Stab (n.fif_100 f) S :=
  tra_127 (n.compatibility_elimination_iff.2 h) f
theorem exi_121 {φ : Moc_101 M} : n.com_120 φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.exi_145.step a) :=
  ⟨fun h => ⟨fun a => n.restrict_indicator_eq_up_step a ▸ Fin_100.stable_of_commute (h _),
      fun a => n.restrict_indicator_eq_step a ▸ Fin_100.stable_of_commute (h _)⟩,
    fun h => loc_102 fun _ => Fin_100.sta_103 n.eli_100 (fun a => (n.cell_ici_eq_step a).symm ▸ h.1 a)
      fun a => (n.cell_iic_eq_neg_step a).symm ▸ h.2 (-a)⟩
theorem compatible_weighted_locus (h : n.weighted_witt_matrix_condition m.up) (h' : n.weighted_witt_matrix_condition m.exi_145) (f : ℝ → K) : n.com_120 (m.fif_100 f) := by
  obtain ⟨up, exi_145⟩ := m.adj_100.weighted_matrix_conditions_1 n.adj_100 h h'
  exact exi_121.2 ⟨fun a => sta_104 (up a) f, fun a => sta_104 (exi_145 a) f⟩
theorem com_120.mul {φ ψ : Moc_101 M} (h : n.com_120 φ) (h' : n.com_120 ψ) : n.com_120 (φ * ψ) := fun f => (h f).mul_right (h' f)
theorem com_120.exi_104 {u : (Moc_101 M)ˣ} (h : n.com_120 u.1) : n.com_120 u⁻¹.1 := fun f => (h f).units_inv_right
theorem com_120.coo_107 {φ : Moc_101 M} (h : n.com_120 φ) {S : M.Sub Unit} (hS : n.filtration_pair_compatible_1 S) : n.filtration_pair_compatible_1 (S.transform_submodule φ) := by
  refine n.compatibility_elimination_iff.1 (com_127 fun E _ => ?_)
  rw [Stab, ← int_102.Sub.transform_submodule_mul, ← fif_100, (h _).eq, int_102.Sub.transform_submodule_mul]
  exact int_102.Sub.transform_submodule_mono φ (sta_104 hS _)
theorem com_120.the_104 {u : (Moc_101 M)ˣ} (h : n.com_120 u.1) {x : M.F} (hx : n.weighted_witt_matrix_condition x) : n.weighted_witt_matrix_condition (unit_action_hom u • x) :=
  fun a => h.coo_107 (hx a)
theorem _root_.Ari_102.Pri_101.uni_112 {u : (Moc_101 M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : unit_action_hom u • x = x :=
  Mri_100.ext (funext fun a => Fin_101.eq_of_le_of_rank_ge (h a) (eventually_bounded_unit_ratio u _).ge)

variable (n)
def _root_.Ari_102.Pri_101.dis_103 (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem discretized_weight_countably_valued_measurable (p D : ℕ) : Cou_100 (dis_103 p D) := .van_100 (measurable_id.mul_const _).floor
theorem fam_100 (p D : ℕ) (s t : Kˣ) : (n.fif_100 fun a => ((s * t : Kˣ) : K) ^ dis_103 p D a) =
    (n.fif_100 fun a => (s : K) ^ dis_103 p D a) * n.fif_100 fun a => (t : K) ^ dis_103 p D a := by
  rw [fif_100, fif_100, fif_100, ← countable_transform_mul ((discretized_weight_countably_valued_measurable p D).map ((s : K) ^ ·)) ((discretized_weight_countably_valued_measurable p D).map ((t : K) ^ ·))]
  exact congrArg _ (funext fun a => mul_zpow _ _ _)
theorem wei_117 (p D : ℕ) : (n.fif_100 fun a => ((1 : Kˣ) : K) ^ dis_103 p D a) = 1 :=
  (congrArg n.fif_100 (funext fun _ => one_zpow _)).trans local_transfer_one
def tor (p D : ℕ) : Kˣ →* (Moc_101 M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.fif_100 fun a => (t : K) ^ dis_103 p D a
    map_one' := n.wei_117 p D
    map_mul' := n.fam_100 p D }
theorem tor_fst (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.fif_100 fun a => (t : K) ^ dis_103 p D a := rfl
def thi_100 (p D : ℕ) (i : ℤ) : Moc_101 M := n.fif_100 ({a | dis_103 p D a = i}.indicator 1)
private theorem pre_101 {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    dis_103 p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := Set.ext fun a => by
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici, dis_103, Int.le_floor, div_le_iff₀ (by positivity)]
private theorem dis_114 (p D : ℕ) (i : ℤ) : res_100 (n.thi_100 p D i) = n.eli_100.cell (dis_103 p D ⁻¹' {i}) :=
  noi_100 ((discretized_weight_countably_valued_measurable p D).mea_102 i)
private theorem fra_100 {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * Fin_101.eta_100 (res_100 (n.thi_100 p D i)) := by
  refine (n.up.summable_sq_step_difference (δ := ((p : ℝ) ^ D)⁻¹) (by positivity)).congr fun i => congrArg _ ?_
  have cell : dis_103 p D ⁻¹' {i} = dis_103 p D ⁻¹' Set.Ici i \ dis_103 p D ⁻¹' Set.Ici (i + 1) := Set.ext fun a => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  have mea_102 := (discretized_weight_countably_valued_measurable p D).homogeneous_vanishing_degree_bound
  rw [dis_114, ← Fin_101.val_eq_ratio_multiplier, n.eli_100.val_cell _ (mea_102 _), cell,
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (mea_102 _),
    ← n.eli_100.val_cell _ (mea_102 _), ← n.eli_100.val_cell _ (mea_102 _), pre_101 hp, pre_101 hp,
    cell_ici_eq_step, cell_ici_eq_step, div_eq_mul_inv, div_eq_mul_inv]
theorem exi_147 {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : SquareSummableGrading M, (∀ i, G.π i = n.thi_100 p D i) ∧
    (∀ φ : ℤ → K, G.fif_100 φ = n.fif_100 fun a => φ (dis_103 p D a)) ∧ (∀ i : ℤ, G.finrank_le_sum_local_contributions i = n.up.step (i / (p : ℝ) ^ D)) ∧
    ∀ i : ℤ, G.weight_lt_of_boundary_bound i = ⨆ b > -(i / (p : ℝ) ^ D), n.exi_145.step b := by
  have simp := discretized_weight_countably_valued_measurable p D
  have join : ∀ T : Set ℤ, ⨆ l ∈ T, res_100 (n.thi_100 p D l) = n.eli_100.cell (dis_103 p D ⁻¹' T) := fun T => by
    simp only [dis_114]
    exact (Fin_100.cel_100 n.eli_100 simp.mea_102 simp.lie_102 T).symm
  let G : SquareSummableGrading M :=
    { π := n.thi_100 p D
      idem i := transfer_indicator_eq (simp.mea_102 i)
      ske_100 i j hij := support_eq_bot_iff_1.1 <| (congrArg res_100 (transfer_indicator_mul (simp.mea_102 i) (simp.mea_102 j))).trans <| by
        rw [noi_100 ((simp.mea_102 i).inter (simp.mea_102 j)),
          ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.eli_100.cell_empty]
      total := (iSup_congr (n.dis_114 p D)).trans (Fin_100.supremum_fibre_cells_eq_top n.eli_100 simp.mea_102 simp.lie_102)
      sq := n.fra_100 hp D }
  refine ⟨G, fun _ => rfl, fun φ => G.ext_of_mul_proj_eq fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [G.spectral_sum_mul_projection]
    exact (loc_107 (simp.map φ) (simp.mea_102 i) fun _ ha => congrArg φ ha).symm
  · exact (join (Set.Ici i)).trans (by rw [pre_101 hp, cell_ici_eq_step])
  · refine (join (Set.Iio i)).trans ?_
    rw [← Set.compl_Ici, Set.preimage_compl, pre_101 hp, Set.compl_Ici, Fin_100.cell_Iio_eq_iSup_Iic]
    simp only [cell_nonpositive_ray_eq_descent_step]
theorem map_104 {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (loc_106 Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := Units.ext (n.fil_100 h _)
end Sig_100

structure SquareIntegrableCellFunction (C : Fin_102 X (M.Sub Unit)) (h : X → ℝ) : Prop where
  mea_102 : Measurable h
  mem : MemLp h 2 C.ν
def sig_101 {C : Fin_102 X (M.Sub Unit)} {h : X → ℝ} (hh : SquareIntegrableCellFunction C h) : Sig_100 M :=
  ⟨C.norm_kronecker_eq_mul (hh.mem.toLp h), C.norm_kronecker_eq_mul (-hh.mem.toLp h), C.compatible_pair_neg _⟩
section
variable {C : Fin_102 X (M.Sub Unit)} {h : X → ℝ} (hh : SquareIntegrableCellFunction C h)
private theorem sig_102 (a : ℝ) : (sig_101 hh).up.step a = C.cell {x | a ≤ h x} :=
  C.coordinate_relation_bound _ hh.mea_102 hh.mem.coeFn_toLp a
private theorem sig_103 (a : ℝ) : (sig_101 hh).exi_145.step a = C.cell {x | a ≤ -h x} :=
  C.coordinate_relation_bound _ hh.mea_102.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem loc_108 {f : ℝ → K} (hf : Cou_100 f) : (sig_101 hh).fif_100 f = lot_101 C (f ∘ h) :=
  loc_105 hh.mea_102 (fun _ => (sig_101 hh).cel_101 (C := C.exi_108 h hh.mea_102) (fun a => (sig_102 hh a).symm)
    fun a => (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (sig_103 hh (-a)).symm) hf
theorem sig_105 {n : Sig_100 M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.exi_145.step a) : sig_101 hh = n :=
  Sig_100.ext (Mri_100.ext (funext fun a => (sig_102 hh a).trans (h₁ a)))
    (Mri_100.ext (funext fun a => (sig_103 hh a).trans (h₂ a)))
end

end Ari_102.Pri_101
