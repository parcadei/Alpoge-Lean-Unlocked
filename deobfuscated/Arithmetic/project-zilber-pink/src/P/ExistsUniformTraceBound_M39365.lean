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
variable {K : Type} [Field K] {M M' : Fin_101.{0} K} {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y]

structure Cou_100 {β : Type} (f : X → β) : Prop where
  mea_102 : ∀ k, MeasurableSet (f ⁻¹' {k})
  lie_102 : (Set.range f).Countable
namespace Cou_100
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem homogeneous_vanishing_degree_bound (hf : Cou_100 f) (T : Set β) : MeasurableSet (f ⁻¹' T) := by
  exact Fin_100.measurable_preimage_of_countable_range hf.mea_102 hf.lie_102 T
theorem const (k : β) : Cou_100 fun _ : X => k := by
  exact ⟨fun k' => by by_cases h : k = k' <;> simp [Set.preimage, h],
    (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : Cou_100 f) {h : Y → X} (hh : Measurable h) : Cou_100 (f ∘ h) := by
  exact ⟨fun k => hh (hf.mea_102 k), hf.lie_102.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : Cou_100 f) (φ : β → γ) : Cou_100 fun x => φ (f x) := by
  exact ⟨fun k => hf.homogeneous_vanishing_degree_bound (φ ⁻¹' {k}), (hf.lie_102.image φ).mono (Set.range_comp φ f).le⟩
private theorem exi_114 (hf : Cou_100 f) (hg : Cou_100 g) : Cou_100 fun x => (f x, g x) := by
  refine ⟨fun k => ?_, (hf.lie_102.prod hg.lie_102).mono (Set.range_pair_subset f g)⟩
  rw [← Prod.mk.eta (p := k), ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
  exact (hf.mea_102 _).inter (hg.mea_102 _)
private theorem ideal_morphism_transport {g : X → β} (hf : Cou_100 f) (h : f = g) : Cou_100 g := h ▸ hf
theorem map₂ (hf : Cou_100 f) (hg : Cou_100 g) (φ : β → γ → δ) : Cou_100 fun x => φ (f x) (g x) := by
  exact (hf.exi_114 hg).map fun p => φ p.1 p.2
theorem van_100 {h : X → ℤ} (hh : Measurable h) : Cou_100 h := by
  exact ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem ind_100 {E : Set X} (hE : MeasurableSet E) : Cou_100 (E.indicator (1 : X → K)) := by
  exact ((van_100 (measurable_one.indicator hE)).map (Int.cast : ℤ → K)).ideal_morphism_transport
    (funext fun x => by by_cases hx : x ∈ E <;> simp [hx])
end Cou_100

section Cell
variable (C : Fin_102 X (M.Sub Unit))
private theorem exists_ultralimit_functional {e : Set X → Moc_101 M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → res_100 (e E) = C.cell E) {f : X → K} (hf : Cou_100 f) :
    ∃ u : Moc_101 M, (∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E) ∧
      Tendsto (fun s : Finset K => Fin_101.exi_111 (∑ k ∈ s, k • e (f ⁻¹' {k}) - u)) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := Fin_101.exi_132 (fun k => k • e (f ⁻¹' {k}))
    ((Fin_100.sum_105 C.ν hf.mea_102).of_nonneg_of_le (fun _ => Fin_101.rel_100 _) fun k =>
      (Fin_101.ratio_multiplier_mono (int_102.Sub.transform_smul_le k _ ⊤)).trans_eq
        ((congrArg Fin_101.eta_100 (image _ (hf.mea_102 k))).trans (C.val_cell _ (hf.mea_102 k))))
  refine ⟨u, fun k E hE hk => sub_eq_zero.1 (eq_zero_of_eventual_rank_bound hu ((eventually_ge_atTop {k}).mono
      fun s hs => ?_)),
    hu⟩
  have fib : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (hs (Finset.mem_singleton_self k)) fun j _
        hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.mea_102 k) hE, (Set.inter_eq_right (s := f ⁻¹' {k})).2 hk]
    rw [smul_mul_assoc, ← inter _ _ (hf.mea_102 j) hE, Set.eq_empty_of_forall_notMem (s := f ⁻¹' {j}
        ∩ E) fun x hx =>
      hj ((show f x = j from hx.1).symm.trans (hk x hx.2)), support_eq_bot_iff_1.1 ((image ∅ .empty).trans
          C.cell_empty),
      _root_.smul_zero]
  rw [← fib, ← sub_mul]
  exact (Fin_101.rank_mul_le_both _ _).1.trans (le_of_eq (by rw [← neg_sub, Fin_101.minor_rank_neg]))
theorem exists_measurable_function_transfer : ∃ F : (X → K) → Moc_101 M, F 1 = 1 ∧
    (∀ f g, Cou_100 f → Cou_100 g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, Cou_100 f → F (a • f) = a • F f) ∧
    (∀ f, Cou_100 f → res_100 (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ Cou_100 f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := Fin_101.exists_multiplicative_probability C
  let F : (X → K) → Moc_101 M := fun f => if hf : Cou_100 f then (exists_ultralimit_functional C inter image hf).choose
      else 0
  have sp : ∀ {β : Type} {q : X → β} (hq : Cou_100 q) (φ : β → K) b,
      F (fun x => φ (q x)) * e (q ⁻¹' {b}) = φ b • e (q ⁻¹' {b}) := @fun _ q hq φ b => by
    simp only [F, dif_pos (hq.map φ)]
    exact (exists_ultralimit_functional C inter image (hq.map φ)).choose_spec.1 _ _ (hq.mea_102 b) fun x hx => congrArg
        φ (show q x = b from hx)
  have top : ∀ {β : Type} {q : X → β}, Cou_100 q → ⨆ k, res_100 (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.mea_102 k)).trans (Fin_100.supremum_fibre_cells_eq_top C hq.mea_102 hq.lie_102)
  refine ⟨F, by simpa [univ, Pi.one_def] using sp (Cou_100.const (X := X) ()) (fun _ => (1 : K)) (),
    fun f g hf hg => ⟨Fin_100.ext_100 (top (hf.exi_114 hg)) fun k => ?_,
        Fin_100.ext_100 (top (hf.exi_114 hg)) fun k => ?_⟩,
    fun a f hf => Fin_100.ext_100 (top hf) fun k => ?_, fun f hf => ?_, fun f hf =>
        dif_neg hf⟩
  · erw [sp (hf.exi_114 hg) fun p => p.1 * p.2, mul_assoc, sp (hf.exi_114 hg) Prod.snd, mul_smul_comm,
      sp (hf.exi_114 hg) Prod.fst, smul_smul, mul_comm k.2]
  · erw [sp (hf.exi_114 hg) fun p => p.1 + p.2, add_mul, sp (hf.exi_114 hg) Prod.fst, sp (hf.exi_114 hg)
      Prod.snd, add_smul]
  · erw [sp hf (a • ·), smul_mul_assoc, sp hf fun c => c, smul_smul, smul_eq_mul]
  have hN := (hf.mea_102 0).compl
  have cut : ∀ k, e (f ⁻¹' {0})ᶜ * e (f ⁻¹' {k}) = if k = 0 then 0 else e (f ⁻¹' {k}) := fun k => by
    rw [← inter _ _ hN (hf.mea_102 k)]
    split_ifs with h
    · rw [h, Set.compl_inter_self]
      exact support_eq_bot_iff_1.1 ((image _ .empty).trans C.cell_empty)
    · rw [Set.inter_eq_right.2 ((Set.disjoint_singleton.2 h).preimage f).subset_compl_right]
  have s := sp hf fun c => c
  have h1 : F f = e (f ⁻¹' {0})ᶜ * F f := Fin_100.ext_100 (top hf) fun k => by
    rw [s, mul_assoc, s, mul_smul_comm, cut]
    split_ifs with h <;> simp [h]
  have h2 : e (f ⁻¹' {0})ᶜ = F f * F fun x => (f x)⁻¹ := Fin_100.ext_100 (top hf) fun k
      => by
    rw [cut, mul_assoc, sp hf fun c => c⁻¹, mul_smul_comm, s, smul_smul]
    split_ifs with h <;> simp [h]
  exact le_antisymm (h1 ▸ (restriction_mul_le_left _ _).trans (image _ hN).le) ((image _ hN).ge.trans (h2 ▸
      restriction_mul_le_left _ _))
def lot_101 (f : X → K) : Moc_101 M := (exists_measurable_function_transfer C).choose f
variable {C} {f g : X → K}
theorem local_transfer_one : lot_101 C 1 = 1 := by
  exact (exists_measurable_function_transfer C).choose_spec.1
theorem countable_transform_mul (hf : Cou_100 f) (hg : Cou_100 g) : lot_101 C (f * g) = lot_101 C f * lot_101 C g := by
  exact ((exists_measurable_function_transfer C).choose_spec.2.1 f g hf hg).1
theorem local_transfer_add (hf : Cou_100 f) (hg : Cou_100 g) : lot_101 C (f + g) = lot_101 C f + lot_101 C g := by
  exact ((exists_measurable_function_transfer C).choose_spec.2.1 f g hf hg).2
theorem local_transfer_smul (a : K) (hf : Cou_100 f) : lot_101 C (a • f) = a • lot_101 C f := by
  exact (exists_measurable_function_transfer C).choose_spec.2.2.1 a f hf
theorem local_transfer_range_eq_support_cell (hf : Cou_100 f) : res_100 (lot_101 C f) = C.cell {x | f x ≠ 0} := by
  exact (exists_measurable_function_transfer C).choose_spec.2.2.2.1 f hf
private theorem lot_100 (hf : ¬ Cou_100 f) : lot_101 C f = 0 := by
  exact (exists_measurable_function_transfer C).choose_spec.2.2.2.2 f hf
private theorem eq_of_complement_restriction {p q : Moc_101 M} (hq : q * q = q) (h₁ : res_100 p = res_100 q) (h₂ : res_100 (1 - p) = res_100 (1
    - q)) :
    p = q := by
  have a := (support_le_iff_idempotent_mul_eq hq).1 h₁.le
  have b := (support_le_iff_idempotent_mul_eq (IsIdempotentElem.one_sub hq)).1 h₂.le
  rw [sub_mul, one_mul, mul_sub, mul_one, a] at b
  exact (sub_eq_zero.1 (sub_eq_self.1 b)).symm
theorem loc_110 (hf : Cou_100 f) (hg : Cou_100 g) : Fin_101.exi_111 (lot_101 C f - lot_101 C g) = C.ν.real {x | f
    x ≠ g x} := by
  have hfg : Cou_100 (f - g) := (hf.map₂ hg (· - ·)).ideal_morphism_transport rfl
  rw [show lot_101 C f - lot_101 C g = lot_101 C (f - g) by rw [sub_eq_iff_eq_add, ← local_transfer_add hfg hg,
                                                             sub_add_cancel], ← neg_lt_multiplier_im,
    local_transfer_range_eq_support_cell hfg, ← Fin_101.val_eq_ratio_multiplier, C.val_cell {x | (f - g) x ≠ 0} (hfg.homogeneous_vanishing_degree_bound {0}ᶜ)]
  simp [sub_eq_zero]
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
  rw [sub_eq_iff_eq_add, ← local_transfer_add (.ind_100 hE.compl) (.ind_100 hE),
      Set.indicator_compl_add_self, local_transfer_one]
private theorem noi_100 (hE : MeasurableSet E) : res_100 (lot_101 C (E.indicator (1 : X → K))) = C.cell E
    := by
  rw [local_transfer_range_eq_support_cell (.ind_100 hE)]
  congr 1; ext x
  by_cases hx : x ∈ E <;> simp [hx]
private theorem loc_107 (hf : Cou_100 f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    lot_101 C f * lot_101 C (E.indicator 1) = k • lot_101 C (E.indicator 1) := by
  rw [← countable_transform_mul hf (.ind_100 hE), ← local_transfer_smul _ (.ind_100 hE)]
  congr 1; funext x
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem eqo_104 {β : Type} {q : X → β} (hq : Cou_100 q) {u v : Moc_101 M}
    (h : ∀ k, u * lot_101 C ((q ⁻¹' {k}).indicator 1) = v * lot_101 C ((q ⁻¹' {k}).indicator 1)) : u = v
        := by
  exact Fin_100.ext_100 ((iSup_congr fun k => noi_100 (hq.mea_102 k)).trans
    (Fin_100.supremum_fibre_cells_eq_top C hq.mea_102 hq.lie_102)) h
end h_arg_8376

private theorem tra_121 (hf : Cou_100 f) {S T : M.Sub Unit}
    (h : ∀ k, S.transform_submodule (lot_101 C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.transform_submodule (lot_101 C f) ≤ T := by
  obtain ⟨u, hu, lim⟩ := exists_ultralimit_functional C (fun E F hE hF => (transfer_indicator_mul hE hF).symm) (fun _ h => noi_100
      h) hf
  obtain rfl : u = lot_101 C f := eqo_104 hf fun k => by
    rw [hu k _ (hf.mea_102 k) fun _ => id, loc_107 hf (hf.mea_102 k) fun _ => id]
  exact Fin_100.tra_110 (lim.congr fun s => by rw [← Fin_101.minor_rank_neg, neg_sub]) fun s =>
    int_102.Sub.transform_sum_le fun k _ => (int_102.Sub.transform_smul_le k _ S).trans (h k)
private theorem com_114 {S : M.Sub Unit} :
    C.filtration_pair_compatible_1 S ↔ ∀ E, MeasurableSet E → Stab (lot_101 C (E.indicator 1)) S := by
  obtain ⟨e, univ, -, union, image, the_104⟩ := Fin_101.exists_multiplicative_probability C
  rw [the_104 S]
  refine forall₂_congr fun E hE => iff_of_eq (congrArg (fun φ => int_102.Sub.transform_submodule φ S ≤ S) (eq_of_complement_restriction
      (transfer_indicator_eq hE) ?_ ?_))
  · rw [noi_100 hE]
    exact image E hE
  · rw [one_sub_transfer_indicator hE, noi_100 hE.compl, ← univ, ← Set.union_compl_self E, union _ _ hE hE.compl
      disjoint_compl_right,
      add_sub_cancel_left]
    exact image _ hE.compl
theorem tra_127 {S : M.Sub Unit} (hS : C.filtration_pair_compatible_1 S) (f : X → K) : Stab (lot_101 C f) S := by
  by_cases hf : Cou_100 f
  · exact tra_121 hf fun k => com_114.1 hS _ (hf.mea_102 k)
  · exact lot_100 hf ▸ Stab.exists_bounded_local_ideal_expansion S
theorem com_127 {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (lot_101 C (E.indicator 1))
    S) : C.filtration_pair_compatible_1 S := by
  exact com_114.2 h
private theorem loc_102 {φ : Moc_101 M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (lot_101 C f) φ := by
  by_cases hf : Cou_100 f
  · refine eqo_104 (C := C) hf fun k => ?_
    have hk := hf.mea_102 k
    have c : Commute (lot_101 C ((f ⁻¹' {k}).indicator 1)) φ := Fin_100.commute_of_stabilizes_complements
        (transfer_indicator_eq hk)
      (by rw [noi_100 hk]; exact h _ hk) (by rw [one_sub_transfer_indicator hk, noi_100 hk.compl]; exact h _
                                              hk.compl)
    rw [mul_assoc, ← c.eq, ← mul_assoc, loc_107 hf hk fun _ => id, mul_assoc φ,
      loc_107 hf hk fun _ => id, smul_mul_assoc, mul_smul_comm, c.eq]
  · exact lot_100 hf ▸ Commute.zero_left φ
private theorem map_107 (ψ : Moc_101 M →ₐ[K] Moc_101 M') {C' : Fin_102 Y (M'.Sub Unit)} {h : Y → X} (hh :
    Measurable h)
    (cell : ∀ E, MeasurableSet E → res_100 (ψ (lot_101 C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf :
        Cou_100 f) :
    ψ (lot_101 C f) = lot_101 C' (f ∘ h) := by
  have ind : ∀ E, MeasurableSet E → ψ (lot_101 C (E.indicator 1)) = lot_101 C' ((h ⁻¹' E).indicator 1) :=
      fun E hE =>
    eq_of_complement_restriction (transfer_indicator_eq (hh hE)) (by rw [cell E hE, noi_100 (hh hE)]) (by
      rw [one_sub_transfer_indicator (hh hE), noi_100 (hh hE).compl, ← Set.preimage_compl, ← cell _ hE.compl, ←
          one_sub_transfer_indicator hE,
        map_sub, map_one])
  refine eqo_104 (C := C') (hf.comp hh) fun k => ?_
  erw [← ind _ (hf.mea_102 k)]
  rw [← map_mul,
    loc_107 hf (hf.mea_102 k) fun _ => id, map_smul, ind _ (hf.mea_102 k),
    loc_107 (hf.comp hh) (hh (hf.mea_102 k)) fun _ => id]
theorem tra_104 {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (mea_102 : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, MatrixNormScaling (lot_101 C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : MatrixNormScaling (lot_101 C f) x y c := by
  have hle := MeasurableSpace.generateFrom_le mea_102
  refine fun a => tra_121 ⟨fun k => hle _ (hf' k), hf⟩ fun k => ?_
  choose A hA lt using fun n : ℕ => exists_measure_symmDiff_lt_of_generateFrom_isSetRing (mα :=
      .generateFrom 𝒜)
    (μ := C.ν.trim hle) ring ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2
        univ, by simp⟩ rfl
    (hf' k) (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n)))
  refine Fin_100.tra_110 (squeeze_zero
    (fun _ => Fin_101.rel_100 _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat) fun n => h
        _ (hA n) a
  rw [loc_110 (.ind_100 (hle _ (hf' k))) (.ind_100 (mea_102 _ (hA n)))]
  refine (measureReal_mono (μ := C.ν) (show _ ⊆ symmDiff (A n) _ from fun z hz => ?_)).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ((trim_measurableSet_eq hle
      ((MeasurableSpace.measurableSet_generateFrom (hA n)).symmDiff (hf' k))).symm.trans_lt (lt
          n)).le)
  by_cases h1 : z ∈ f ⁻¹' {k} <;> by_cases h2 : z ∈ A n <;> simp [Set.mem_symmDiff, h1, h2] at hz ⊢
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
  obtain ⟨C₀, cell, the_104⟩ := comm.exists_cell_measure_of_steps
  let C := C₀.exi_108 (fun p => p ()) (measurable_pi_apply ())
  have law : C.ν = n.up.exists_computable_theta_level :=
    (Mri_100.mee_100 n.up fun a => by rw [← (cell () a).1]; exact (C.val_cell _
                                       measurableSet_Ici).symm).symm
  have mem : MemLp (fun a : ℝ => a) 2 C.ν := by rw [law]; exact Mri_100.mem_lp_two_id n.up
  refine ⟨C, law, fun a => ⟨(cell () a).1, (congrArg C₀.cell (Set.ext fun _ => le_neg.symm)).trans
      (cell () a).2⟩,
    fun S => ⟨fun h => ?_, fun h E hE => the_104 S (fun _ => h) _ (measurable_pi_apply () hE)⟩⟩
  have k := (C.com_101 S).1 h (mem.toLp _)
  rwa [Mri_100.ext (funext fun a => (C.coordinate_relation_bound _ measurable_id mem.coeFn_toLp a).trans (cell () a).1),
    Mri_100.ext (funext fun a => (C.coordinate_relation_bound _ measurable_id.neg ((Lp.coeFn_neg _).trans
        mem.coeFn_toLp.neg) a).trans
      (cell () a).2)] at k
def eli_100 : Fin_102 ℝ (M.Sub Unit) := n.exists_cell_measure_of_steps.choose
private theorem cell_ici_eq_step (a : ℝ) : n.eli_100.cell (Set.Ici a) = n.up.step a := by
  exact (n.exists_cell_measure_of_steps.choose_spec.2.1 a).1
private theorem cell_nonpositive_ray_eq_descent_step (a : ℝ) : n.eli_100.cell (Set.Iic (-a)) = n.exi_145.step a := by
  exact (n.exists_cell_measure_of_steps.choose_spec.2.1 a).2
private theorem cell_iic_eq_neg_step (a : ℝ) : n.eli_100.cell (Set.Iic a) = n.exi_145.step (-a) := by
  simpa using n.cell_nonpositive_ray_eq_descent_step (-a)
private theorem compatibility_elimination_iff {S : M.Sub Unit} : n.eli_100.filtration_pair_compatible_1 S ↔ n.filtration_pair_compatible_1 S := by
  exact n.exists_cell_measure_of_steps.choose_spec.2.2 S
private theorem cel_101 {C : Fin_102 ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (exi_145 : ∀ a, C.cell (Set.Iic a) = n.exi_145.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) :
             n.eli_100.cell E = C.cell E := by
  exact Fin_100.cell_eq_of_eq_on_Iic (fun a => (n.cell_ici_eq_step a).trans (up a).symm)
    (fun a => (n.cell_iic_eq_neg_step a).trans (exi_145 a).symm) hE
def fif_100 (f : ℝ → K) : Moc_101 M := lot_101 n.eli_100 f
def com_120 (φ : Moc_101 M) : Prop := ∀ f, Commute (n.fif_100 f) φ
def map {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (n : Sig_100 M) : Sig_100 M' :=
  ⟨induced_element_map h n.up, induced_element_map h n.exi_145, Fin_101.compatible_pair_map_iff _ _ n.adj_100⟩
theorem fil_100 {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (f : ℝ → K) :
    loc_106 Φ (n.fif_100 f) = (n.map h).fif_100 f := by
  by_cases hf : Cou_100 f
  · refine map_107 (loc_106 Φ) measurable_id (fun E hE => ?_) hf
    rw [res_100, ← Φ.app_top, ← transform_submodule_naturality, ← res_100, noi_100 hE]
    exact ((n.map h).cel_101 (C := n.eli_100.map_cell_measure (Φ.app Unit) (h Unit)) (fun a => congrArg _
        (n.cell_ici_eq_step a))
      (fun a => congrArg _ (n.cell_iic_eq_neg_step a)) hE).symm
  · simp only [fif_100, lot_100 hf, map_zero]
theorem fam_101 (f : ℝ → K) : n.exi_106.fif_100 f = n.fif_100 fun a => f (-a) := by
  by_cases hf : Cou_100 f
  · exact map_107 (AlgHom.id K (Moc_101 M)) measurable_neg (fun E hE => (noi_100 hE).trans <|
      n.exi_106.cel_101 (C := n.eli_100.exi_108 _ measurable_neg)
      (fun a => (congrArg n.eli_100.cell (Set.neg_Ici a)).trans (n.cell_nonpositive_ray_eq_descent_step a))
      (fun a => (congrArg n.eli_100.cell (Set.neg_Iic a)).trans (n.cell_ici_eq_step _)) hE) hf
  · rw [fif_100, fif_100, lot_100 hf, lot_100 fun h => hf (by simpa [Function.comp_def] using h.comp
                                                               measurable_neg)]
theorem restrict_indicator_eq_up_step (a : ℝ) : res_100 (n.fif_100 ((Set.Ici a).indicator 1)) = n.up.step a := by
  exact (noi_100 measurableSet_Ici).trans (n.cell_ici_eq_step a)
theorem restrict_indicator_eq_step (a : ℝ) : res_100 (n.fif_100 ((Set.Iic (-a)).indicator 1)) = n.exi_145.step a := by
  exact (noi_100 measurableSet_Iic).trans (n.cell_nonpositive_ray_eq_descent_step a)
variable {n m}
theorem sta_104 {S : M.Sub Unit} (h : n.filtration_pair_compatible_1 S) (f : ℝ → K) : Stab (n.fif_100 f) S := by
  exact tra_127 (n.compatibility_elimination_iff.2 h) f
theorem exi_121 {φ : Moc_101 M} : n.com_120 φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.exi_145.step a) :=
    by
  refine ⟨fun h => ⟨fun a => n.restrict_indicator_eq_up_step a ▸ Fin_100.stable_of_commute (h _),
    fun a => n.restrict_indicator_eq_step a ▸ Fin_100.stable_of_commute (h _)⟩, fun h f =>
    loc_102 (fun E hE => Fin_100.sta_103 n.eli_100 (fun a => ?_) (fun a => ?_) hE) f⟩
  · exact n.cell_ici_eq_step a ▸ h.1 a
  · exact n.cell_iic_eq_neg_step a ▸ h.2 _
theorem compatible_weighted_locus (h : n.weighted_witt_matrix_condition m.up) (h' : n.weighted_witt_matrix_condition m.exi_145) (f : ℝ → K) : n.com_120 (m.fif_100 f) := by
  have k := m.adj_100.weighted_matrix_conditions_1 n.adj_100 h h'
  exact exi_121.2 ⟨fun a => sta_104 (n := m) (k.1 a) f, fun a => sta_104 (n := m) (k.2 a) f⟩
theorem com_120.mul {φ ψ : Moc_101 M} (h : n.com_120 φ) (h' : n.com_120 ψ) : n.com_120 (φ * ψ) := by
  exact fun f => (h f).mul_right (h' f)
theorem com_120.exi_104 {u : (Moc_101 M)ˣ} (h : n.com_120 u.1) : n.com_120 u⁻¹.1 := by
  exact fun f => (h f).units_inv_right
theorem com_120.coo_107 {φ : Moc_101 M} (h : n.com_120 φ) {S : M.Sub Unit} (hS : n.filtration_pair_compatible_1 S) : n.filtration_pair_compatible_1
    (S.transform_submodule φ) := by
  refine n.compatibility_elimination_iff.1 (com_127 fun E hE => ?_)
  rw [Stab, ← int_102.Sub.transform_submodule_mul]
  erw [(h (E.indicator 1)).eq]
  rw [int_102.Sub.transform_submodule_mul]
  exact int_102.Sub.transform_submodule_mono φ (com_114.1 (n.compatibility_elimination_iff.2 hS) E hE)
theorem com_120.the_104 {u : (Moc_101 M)ˣ} (h : n.com_120 u.1) {x : M.F} (hx : n.weighted_witt_matrix_condition x) : n.weighted_witt_matrix_condition (unit_action_hom u •
    x) := by
  exact fun a => h.coo_107 (hx a)
theorem _root_.Ari_102.Pri_101.uni_112 {u : (Moc_101 M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) :
    unit_action_hom u • x = x := by
  exact Mri_100.ext (funext fun a => by rw [scalar_action_transforms_filtration_steps, ← step_transform, fixed_of_stabilizes_steps h])
variable (n)
def _root_.Ari_102.Pri_101.dis_103 (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem discretized_weight_countably_valued_measurable (p D : ℕ) : Cou_100 (dis_103 p D) := by
  exact .van_100 (measurable_id.mul_const _).floor
theorem fam_100 (p D : ℕ) (s t : Kˣ) : (n.fif_100 fun a => ((s * t : Kˣ) : K) ^ dis_103 p D a) =
    (n.fif_100 fun a => (s : K) ^ dis_103 p D a) * n.fif_100 fun a => (t : K) ^ dis_103 p D a := by
  have hs : ∀ u : Kˣ, Cou_100 fun a => (u : K) ^ dis_103 p D a := fun u => ((discretized_weight_countably_valued_measurable p D).map fun i =>
      (u : K) ^ i).ideal_morphism_transport rfl
  simp only [fif_100, Units.val_mul, mul_zpow]
  exact countable_transform_mul (hs s) (hs t)
theorem wei_117 (p D : ℕ) : (n.fif_100 fun a => ((1 : Kˣ) : K) ^ dis_103 p D a) = 1 := by
  simp only [Units.val_one, one_zpow]
  exact local_transfer_one
def tor (p D : ℕ) : Kˣ →* (Moc_101 M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.fif_100 fun a => (t : K) ^ dis_103 p D a
    map_one' := n.wei_117 p D
    map_mul' := n.fam_100 p D }
theorem tor_fst (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.fif_100 fun a => (t : K) ^ dis_103 p D a := rfl
def thi_100 (p D : ℕ) (i : ℤ) : Moc_101 M := n.fif_100 ({a | dis_103 p D a = i}.indicator 1)
private theorem pre_101 {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    dis_103 p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := by
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)) D
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, dis_103, Int.le_floor, div_le_iff₀ pos]
private theorem dis_114 (p D : ℕ) (i : ℤ) : res_100 (n.thi_100 p D i) = n.eli_100.cell (dis_103 p D ⁻¹' {i}) := by
  exact noi_100 ((discretized_weight_countably_valued_measurable p D).mea_102 i)
private theorem fra_100 {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * Fin_101.eta_100 (res_100 (n.thi_100 p D i)) := by
  have hs := discretized_weight_countably_valued_measurable p D
  refine (Mri_100.summable_sq_step_difference n.up (inv_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp))
      D))).congr fun i => ?_
  rw [← Fin_101.val_eq_ratio_multiplier, dis_114, show dis_103 p D ⁻¹' {i} = dis_103 p D ⁻¹' Set.Ici i \ dis_103 p D ⁻¹' Set.Ici
      (i + 1) by
      ext; simp; omega,
    n.eli_100.val_cell _ ((hs.homogeneous_vanishing_degree_bound _).diff (hs.homogeneous_vanishing_degree_bound _)),
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (hs.homogeneous_vanishing_degree_bound _),
    ← n.eli_100.val_cell _ (hs.homogeneous_vanishing_degree_bound _), ← n.eli_100.val_cell _ (hs.homogeneous_vanishing_degree_bound _), pre_101 hp,
    pre_101 hp, n.cell_ici_eq_step, n.cell_ici_eq_step, div_eq_mul_inv, div_eq_mul_inv]
theorem exi_147 {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : SquareSummableGrading M, (∀ i, G.π i = n.thi_100 p D i) ∧
    (∀ φ : ℤ → K, G.fif_100 φ = n.fif_100 fun a => φ (dis_103 p D a)) ∧ (∀ i : ℤ, G.finrank_le_sum_local_contributions i = n.up.step (i / (p :
        ℝ) ^ D)) ∧
    ∀ i : ℤ, G.weight_lt_of_boundary_bound i = ⨆ b > -(i / (p : ℝ) ^ D), n.exi_145.step b := by
  have hs := discretized_weight_countably_valued_measurable p D
  have sup : ∀ T, ⨆ l ∈ T, res_100 (n.thi_100 p D l) = n.eli_100.cell (dis_103 p D ⁻¹' T) := fun T =>
    (iSup_congr fun l => iSup_congr fun _ => n.dis_114 p D l).trans
      (Fin_100.cel_100 n.eli_100 hs.mea_102 hs.lie_102 T).symm
  let G : SquareSummableGrading M := ⟨n.thi_100 p D, fun i => transfer_indicator_eq (hs.mea_102 i), fun i j hij =>
    by erw [← support_eq_bot_iff_1, transfer_indicator_mul (hs.mea_102 i) (hs.mea_102 j), noi_100 ((hs.mea_102 i).inter (hs.mea_102 j)),
      ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.eli_100.cell_empty],
    (iSup_congr fun i => n.dis_114 p D i).trans (Fin_100.supremum_fibre_cells_eq_top n.eli_100 hs.mea_102 hs.lie_102),
    n.fra_100 hp D⟩
  refine ⟨G, fun _ => rfl, fun φ => G.ext_of_mul_proj_eq fun i => (G.spectral_sum_mul_projection φ i).trans
    (loc_107 (hs.map φ) (hs.mea_102 i) fun a ha => congrArg φ (show dis_103 p D a = i from
        ha)).symm, fun i => (sup (Set.Ici i)).trans ?_,
    fun i => (sup (Set.Iio i)).trans ?_⟩
  · rw [pre_101 hp, n.cell_ici_eq_step]
  · rw [← Set.compl_Ici, Set.preimage_compl, pre_101 hp, Set.compl_Ici]
    exact (Fin_100.cell_Iio_eq_iSup_Iic n.eli_100 _).trans (iSup_congr fun b => iSup_congr fun _ =>
        n.cell_nonpositive_ray_eq_descent_step b)
theorem map_104 {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (loc_106 Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := by
  exact Units.ext (n.fil_100 h _)
end Sig_100

structure SquareIntegrableCellFunction (C : Fin_102 X (M.Sub Unit)) (h : X → ℝ) : Prop where
  mea_102 : Measurable h
  mem : MemLp h 2 C.ν
def sig_101 {C : Fin_102 X (M.Sub Unit)} {h : X → ℝ} (hh : SquareIntegrableCellFunction C h) : Sig_100 M :=
  ⟨C.norm_kronecker_eq_mul (hh.mem.toLp h), C.norm_kronecker_eq_mul (-hh.mem.toLp h), C.compatible_pair_neg _⟩
section
variable {C : Fin_102 X (M.Sub Unit)} {h : X → ℝ} (hh : SquareIntegrableCellFunction C h)
private theorem sig_102 (a : ℝ) : (sig_101 hh).up.step a = C.cell {x | a ≤ h x} := by
  exact C.coordinate_relation_bound _ hh.mea_102 hh.mem.coeFn_toLp a
private theorem sig_103 (a : ℝ) : (sig_101 hh).exi_145.step a = C.cell {x | a ≤ -h x} := by
  exact C.coordinate_relation_bound _ hh.mea_102.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem loc_108 {f : ℝ → K} (hf : Cou_100 f) : (sig_101 hh).fif_100 f = lot_101 C (f ∘ h) := by
  refine map_107 (AlgHom.id K (Moc_101 M)) hh.mea_102 (fun E hE => (noi_100 hE).trans <| (sig_101 hh).cel_101
    (C := C.exi_108 h hh.mea_102) (fun a => (sig_102 hh a).symm) (fun a => ?_) hE) hf
  exact (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (sig_103 hh (-a)).symm
theorem sig_105 {n : Sig_100 M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.exi_145.step a) : sig_101 hh = n := by
  exact Sig_100.ext (Mri_100.ext (funext fun a => (sig_102 hh a).trans (h₁ a)))
    (Mri_100.ext (funext fun a => (sig_103 hh a).trans (h₂ a)))
end

end Ari_102.Pri_101
