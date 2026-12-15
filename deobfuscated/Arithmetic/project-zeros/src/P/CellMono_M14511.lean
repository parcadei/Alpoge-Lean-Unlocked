module

public import P.FgAdjoinAndIsTranscendenceBasis_M41338
public import P.ExistsCellMeasureOfSteps_M56375

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.Fin_100
open Ari_102.PrimeLocalAnalysis

section intermediate_field_polynomial_condition_10
variable {X β : Type} [MeasurableSpace X] {f : X → β}

omit [MeasurableSpace X] in
theorem preimage_eq_union_fibers (f : X → β) (T : Set β) :
    f ⁻¹' T = ⋃ k : ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp

theorem measurable_preimage_of_countable_range (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [preimage_eq_union_fibers f T]
  exact .iUnion fun k => hm k.1

theorem sum_105 (ν : Measure X) [IsFiniteMeasure ν]
    (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) := by
  refine summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => ?_
  rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
  exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [CompleteValuedLattice L] (C : Fin_102 X L)

theorem cell_mono {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F :=
  C.cell_mono_of_ae_le hE hF h.eventuallyLE

theorem cell_iUnion {J : Type} [Countable J] {E : J → Set X}
    (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  cases isEmpty_or_nonempty J
  · simp [C.cell_empty]
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  rw [← hg.iUnion_comp E, ← hg.iSup_comp fun j => C.cell (E j)]
  exact C.cell_countable_union fun n => hE (g n)

theorem cel_100 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  refine le_antisymm ?_ (iSup₂_le fun k hk => cell_mono C (hm k) (measurable_preimage_of_countable_range hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [preimage_eq_union_fibers f T, cell_iUnion C fun k : ↥(T ∩ Set.range f) => hm k.1]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem supremum_fibre_cells_eq_top (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.cell_univ] using (cel_100 C hm hc Set.univ).symm

theorem tendsto_complement_cell_zero (hm : ∀ k, MeasurableSet (f ⁻¹' {k}))
    (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have hs := fun s : Finset β => measurable_preimage_of_countable_range hm hc (s : Set β)
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t hst =>
    cell_mono C (hs s) (hs t) (Set.preimage_mono (Finset.coe_subset.2 hst))
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = ⊤ :=
    top_unique ((supremum_fibre_cells_eq_top C hm hc).ge.trans (iSup_le fun k => le_iSup_of_le {k} (by simp)))
  have lim := (CompleteValuedLattice.tendsto_val_isup_of_monotone mono).const_sub (val (⊤ : L))
  rw [top, sub_self] at lim
  refine lim.congr fun s => ?_
  rw [C.val_cell _ (hs s).compl, measureReal_compl (hs s), ← C.val_cell _ (hs s),
    ← C.val_cell _ .univ, C.cell_univ]
end intermediate_field_polynomial_condition_10

theorem measurable_set_induction {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have g := borel_eq_generateFrom_Ici ℝ
  refine (MeasurableSpace.generateFrom_induction _ (fun s _ => P s ∧ P sᶜ) ?_ ?_ ?_ ?_ E
    (g.le E hE)).1
  · rintro _ ⟨a, rfl⟩ -
    obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
    refine ⟨Ici a, ?_⟩
    rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht]
    exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic (u n)
  · exact ⟨empty, by simpa using univ⟩
  · exact fun t _ h => ⟨h.2, by simpa using h.1⟩
  · refine fun s hs h => ⟨iUnion s (fun n => g.ge _ (hs n)) fun n => (h n).1, ?_⟩
    rw [Set.compl_iUnion]
    exact iInter _ (fun n => (g.ge _ (hs n)).compl) fun n => (h n).2

section Line
variable {L : Type*} [CompleteValuedLattice L]

theorem cell_eq_of_eq_on_Iic {C C' : Fin_102 ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E := by
  refine measurable_set_induction (P := fun E => C.cell E = C'.cell E) Ici Iic
    (by rw [C.cell_empty, C'.cell_empty]) (by rw [C.cell_univ, C'.cell_univ])
    (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.cell_countable_union hE, C'.cell_countable_union hE]; exact iSup_congr h
  · rw [C.cell_iinter hE, C'.cell_iinter hE]; exact iInf_congr h

theorem cell_Iio_eq_iSup_Iic (C : Fin_102 ℝ L) (a : ℝ) :
    C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
  refine le_antisymm ?_ (iSup₂_le fun b hb => cell_mono C measurableSet_Iic measurableSet_Iio
    fun x hx => Set.mem_Iio.2 (lt_of_le_of_lt hx (by linarith)))
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht, C.cell_countable_union fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (by linarith [hlt n]) (by simp)
end Line

variable {K : Type} [Field K] {M : Fin_101.{0} K} {e φ : M.toint_102.admissible_endomorphisms}

theorem restriction_smul {a : K} (ha : a ≠ 0) (φ : M.toint_102.admissible_endomorphisms) : res_100 (a • φ) = res_100 φ := by
  refine le_antisymm (int_102.Sub.transform_smul_le a φ (⊤ : M.Sub Unit)) ?_
  have h := int_102.Sub.transform_smul_le a⁻¹ (a • φ) (⊤ : M.Sub Unit)
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h

theorem ext_100 {J : Type} {π : J → M.toint_102.admissible_endomorphisms} (top : ⨆ j, res_100 (π j) = ⊤)
    {u v : M.toint_102.admissible_endomorphisms}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← support_eq_bot_iff_1, res_100, ← top, Fin_101.transform_i_sup]
  simp [← im_real_matrix_mul, sub_mul, h, support_eq_bot_iff_1]

theorem tra_110 {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot]
    {ψ : α → M.toint_102.admissible_endomorphisms} (lim : Tendsto (fun n => Fin_101.exi_111 (φ - ψ n)) l (𝓝 0))
    (h : ∀ n, S.transform_submodule (ψ n) ≤ T) : S.transform_submodule φ ≤ T := by
  refine Fin_101.le_of_eventually_le_sup_vanishing (T := fun n => res_100 (φ - ψ n)) (by simpa only [neg_lt_multiplier_im] using lim)
    (.of_forall fun n => (add_sub_cancel (ψ n) φ ▸ int_102.Sub.transform_add_le_sup (ψ n) (φ - ψ n) S).trans
      (sup_le_sup (h n) (transform_le_restriction _ _)))

theorem commute_of_stabilizes_complements (he : e * e = e) (h₁ : Stab φ (res_100 e)) (h₂ : Stab φ (res_100 (1 - e))) :
    Commute e φ := by
  have a := (support_le_iff_idempotent_mul_eq he).1 ((im_real_matrix_mul φ e).trans_le h₁)
  have b := (support_le_iff_idempotent_mul_eq (IsIdempotentElem.one_sub he)).1 ((im_real_matrix_mul φ (1 - e)).trans_le h₂)
  calc e * φ = e * (φ * e) + (φ * (1 - e) - (1 - e) * (φ * (1 - e))) := by noncomm_ring
    _ = φ * e := by rw [b, sub_self, add_zero, a]

theorem stable_of_commute (h : Commute e φ) : Stab φ (res_100 e) := by
  show (res_100 e).transform_submodule φ ≤ res_100 e
  rw [← im_real_matrix_mul, ← h.eq]
  exact restriction_mul_le_left e φ

theorem sta_103 (C : Fin_102 ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) :
    Stab φ (C.cell E) := by
  refine measurable_set_induction (P := fun E => Stab φ (C.cell E)) Ici Iic
    (by rw [Stab, C.cell_empty]; exact (int_102.Sub.transform_submodule_bot φ).le)
    (by rw [Stab, C.cell_univ]; exact le_top)
    (fun E hE h => by rw [Stab, C.cell_countable_union hE, Fin_101.transform_i_sup]; exact iSup_mono h)
    (fun E hE h => by
      rw [Stab, C.cell_iinter hE]
      exact le_iInf fun n => (int_102.Sub.transform_submodule_mono φ (iInf_le _ n)).trans (h n)) hE

end Ari_102.Pri_101.Fin_100
