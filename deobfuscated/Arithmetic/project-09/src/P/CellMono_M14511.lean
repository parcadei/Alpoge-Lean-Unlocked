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
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨⟨f x, h, x, rfl⟩, rfl⟩, fun ⟨k, e⟩ => e ▸ k.2.1⟩

theorem measurable_preimage_of_countable_range (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [preimage_eq_union_fibers]
  exact .iUnion fun k => hm k

theorem sum_105 (ν : Measure X) [IsFiniteMeasure ν] (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) :=
  summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => by
    rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
    exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [CompleteValuedLattice L] (C : Fin_102 X L)

theorem cell_mono {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.cell_mono_of_ae_le hE hF h.eventuallyLE

theorem cell_iUnion {J : Type} [Countable J] {E : J → Set X} (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  rcases isEmpty_or_nonempty J with _ | _
  · rw [Set.iUnion_of_empty, iSup_of_empty, C.cell_empty]
  · obtain ⟨g, hg⟩ := exists_surjective_nat J
    rw [← hg.iUnion_comp, ← hg.iSup_comp]
    exact C.cell_countable_union fun n => hE (g n)

theorem cel_100 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  refine le_antisymm ?_ (iSup₂_le fun k hk => cell_mono C (hm k) (measurable_preimage_of_countable_range hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  rw [preimage_eq_union_fibers, cell_iUnion C fun k => hm _]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem supremum_fibre_cells_eq_top (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.cell_univ] using (cel_100 C hm hc Set.univ).symm

theorem tendsto_complement_cell_zero (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have mea_102 := measurable_preimage_of_countable_range hm hc
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t h =>
    cell_mono C (mea_102 _) (mea_102 _) (Set.preimage_mono h)
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = C.cell Set.univ := by
    rw [C.cell_univ, ← top_le_iff, ← supremum_fibre_cells_eq_top C hm hc]
    exact iSup_le fun k => le_iSup_of_le {k} (by rw [Finset.coe_singleton])
  have lim := (CompleteValuedLattice.tendsto_val_isup_of_monotone mono).const_sub (C.ν.real Set.univ)
  rw [top, C.val_cell _ .univ, sub_self] at lim
  exact lim.congr fun s => by rw [C.val_cell _ (mea_102 _), C.val_cell _ (mea_102 _).compl, measureReal_compl (mea_102 _)]
end intermediate_field_polynomial_condition_10

theorem measurable_set_induction {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have gen : Real.measurableSpace = .generateFrom (Set.range Set.Ici) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)
  have both : ∀ E, MeasurableSet[.generateFrom (Set.range Set.Ici)] E → P E ∧ P Eᶜ := fun E hE => by
    induction E, hE using MeasurableSpace.generateFrom_induction with
    | hC E mem _ =>
      obtain ⟨a, rfl⟩ := mem
      obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
      refine ⟨Ici a, ?_⟩
      rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim]
      exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic _
    | empty => exact ⟨empty, Set.compl_empty ▸ univ⟩
    | compl E _ h => exact ⟨h.2, (compl_compl E).symm ▸ h.1⟩
    | iUnion E hE h =>
      have mea_102 : ∀ n, MeasurableSet (E n) := fun n => gen.ge _ (hE n)
      refine ⟨iUnion E mea_102 fun n => (h n).1, ?_⟩
      rw [Set.compl_iUnion]
      exact iInter _ (fun n => (mea_102 n).compl) fun n => (h n).2
  exact (both E (gen.le _ hE)).1

section Line
variable {L : Type*} [CompleteValuedLattice L]

theorem cell_eq_of_eq_on_Iic {C C' : Fin_102 ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E :=
  measurable_set_induction (P := fun E => C.cell E = C'.cell E) Ici Iic (by rw [C.cell_empty, C'.cell_empty])
    (by rw [C.cell_univ, C'.cell_univ])
    (fun E hE h => by rw [C.cell_countable_union hE, C'.cell_countable_union hE, iSup_congr h])
    (fun E hE h => by rw [C.cell_iinter hE, C'.cell_iinter hE, iInf_congr h]) hE

theorem cell_Iio_eq_iSup_Iic (C : Fin_102 ℝ L) (a : ℝ) : C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  refine le_antisymm ?_ (iSup₂_le fun b hb => cell_mono C measurableSet_Iic measurableSet_Iio
    (Set.Iic_subset_Iio.2 (neg_lt.1 hb)))
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim, C.cell_countable_union fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (neg_lt_neg (lt n)) (by rw [neg_neg])
end Line

variable {K : Type} [Field K] {M : Fin_101.{0} K} {e φ : M.toint_102.admissible_endomorphisms}

theorem restriction_smul {a : K} (ha : a ≠ 0) (φ : M.toint_102.admissible_endomorphisms) : res_100 (a • φ) = res_100 φ :=
  le_antisymm (int_102.Sub.transform_smul_le a φ ⊤)
    ((congrArg res_100 (inv_smul_smul₀ ha φ)).ge.trans (int_102.Sub.transform_smul_le a⁻¹ (a • φ) ⊤))

theorem ext_100 {J : Type} {π : J → M.toint_102.admissible_endomorphisms} (top : ⨆ j, res_100 (π j) = ⊤) {u v : M.toint_102.admissible_endomorphisms}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← support_eq_bot_iff_1, res_100, ← top, Fin_101.transform_i_sup]
  exact iSup_eq_bot.2 fun j => by rw [← im_real_matrix_mul, sub_mul, h, sub_self, support_eq_bot_iff_1]

theorem tra_110 {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot] {ψ : α → M.toint_102.admissible_endomorphisms}
    (lim : Tendsto (fun n => Fin_101.exi_111 (φ - ψ n)) l (𝓝 0)) (h : ∀ n, S.transform_submodule (ψ n) ≤ T) : S.transform_submodule φ ≤ T := by
  refine Fin_101.le_of_eventually_le_sup_vanishing (T := fun n => res_100 (φ - ψ n)) lim (.of_forall fun n => ?_)
  conv_lhs => rw [← add_sub_cancel (ψ n) φ]
  exact (int_102.Sub.transform_add_le_sup _ _ S).trans (sup_le_sup (h n) (transform_le_restriction _ S))

theorem commute_of_stabilizes_complements (he : e * e = e) (h₁ : Stab φ (res_100 e)) (h₂ : Stab φ (res_100 (1 - e))) : Commute e φ := by
  have image : e * (φ * e) = φ * e := (support_le_iff_idempotent_mul_eq he).1 ((im_real_matrix_mul φ e).trans_le h₁)
  have kernel : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (support_le_iff_idempotent_mul_eq (IsIdempotentElem.one_sub he)).1 ((im_real_matrix_mul φ _).trans_le h₂)
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, image, sub_eq_zero] at kernel
  exact kernel

theorem stable_of_commute (h : Commute e φ) : Stab φ (res_100 e) := by
  rw [Stab, ← im_real_matrix_mul, ← h.eq]
  exact restriction_mul_le_left e φ

theorem sta_103 (C : Fin_102 ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) : Stab φ (C.cell E) := by
  refine measurable_set_induction (P := fun E => Stab φ (C.cell E)) Ici Iic ?_ ?_ (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.cell_empty]
    exact (int_102.Sub.transform_submodule_bot φ).le
  · rw [C.cell_univ]
    exact le_top
  · rw [C.cell_countable_union hE, Stab, Fin_101.transform_i_sup]
    exact iSup_mono h
  · rw [C.cell_iinter hE]
    exact le_iInf fun n => (int_102.Sub.transform_submodule_mono φ (iInf_le _ n)).trans (h n)

end Ari_102.Pri_101.Fin_100
