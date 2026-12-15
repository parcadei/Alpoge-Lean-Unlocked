module

public import P.ExistsUniformTraceBound_M39365

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace Ari_102.Pri_101.IntegerFiltration
variable {K : Type} [Field K] {X : Type} [mem_span_variables_of_constant_coeff_zero : MeasurableSpace X]

structure Closed_1 (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, Cou_100 f → Cou_100 g → P f → P g → P (f + g)
  mul : ∀ f g, Cou_100 f → Cou_100 g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, Cou_100 f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), Cou_100 f → (∀ n, Cou_100 (g n)) → (∀ n, P (g n)) →
    (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace Closed_1
variable {P : (X → K) → Prop} (h : Closed_1 P) {E F : Set X}
include h

theorem exists_bounded_local_ideal_expansion : P 0 := by
  simpa using h.smul 0 1 (.const 1) h.one

theorem exists_coordinate_completion (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have hs := Cou_100.ind_100 (K := K) hE
  convert h.add 1 _ (.const 1) (hs.map ((-1 : K) • ·)) h.one (h.smul _ _ hs pE) using 1
  simp [Set.indicator_compl, sub_eq_add_neg]; rfl

theorem intertwining_of_right_inverse (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1))
    (graded_generator_bound : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.ind_100 hE) (.ind_100 hF) pE graded_generator_bound

theorem homogeneous_ideal_linear_specialization (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1))
    (graded_generator_bound : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  simpa [← Set.compl_union] using
    h.exists_coordinate_completion (hE.compl.inter hF.compl) (h.intertwining_of_right_inverse hE.compl hF.compl (h.exists_coordinate_completion hE pE) (h.exists_coordinate_completion hF graded_generator_bound))

theorem auxiliary_bounds_of_cover {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n))
    (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have key n : MeasurableSet (Set.accumulate E n) ∧ P ((Set.accumulate E n).indicator 1) := by
    induction n with
    | zero => simpa [Set.accumulate_zero_nat] using ⟨hE 0, pE 0⟩
    | succ n ih => simpa using ⟨ih.1.union (hE _), h.homogeneous_ideal_linear_specialization ih.1 (hE _) ih.2 (pE _)⟩
  refine h.lim _ _ (.ind_100 (.iUnion hE)) (fun n => .ind_100 (key n).1) (fun n => (key n).2)
    fun x => ?_
  by_cases hx : x ∈ ⋃ n, E n
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [hx, Set.mem_accumulate.2 ⟨k, hn, hk⟩]
  · exact .of_forall fun n => by simp_all

theorem ind_100 {𝒢 : Set (Set X)} (gen : mem_span_variables_of_constant_coeff_zero = .generateFrom 𝒢)
    (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) :=
  MeasurableSpace.generateFrom_induction (p := fun t _ => P (t.indicator 1)) 𝒢
    (fun t ht _ => basic t ht) (by simp; exact h.exists_bounded_local_ideal_expansion) (fun t ht => h.exists_coordinate_completion (gen.ge _ ht))
    (fun s hs => h.auxiliary_bounds_of_cover fun n => gen.ge _ (hs n)) E (gen.le _ hE)

theorem exists_finite_generators_affine_image (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : Cou_100 f)
    (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact h.exists_bounded_local_ideal_expansion
  | insert c s hc ih =>
    have hE := hf.mea_102 c
    convert h.add _ _ ((Cou_100.ind_100 hE).map (c • ·)) (hf.map _)
      (h.smul c _ (.ind_100 hE) (ind _ hE)) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : mem_span_variables_of_constant_coeff_zero = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    {f : X → K} (hf : Cou_100 f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.lie_102.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => ((Finset.range n).image c : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.exists_finite_generators_affine_image (fun _ => h.ind_100 gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ (Set.mem_range_self x)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem
    (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩)) _
end Closed_1

theorem Closed_1.countably_valued_measurable_induction {P : (ℝ → K) → Prop} (h : Closed_1 P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : Cou_100 f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.intertwining_of_right_inverse measurableSet_Ici measurableSet_Ici.compl (basic a ha)
    (h.exists_coordinate_completion measurableSet_Ici (basic b hb))

theorem local_transfer_limit {M : Fin_101.{0} K} (C : Fin_102 X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K}
    (hf : Cou_100 f)
    (hg : ∀ n, Cou_100 (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => Fin_101.exi_111 (lot_101 C (g n) - lot_101 C f)) atTop (𝓝 0) := by
  simp only [loc_110 (hg _) hf, measureReal_def]
  have := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν
    (fun n => ((hg n).map₂ hf (· ≠ ·)).mea_102 True) fun x => (lim x).mono fun n hn => by simp [hn]
  simpa [Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by simpa using this)

end Ari_102.Pri_101.IntegerFiltration
