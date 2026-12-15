module

public import P.NormKroneckerEqMul_M17319
public import P.ExistsAnalyticInverseAdd_M25686

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Ari_102.PrimeLocalAnalysis

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ}

namespace TranslatedThresholdFamily
variable (X : TranslatedThresholdFamily p Ω j κ) {E : Set (Ari_100 B)}

theorem projection_fixed_on_range (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.event_measure_properties.2.1 E E hE hE, Set.inter_self]

theorem restrict_event_eq_cell (hE : MeasurableSet E) : res_100 (X.e E) = X.C.cell E := X.event_measure_properties.2.2.2.1 E hE

private theorem one_sub_measure_eq_complement (hE : MeasurableSet E) : 1 - X.e E = X.e Eᶜ := by
  rw [sub_eq_iff_eq_add', ← X.event_measure_properties.2.2.1 E Eᶜ hE hE.compl disjoint_compl_right,
    Set.union_compl_self, X.event_measure_properties.1]

theorem restrict_one_sub_eq_complement (hE : MeasurableSet E) : res_100 (1 - X.e E) = X.C.cell Eᶜ := by
  rw [X.one_sub_measure_eq_complement hE, X.restrict_event_eq_cell hE.compl]

theorem commute_projection_of_stabilizes_compl (hE : MeasurableSet E) {φ : Moc_101 Ω} (h : Stab φ (X.C.cell E))
    (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  commute_of_stabilizes_complements (X.projection_fixed_on_range hE) (by rwa [X.restrict_event_eq_cell hE]) (by rwa [X.restrict_one_sub_eq_complement hE])

theorem measure_eq_transfer_indicator (hE : MeasurableSet E) : X.e E = lot_101 X.C (E.indicator 1) := by
  have im : ∀ F, MeasurableSet F → res_100 (lot_101 X.C (F.indicator 1)) = X.C.cell F :=
    fun F hF => (local_transfer_range_eq_support_cell (.ind_100 hF)).trans (congrArg _ (Set.ext fun ω => by
      simp [Set.indicator_apply]))
  refine int_102.ide_100 (X.projection_fixed_on_range hE) ?_ ((X.restrict_event_eq_cell hE).trans (im E hE).symm) ?_
  · rw [← countable_transform_mul (.ind_100 hE) (.ind_100 hE), ← Set.inter_indicator_one, Set.inter_self]
  · have : lot_101 X.C (E.indicator 1) + lot_101 X.C (Eᶜ.indicator 1) = 1 := by
      rw [← local_transfer_add (.ind_100 hE) (.ind_100 hE.compl), Set.indicator_self_add_compl, local_transfer_one]
    rw [sub_eq_of_eq_add' this.symm]
    exact (X.restrict_one_sub_eq_complement hE).trans (im _ hE.compl).symm

theorem measure_list_inter_eq_prod {σ : Type} {F : σ → Set (Ari_100 B)} (hF : ∀ β, MeasurableSet (F β))
    (l : List σ) : X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.event_measure_properties.1
  | cons β l ih =>
    have hm : MeasurableSet {ω | ∀ γ ∈ l, ω ∈ F γ} := by
      convert MeasurableSet.biInter l.finite_toSet.countable fun γ _ => hF γ using 1
      ext; simp
    simp only [List.forall_mem_cons, Set.setOf_and, Set.setOf_mem_eq, X.event_measure_properties.2.1 _ _ (hF β) hm,
      ih, List.map_cons, List.prod_cons]

theorem coordinate_cell_function (β : B) : SquareIntegrableCellFunction X.C fun ω => (ω β).1 := by
  refine ⟨(measurable_pi_apply β).fst, ?_⟩
  rw [X.law]
  exact ((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst)
    |>.comp_measurePreserving (measurePreserving_eval _ β)

theorem level_set_projection_formula {N : B → Sig_100 Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (exi_145 : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).exi_145.step a) (D : ℕ) (k : B → ℤ) :
    X.e (field_tower_polynomial_criterion (p := p) D k) = ordered_product fun β => (N β).thi_100 p D (k β) := by
  have hf : Measurable (dis_103 p D) := (measurable_id.mul_const _).floor
  have hF : ∀ β, MeasurableSet {ω : Ari_100 B | dis_103 p D (ω β).1 = k β} :=
    fun β => (hf.comp (measurable_pi_apply β).fst) (measurableSet_singleton _)
  have pr : ∀ β, (N β).thi_100 p D (k β) = X.e {ω | dis_103 p D (ω β).1 = k β} := fun β => by
    rw [← sig_105 (X.coordinate_cell_function β) (up β) (exi_145 β), Sig_100.thi_100,
      loc_108 _ (.ind_100 (measurableSet_eq_fun hf measurable_const)), X.measure_eq_transfer_indicator (hF β)]
    rfl
  simp only [ordered_product, pr, ← X.measure_list_inter_eq_prod hF]
  congr 1
  ext
  simp [field_tower_polynomial_criterion, dis_103]
end TranslatedThresholdFamily

end Ari_102.Pri_101.prime_power_bound_condition
