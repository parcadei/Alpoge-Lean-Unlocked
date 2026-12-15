module
public import P.SquareCornerBounds_M08298
import P.BoundedParameterSetAtZero_M54249
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.ExistsMaximalIdealOfValuation_M89781
import P.EventFunctionalMono_M01722
import P.ExistsUniformTraceBound_M17797
import P.PrimePowerLiftConditionReindex_M74183
import P.BoxConeOfObservable_M48550

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.IndexEventMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem weighted_product_estimate_1 {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, Inv_100 w (Γ α)} {G : ∀ α, Inv_100 w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (Inv_100.wei_100 F) (Inv_100.wei_100 G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  refine ⟨fun d => ?_, fun A X h_le_5470 => ?_⟩
  · have hb : ∀ α, Function.Bijective fun a => act α a (d α) := fun α => (h α).1 (d α)
    refine ⟨fun a a' he => funext fun α => (hb α).1 (congrFun he α), fun c => ?_⟩
    choose a ha using fun α => (hb α).2 (c α)
    exact ⟨a, funext ha⟩
  ·
    set Z : ∀ α, characteristic_locus → Γ α × Δ α := fun α o => (A o α, X o α) with h_arg_7554
    let e : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ ∀ α, Γ α × Δ α :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h_loc_8499 : siegel_uniformization_1 fun o α => Z α o :=
      FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv e) _ h_le_5470
    obtain ⟨int_109, h_loc_10636⟩ := joint_iff_marginals_and_independence.1 h_loc_8499
    have hA : ∀ α, siegel_uniformization_1 fun o => A o α := fun α =>
      FiniteIndexData.uniformization_comp_1 (FiniteIndexData.fst_satisfies_prime_condition (Γ := Γ α) (Φ := Δ α)) _ (int_109 α)
    have hX : ∀ α, siegel_uniformization_1 fun o => X o α := fun α =>
      FiniteIndexData.uniformization_comp_1 (FiniteIndexData.snd_projection_condition (Φ := Γ α) (Γ := Δ α)) _ (int_109 α)
    have hM : ∀ α, siegel_uniformization_1 fun o => act α (A o α) (X o α) := by
      intro α
      have hg : Function.Bijective fun p : Γ α × Δ α => (act α p.1 p.2, p.2) := by
        constructor
        · rintro ⟨a, b⟩ ⟨a', b'⟩ he
          simp only [Prod.mk.injEq] at he
          obtain ⟨h1, rfl⟩ := he
          simp only [Prod.mk.injEq, and_true]
          exact ((h α).1 b).1 h1
        · rintro ⟨c, b⟩
          obtain ⟨a, ha⟩ := ((h α).1 b).2 c
          exact ⟨(a, b), by simp only at ha ⊢; rw [ha]⟩
      have hp : siegel_uniformization_1 fun o => (act α (A o α) (X o α), X o α) :=
        FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.ofBijective _ hg)) _ (int_109 α)
      exact FiniteIndexData.uniformization_comp_1 (FiniteIndexData.fst_satisfies_prime_condition (Γ := Γ α) (Φ := Δ α)) _ hp
    have h_loc_6515 : ∀ α, observable_relation (fun o => A o α) (Z α) := fun α ω ω' he => congrArg Prod.fst he
    have h_loc_18174 : ∀ α, observable_relation (fun o => X o α) (Z α) := fun α ω ω' he => congrArg Prod.snd he
    have h_loc_12918 : ∀ α, observable_relation (fun o => act α (A o α) (X o α)) (Z α) := fun α ω ω' he => by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only [h_arg_7554] at h1 h2
      simp only [h1, h2]
    have hu : ∀ α, (F α).Y (fun o => A o α) ∈ parameter_fiber_set w.A (Z α) := fun α =>
      ⟨prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_of_observable_relation (h_loc_6515 α) ((F α).fix _ (hA α)), (F α).mean _ (hA α)⟩
    have wed_100 : ∀ α, (G α).Y (fun o => X o α) ∈ parameter_fiber_set w.A (Z α) := fun α =>
      ⟨prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_of_observable_relation (h_loc_18174 α) ((G α).fix _ (hX α)), (G α).mean _ (hX α)⟩
    have hu' : ∀ α, (F α).Y (fun o => act α (A o α) (X o α)) ∈ parameter_fiber_set w.A (Z α) := fun α =>
      ⟨prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_of_observable_relation (h_loc_12918 α) ((F α).fix _ (hM α)), (F α).mean _ (hM α)⟩
    have hN : ∀ α, ∀ y ∈ parameter_fiber_set w.A (Z α), mem_polar_cone_1 y ∧ bou_100 (Z α) y := fun α y hy =>
      ⟨mem_polar_cone_of_action_eq_zero hy.2, hy.1⟩
    have hI : Indep (fun ω α => Z α ω) (fun _ : characteristic_locus => ()) := ResidueSums.indep_const_of_loc (Loc.wei_100 h_loc_10636.1)
    have hC : ∀ α, BoxCone (parameter_fiber_set w.A (Z α)) := fun α => box_cone_of_observable w.A (Z α)
    have hr1 := (independent_box_cone_estimate (W := w.A.toNormalizedMeasureAction) h_loc_10636 hI hC hN hu wed_100 (prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero (w := w) _)
      (prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero (w := w) _)).2.2.2
    have rea_104 := (independent_box_cone_estimate (W := w.A.toNormalizedMeasureAction) h_loc_10636 hI hC hN hu' wed_100 (prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero (w := w) _)
      (prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero (w := w) _)).2.2.2
    have hd := (independent_box_cone_estimate (W := w.A.toNormalizedMeasureAction) h_loc_10636 hI hC hN
      (x := fun α => (F α).Y (fun o => A o α) ⊞₂ (G α).Y (fun o => X o α))
      (x' := fun α => (F α).Y (fun o => act α (A o α) (X o α)) ⊞₂ (G α).Y (fun o => X o α))
      (fun α => (hC α).box _ (hu α) _ (wed_100 α)) (fun α => (hC α).box _ (hu' α) _ (wed_100 α))
      (prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero (w := w) _) (prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero (w := w) _)).2.1
    simp only [box_zero_eq_top, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hd
    show dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => A o α) ⊞₂
        (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (G α).Y fun o => X o α))
      ((prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => act α (A o α) (X o α)) ⊞₂
        (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (G α).Y fun o => X o α)) ≤ Real.sqrt (∑ α, δ α ^ 2)
    rw [hr1, rea_104]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [hd]
    refine Finset.sum_le_sum fun (α : σ) _ => ?_
    have h1 := (h α).2 (fun o => A o α) (fun o => X o α) (int_109 α)
    exact pow_le_pow_left₀ dist_nonneg h1 2

end ExtendedRiemannHypothesis_1.FiniteIndexData.IndexEventMeasure
