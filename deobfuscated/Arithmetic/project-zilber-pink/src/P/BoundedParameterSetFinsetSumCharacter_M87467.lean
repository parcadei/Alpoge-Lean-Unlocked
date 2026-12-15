module
public import P.FilteredPairCompatible_M28274
public import P.WeightedFiberEstimateOfEntropy_M11483
public import P.ExistsIterateCloseToConstant_M47972
public import P.SumIteratesEqIterateSum_M44202
public import P.PolarConeParameterEstimate_M77058
public import P.PolarConeSmulAdd_M19620
public import P.IndependentSiegelFamilyExtension_M69815
public import P.UniformizationFamily_M24757
public import P.MatrixBoundsOfEntrywiseApprox_M79006

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace com_125.Field.Quantitative_1.FinitePlaceWeight
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem bounded_parameter_set_finset_sum_character_1 {Δ : Type} {Z : characteristic_locus → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (h0 : PrimeLocalAnalysis.bou_100 Z (0 : w.W.M.F)) (hu : ∀ i ∈ s, PrimeLocalAnalysis.bou_100 Z (u i)) :
    PrimeLocalAnalysis.bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (∀ i ∈ l, PrimeLocalAnalysis.bou_100 Z (u i)) →
      PrimeLocalAnalysis.bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ModularMeasure_3.exists_uniform_witt_bound_1 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem polar_cone_finset_sum_3 {σ : Type} (s : Finset σ) {u : σ → w.W.M.F} (h0 : mem_polar_cone_1 (0 : w.W.M.F))
    (hu : ∀ i ∈ s, mem_polar_cone_1 (u i)) : mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (∀ i ∈ l, mem_polar_cone_1 (u i)) → mem_polar_cone_1 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.polar_cone_smul_add w.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

end com_125.Field.Quantitative_1.FinitePlaceWeight

namespace com_125.Field.Quantitative_1.NumberFieldMeasure_13
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem independent_uniform_local_extension (p : PadicComplexValuation L) {Γ₁ : Type} {W₁ : characteristic_locus → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, characteristic_locus → Θ α} (hV : siegel_uniformization_1 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : mem_polar_cone_1 Λ) (h_loc_24272 : PrimeLocalAnalysis.bou_100 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, characteristic_locus → Γ α} (hE : ∀ α, observable_relation (E α) W₁) (h_loc_24041 : joint_observable_condition E) (s : κ → ℝ≥0) :
    (w.exists_alg_closed_valuation_extension p).b Λ ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (com_125.exists_iterate_close_to_constant w.W (fun α => exi_114 (E α) (V α)) s)) ≤
      (w.exists_alg_closed_valuation_extension p).b Λ ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (com_125.exists_iterate_close_to_constant w.W E s)) := by
  classical
  have hK : ∃ c : L, c ≠ 0 ∧ c ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  set Z' := FinitePlaceWeight.sum_observable_family E V with hZ'
  have h_loc_5685 : joint_observable_condition Z' := FinitePlaceWeight.independent_siegel_family_extension hV hVW hE h_loc_24041
  have h_mem_1363 : ∀ j, Loc (Z' j) := h_loc_5685.1
  set residue_parameter_endomorphism : Finset κ → κ ⊕ κ → ℝ≥0 := fun S => Sum.elim s fun α => if α ∈ S then s α else 0 with htS
  have h_loc_7251 : com_125.exists_iterate_close_to_constant w.W (fun α => exi_114 (E α) (V α)) s = com_125.exists_iterate_close_to_constant w.W Z' (residue_parameter_endomorphism Finset.univ) := by
    have hα : ∀ α, s α • witt_lift_matrix_condition w.W (exi_114 (E α) (V α)) =
        com_125.exists_iterate_close_to_constant w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) := by
      intro α
      rw [com_125.close_to_constant_smul]
      have h := com_125.pair_sum_eq_two_singletons w.W h_loc_5685 h_mem_1363 (i := Sum.inl α) (j := Sum.inr α) Sum.inl_ne_inr
      rw [← h]
      rfl
    unfold com_125.exists_iterate_close_to_constant
    rw [show (fun α => s α • witt_lift_matrix_condition w.W (exi_114 (E α) (V α))) = fun α =>
        com_125.exists_iterate_close_to_constant w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) from funext hα]
    rw [com_125.sum_iterates_eq_iterate_sum w.W hK h_loc_5685 h_mem_1363]
    unfold com_125.exists_iterate_close_to_constant
    congr 2
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  have h_loc_2062 : com_125.exists_iterate_close_to_constant w.W E s = com_125.exists_iterate_close_to_constant w.W Z' (residue_parameter_endomorphism ∅) := by
    have hα : ∀ α, s α • witt_lift_matrix_condition w.W (E α) = com_125.exists_iterate_close_to_constant w.W Z' (Pi.single (Sum.inl α) (s α)) := by
      intro α
      rw [com_125.iterate_single]
      rfl
    conv_lhs => unfold com_125.exists_iterate_close_to_constant
    rw [show (fun α => s α • witt_lift_matrix_condition w.W (E α)) = fun α => com_125.exists_iterate_close_to_constant w.W Z' (Pi.single (Sum.inl α) (s α)) from
      funext hα]
    rw [com_125.sum_iterates_eq_iterate_sum w.W hK h_loc_5685 h_mem_1363]
    congr 1
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  rw [h_loc_7251, h_loc_2062]
  have hF0 : ∀ {Δ : Type} (valuation_scalar : characteristic_locus → Δ), observable_relation W₁ valuation_scalar → PrimeLocalAnalysis.bou_100 valuation_scalar (0 : w.W.M.F) := by
    intro Δ valuation_scalar hW
    have h := ModularMeasure_3.bounded_and_zero_smul (bou_100.mono (bounded_parameter_set_of_loc (W := w.W) hW₁) hW) (0 : ℝ≥0)
    rwa [MetricCone.zero_smul'] at h
  have lie_103 : mem_polar_cone_1 (0 : w.W.M.F) := by
    have h := (mem_polar_cone_of_local (W := w.W) hW₁).smul (0 : ℝ≥0)
    rwa [MetricCone.zero_smul'] at h
  have key : ∀ S : Finset κ, (w.exists_alg_closed_valuation_extension p).b Λ ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (com_125.exists_iterate_close_to_constant w.W Z' (residue_parameter_endomorphism S))) ≤
      (w.exists_alg_closed_valuation_extension p).b Λ ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (com_125.exists_iterate_close_to_constant w.W Z' (residue_parameter_endomorphism ∅))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert a S ha ih =>
      refine le_trans ?_ ih
      have hsplit : residue_parameter_endomorphism (insert a S) = residue_parameter_endomorphism S + Pi.single (Sum.inr a) (s a) := by
        funext j
        rcases j with β | β
        · simp [htS, Pi.single_apply]
        · by_cases hβ : β = a
          · subst hβ
            simp [htS, ha]
          · simp [htS, hβ, Pi.single_apply]
      rw [hsplit, com_125.iterate_add_3 w.W hK h_loc_5685 h_mem_1363, com_125.iterate_single]
      set valuation_scalar : characteristic_locus → Γ₁ × (∀ β : {β : κ // β ≠ a}, Θ β.1) := exi_114 W₁ fun o β => V β.1 o with h_loc_4560
      have hW : observable_relation W₁ valuation_scalar := fun o o' h => congrArg Prod.fst h
      have hind : Indep (V a) valuation_scalar := FinitePlaceWeight.indep_coordinate_of_indep_family hV hVW a
      have h_loc_8474 : PrimeLocalAnalysis.bou_100 valuation_scalar (com_125.exists_iterate_close_to_constant w.W Z' (residue_parameter_endomorphism S)) := by
        unfold com_125.exists_iterate_close_to_constant
        refine FinitePlaceWeight.bounded_parameter_set_finset_sum_character_1 w _ (hF0 valuation_scalar hW) ?_
        intro j _
        rcases j with α | β
        · exact ModularMeasure_3.bounded_and_zero_smul (bou_100.mono (bounded_parameter_set_of_loc (W := w.W) (h_mem_1363 (Sum.inl α)))
            fun o o' h => hE α o o' (congrArg Prod.fst h)) _
        · by_cases hβ : β ∈ S
          · have eva_108 : β ≠ a := fun h => ha (h ▸ hβ)
            exact ModularMeasure_3.bounded_and_zero_smul (bou_100.mono (bounded_parameter_set_of_loc (W := w.W) (h_mem_1363 (Sum.inr β)))
              fun o o' h => congrFun (congrArg Prod.snd h) ⟨β, eva_108⟩) _
          · have h0 : residue_parameter_endomorphism S (Sum.inr β) = 0 := by simp [htS, hβ]
            rw [h0, MetricCone.zero_smul']
            exact hF0 valuation_scalar hW
      have h_loc_19467 : mem_polar_cone_1 (com_125.exists_iterate_close_to_constant w.W Z' (residue_parameter_endomorphism S)) := by
        unfold com_125.exists_iterate_close_to_constant
        exact FinitePlaceWeight.polar_cone_finset_sum_3 w _ lie_103 fun j _ => (mem_polar_cone_of_local (W := w.W) (h_mem_1363 j)).smul _
      exact polar_cone_parameter_estimate (masked_coefficient_condition_of_bounds w.toMaskedCoefficientBounds) p (FinitePlaceWeight.uniformization_family hV a) hind h_loc_8474 h_loc_19467
        (bou_100.mono h_loc_24272 hW) hΛ (s a)
  exact key Finset.univ

end com_125.Field.Quantitative_1.NumberFieldMeasure_13
