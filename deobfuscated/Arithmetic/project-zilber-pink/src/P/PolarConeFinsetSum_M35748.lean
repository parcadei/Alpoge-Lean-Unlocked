module
public import P.ExistsBallMeasureThreshold_M34093
public import P.WeightedPlaceVector_M58418
public import P.UniformIndependentPi_M27684
import P.CharacteristicFamilyPostcomp_M47067
import P.MatrixBoundsOfEntrywiseApprox_M79006

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.ArithmeticMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem polar_cone_finset_sum_1 (w : FlatUltrafilterModel L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, mem_polar_cone_1 (u i)) : mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (∀ i ∈ l, mem_polar_cone_1 (u i)) → mem_polar_cone_1 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.is_dense_of_hypotheses
      exact Ari_102.PrimeLocalAnalysis.PrimeAverages.zero_mem_polar_cone
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.polar_cone_smul_add w.toMaskedCoefficientBounds.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem bounded_parameter_set_finset_sum (w : FlatUltrafilterModel L) {Δ : Type} {Z : characteristic_locus → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, PrimeLocalAnalysis.bou_100 Z (u i)) : PrimeLocalAnalysis.bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (∀ i ∈ l, PrimeLocalAnalysis.bou_100 Z (u i)) →
      PrimeLocalAnalysis.bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact pri_109 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ModularMeasure_3.exists_uniform_witt_bound_1 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

open Classical in
theorem scaled_measure_family_coordinate {w : FlatUltrafilterModel L} {c c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA is_term_binary_apply : κ → ℕ} {S : κ → ValuativeRankOneBounds g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
    {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)} {V : ∀ α, characteristic_locus → Θ α} {Ps : Finset (PadicComplexValuation L)} {s : κ → PadicComplexValuation L → ℝ}
    (hyp : UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s) (U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps)
    (p : PadicComplexValuation L) (hp : p ∈ Ps) :
    letI := U.lv.h_arg_7989
    indexed_coordinate_lift w J X V U.lv.Adj_101 s p ≤
      (w.exists_alg_closed_valuation_extension p).b (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)
          ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (weighted_place_vector w p (fun α => U.lv.normalization_eq (place_coordinate_index ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.h_arg_7989
  set W₁ : characteristic_locus → ∀ γ, mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g sc.T sc.n q γ) := fun o γ => U.lv.normalization_eq γ o with h_arg_14628
  have h_loc_7251 := (uniform_pair_iff (E := W₁) (E' := fun o α => V α o)).mp U.lv.local_measure_condition_8
  obtain ⟨h_arg_7598, h_loc_10340, hVW⟩ := h_loc_7251
  have h_loc_4242 := (joint_iff_marginals_and_independence (E := U.lv.normalization_eq)).mp h_arg_7598
  have h_loc_24996 : ∀ γ, observable_relation (U.lv.normalization_eq γ) W₁ := fun γ o o' h => congrFun h γ
  have hΛ : mem_polar_cone_1 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) :=
    polar_cone_finset_sum_1 w _ fun γ _ => U.lv.Λ.preserved_under_nonneg_shift γ (U.lv.normalization_eq γ) (h_loc_4242.1 γ)
  have h_loc_24272 : PrimeLocalAnalysis.bou_100 W₁ (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) :=
    bounded_parameter_set_finset_sum w _ fun γ _ => bou_100.mono (U.lv.Λ.fix γ (U.lv.normalization_eq γ) (h_loc_4242.1 γ)) (h_loc_24996 γ)
  set E : ∀ _ : κ, characteristic_locus → prime_field_alg_closure p.1.P := fun α o => p.1.ι (w.conjugate_integer_family 1 (X α) o) with h_loc_18443
  have hE : ∀ α, observable_relation (E α) W₁ := by
    intro α o o' h
    have h1 := congrFun h (Sum.inl α)
    simp only [h_arg_14628, U.lv.left_inclusion_eq] at h1
    simp only [h_loc_18443, FlatUltrafilterModel.conjugate_integer_family, h1]
  have h_loc_2253 := ((joint_iff_marginals_and_independence (E := fun α o => (X α o, V α o))).mp hyp.eventually_norm_sub_fderiv_le_second_variable).2
  have h_loc_24041 : joint_observable_condition E := characteristic_family_postcomp h_loc_2253 (fun α definable_exists_coordinates => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) definable_exists_coordinates.1))
  have key := w.uniform_independent_pi p h_arg_7598.1 h_loc_10340 hVW.symm hΛ h_loc_24272 hE h_loc_24041 (fun α => (s α p).toNNReal)
  have h_loc_6512 : weighted_place_vector w p (fun α => U.lv.normalization_eq (place_coordinate_index ⟨p, hp⟩ 0 α)) (fun α => (s α p).toNNReal) =
      com_125.exists_iterate_close_to_constant w.W E (fun α => (s α p).toNNReal) := by
    have int_109 : (fun α o => p.1.ι (w.conjugate_integer_family 1 (U.lv.normalization_eq (place_coordinate_index (n := sc.n) ⟨p, hp⟩ 0 α)) o)) = E := by
      funext α o
      exact congrArg (fun Y : characteristic_locus → mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g sc.T sc.n q (Sum.inl α)) =>
        p.1.ι (w.conjugate_integer_family 1 Y o)) (U.lv.left_inclusion_eq α)
    unfold weighted_place_vector
    exact congrArg (fun Z => com_125.exists_iterate_close_to_constant w.W Z (fun α => (s α p).toNNReal)) int_109
  have hsum : ∑ α, ((s α p).toNNReal : ℝ) * Real.log (Fintype.card (Θ α)) =
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hyp.weights α p).1]
  rw [h_loc_6512, ← hsum]
  unfold indexed_coordinate_lift
  rw [← U.lv.integral_generator_mod_prime]
  exact key

end com_125.Field.Quantitative_1.ArithmeticMeasure
