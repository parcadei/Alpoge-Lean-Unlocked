module
public import P.UltrascaleValuationFamily_M97227
public import P.FinsetSumMemCone_M52545
public import P.ExistsQuotientProductEquiv_M08145
public import P.ExistsRelationWithNonzeroConstant_M69302

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

section h_arg_3954

variable {K : Type} [Field K] (W : NormalizedMeasureAction K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, characteristic_locus → Γ j}

theorem sum_regroup_by_fibers [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (int_109 : joint_observable_condition Z) (hL : ∀ j, Loc (Z j)) {ι' : Type}
    [Fintype ι'] (f : ι' → ι) (u : ι' → ℝ≥0) (t : ι → ℝ≥0)
    (h : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), u i = t j) :
    exists_iterate_close_to_constant W (fun i => Z (f i)) u = exists_iterate_close_to_constant W Z t := by
  classical
  obtain ⟨c⟩ := degree_bound_of_fiberwise_lifting hK W
  obtain ⟨𝒦, h_loc_5357, hmem⟩ := exists_additive_pairing_cone_1 W c int_109 hL
  rw [← core_approximation_eq W c (fun i => hL (f i)), ← core_approximation_eq W c hL]
  congr 1
  refine h_loc_5357.ext (com_125.finset_sum_mem_cone h_loc_5357 _ fun i => h_loc_5357.smul _ _ (hmem (f i)))
    (com_125.finset_sum_mem_cone h_loc_5357 _ fun j => h_loc_5357.smul _ _ (hmem j)) fun z hz => ?_
  rw [bilinear_form_weighted_sum c.W' h_loc_5357 (fun i => hmem (f i)) hz, bilinear_form_weighted_sum c.W' h_loc_5357 hmem hz,
    ← Finset.sum_fiberwise Finset.univ f (fun i => (u i : ℝ) * matrix_family_bilinear_form z (witt_lift_matrix_condition c.W' (Z (f i))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h j, NNReal.coe_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

end h_arg_3954

def sum_coordinate_type (κ A B : Type) : κ ⊕ κ → Type := Sum.elim (fun _ => A) (fun _ => B)

instance sum_coordinate_type.fintype_sum_fiber (κ A B : Type) [Fintype A] [Fintype B] : ∀ j, Fintype (sum_coordinate_type κ A B j)
  | .inl _ => ‹Fintype A›
  | .inr _ => ‹Fintype B›

def split_coordinate {κ A B C : Type} (e : C ≃ A × B) : ∀ j : κ ⊕ κ, (κ → C) → sum_coordinate_type κ A B j
  | .inl α, x => (e (x α)).1
  | .inr α, x => (e (x α)).2

def split_two_coordinates_equiv {κ A B C : Type} (e : C ≃ A × B) : (κ → C) ≃ ∀ j, sum_coordinate_type κ A B j where
  toFun x j := split_coordinate e j x
  invFun y α := e.symm (y (.inl α), y (.inr α))
  left_inv x := funext fun α => by simp [split_coordinate]
  right_inv y := funext fun j => by cases j <;> simp [split_coordinate]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ultrascale_ball_coordinate_estimate {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) {k : residue_coordinate_space} {is_degree_bound analytic_continuity_principle_1 : FilteredNilpotentGenerators}
    (hk : ∀ γ, prime_power_lift_condition_reindex k (X γ) = extend_coordinate_family w X pos W γ) (h_loc_1877 : ∀ α, prime_power_lift_condition_reindex k (W α) = W α)
    (hBX : is_degree_bound.Is (fun o α => X (pos α) o)) (h_mem_1894 : analytic_continuity_principle_1.Is (fun o α => W α o))
    (h_arg_913 : analytic_continuity_principle_1.filtered_generator_condition (fun o γ => X γ o))
    (h_arg_9179 : is_degree_bound.filtered_generator_condition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    ∃ C : (w.A.res p.1.P).M.F, residue_coordinate_condition w p W C ∧ exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (W α)) t ⊞₂ C = analytic_continuity_principle_1.top (w.A.res p.1.P) ∧
      isi_100 (analytic_continuity_principle_1.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        matrix_family_bilinear_form (analytic_continuity_principle_1.top (w.A.res p.1.P)) C := by
  classical
  have hK : ∃ x : prime_field_alg_closure p.1.P, x ≠ 0 ∧ x ≠ 1 := by
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (prime_field_alg_closure p.1.P))
    exact ⟨x, fun h => hx (by simp [h]), fun h => hx (by simp [h])⟩
  obtain ⟨R, _, e, he⟩ := PrimeIdeals.exists_quotient_product_equiv (w.is_transcendence_basis_sum_elim 1) p.1.ι (N := ω) hG.dvd
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) :=
    Finite.of_injective (fun y => e.symm (y, (e 0).2)) fun y y' h => by simpa using h
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set Z : ∀ j : κ ⊕ κ, characteristic_locus → sum_coordinate_type κ (𝓞 L ⧸ RingHom.ker p.1.ι) R j :=
    fun j o => split_coordinate e j (fun α => W α o) with h_arg_7554
  have h_le_4685 : siegel_uniformization_1 (fun o α => W α o) := FiniteMeasureModels.uniformization_right hG.inherited_identity
  have h_loc_8499 : siegel_uniformization_1 (fun o j => Z j o) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_4685 (split_two_coordinates_equiv e)
  obtain ⟨h_loc_22377, h_loc_5685⟩ := joint_iff_marginals_and_independence.1 h_loc_8499
  have hL : ∀ j, Loc (Z j) := fun j => (h_loc_22377 j).1
  set M := w.A.res p.1.P
  have htop : analytic_continuity_principle_1.top M = exists_iterate_close_to_constant M Z 1 := by
    have h1 : analytic_continuity_principle_1.top M = witt_lift_matrix_condition M (fun o α => W α o) := by
      unfold FilteredNilpotentGenerators.top witt_lift_matrix_condition
      rw [h_mem_1894]
    rw [h1, first_iterate_eq_joint_value M h_loc_5685 hL]
    refine valuation_matrix_eq_of_same_fibers (fun o o' h => ?_) (fun o o' h => ?_)
    · exact (split_two_coordinates_equiv e).injective h
    · exact congrArg (split_two_coordinates_equiv e) h
  have nonvanishing_on_closed_ball_of_frequently : ∀ α o, residue_coordinates p (W α) o = RingHom.kerLift p.1.ι (Z (.inl α) o) := by
    intro α o
    simp [residue_coordinates, Z, split_coordinate, he, RingHom.kerLift_mk]
  have hA : exists_iterate_close_to_constant M (fun α => residue_coordinates p (W α)) t = exists_iterate_close_to_constant M Z (Sum.elim t 0) := by
    have h1 : exists_iterate_close_to_constant M (fun α => residue_coordinates p (W α)) t = exists_iterate_close_to_constant M (fun α => Z (.inl α)) t := by
      unfold exists_iterate_close_to_constant
      congr 1
      funext α
      congr 1
      refine valuation_matrix_eq_of_same_fibers (fun o o' h => ?_) (fun o o' h => ?_)
      · beta_reduce at h ⊢
        rw [nonvanishing_on_closed_ball_of_frequently, nonvanishing_on_closed_ball_of_frequently, h]
      · beta_reduce at h ⊢
        exact RingHom.kerLift_injective _ (by rw [← nonvanishing_on_closed_ball_of_frequently, ← nonvanishing_on_closed_ball_of_frequently, h])
    rw [h1]
    refine sum_regroup_by_fibers M hK h_loc_5685 hL Sum.inl t _ fun j => ?_
    cases j with
    | inl β => simp [Finset.filter_eq']
    | inr β => simp
  set s : κ ⊕ κ → ℝ≥0 := Sum.elim (fun α => 1 - t α) 1 with hs
  have hsum : Sum.elim t 0 + s = 1 := by
    funext j
    cases j with
    | inl β => simp [hs, add_tsub_cancel_of_le (ht β)]
    | inr β => simp [hs]
  set h_loc_24655 := Fintype.equivFin (κ ⊕ κ)
  refine ⟨exists_iterate_close_to_constant M Z s, ?_, ?_, ?_⟩
  · refine ⟨Fintype.card (κ ⊕ κ), fun i => sum_coordinate_type κ (𝓞 L ⧸ RingHom.ker p.1.ι) R (h_loc_24655.symm i),
      fun i x => split_coordinate e (h_loc_24655.symm i) x, fun i => s (h_loc_24655.symm i), ?_⟩
    show exists_iterate_close_to_constant M Z s = exists_iterate_close_to_constant M (fun i => Z (h_loc_24655.symm i)) (fun i => s (h_loc_24655.symm i))
    refine (sum_regroup_by_fibers M hK h_loc_5685 hL h_loc_24655.symm _ s fun j => ?_).symm
    have hf : Finset.univ.filter (fun i => h_loc_24655.symm i = j) = {h_loc_24655 j} := by
      ext i
      simp [Equiv.symm_apply_eq]
    rw [hf, Finset.sum_singleton, Equiv.symm_apply_apply]
  · rw [hA, htop, ← iterate_add_3 M hK h_loc_5685 hL, hsum]
  · rw [htop, ← MetricCone.pairing_self_eq_norm_sq, bilinear_form_convex_lifts M hK h_loc_5685 hL, bilinear_form_convex_lifts M hK h_loc_5685 hL]
    have hH : ∀ α, H (Z (.inl α)) = Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
      intro α
      rw [(h_loc_22377 (.inl α)).H, Nat.card_eq_fintype_card]
      rfl
    have hc : ∀ α, ((1 - t α : ℝ≥0) : ℝ) = 1 - t α := fun α => by
      rw [NNReal.coe_sub (ht α), NNReal.coe_one]
    simp only [Fintype.sum_sum_type, Pi.one_apply, NNReal.coe_one, one_mul, hs, Sum.elim_inl, Sum.elim_inr, hc,
      hH, sub_mul, Finset.sum_sub_distrib]
    linarith

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalMeasures
