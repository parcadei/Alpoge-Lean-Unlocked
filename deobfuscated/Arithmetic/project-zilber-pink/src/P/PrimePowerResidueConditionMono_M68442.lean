module
public import P.NumberFieldCoordinateConditions_M14197
public import P.HomogeneousSpanEqCoreRelation_M55048
public import P.RationalScaleSumEstimate_M05123
public import P.EvalWeightedHomogeneousScale_M70872
public import P.UniformBoundOfGeneratedAlgebra_M34049
public import P.ValueDirectSumGeLogCard_M64951
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
namespace PrimeDistribution_7

theorem prime_power_residue_condition_mono {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ' : ℝ} {E : σ → characteristic_locus → ZMod m}
    {V : σ → characteristic_locus → ℤ} (h : prime_power_residue_condition_1 τ E V) (hτ : τ ≤ τ') : prime_power_residue_condition_1 τ' E V :=
  ⟨h.1, fun α => (h.2 α).trans hτ⟩

theorem fin_pair_eta {X : Type} (F : Fin 2 → X) : F = ![F 0, F 1] := by
  funext α
  fin_cases α <;> rfl

def unit_pair_equiv {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![(β : ZMod m) * x 1 + 1 * x 0, -x 1]
  invFun y := ![y 0 + (β : ZMod m) * y 1, -y 1]
  left_inv x := by
    funext α
    fin_cases α <;> simp <;> ring
  right_inv y := by
    funext α
    fin_cases α <;> simp <;> ring

def unit_pair_dual_equiv {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![x 0, (β : ZMod m) * x 1 + 1 * x 0]
  invFun y := ![y 0, ((β⁻¹ : (ZMod m)ˣ) : ZMod m) * (y 1 - y 0)]
  left_inv x := by
    funext α
    fin_cases α <;> simp [← mul_assoc]
  right_inv y := by
    funext α
    fin_cases α <;> simp [← mul_assoc]


theorem finite_condition_of_log_bound (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {V : Fin 2 → characteristic_locus → ℤ}
    {q finite_place_sum : ℕ} [NeZero q] (hR : galois_congruence_condition ω S n V q finite_place_sum) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    admissible_observable_pair w ω S G n V := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, h_le_7967⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, h_loc_22808, h_le_7296, hΛ⟩ := id hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_ne_zero_383 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_loc_22808
  have hG : (100 : ℝ) ≤ G := hS.trans h_ne_zero_383
  have hne_106 : (0 : ℝ) < G := by linarith
  have eva_108 : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.sum_fiber_eq_sum_sigma
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := eva_108
  have h_le_4160 : finite_place_sum ≠ 0 := by
    rintro rfl
    exact (h_le_7967 P₀ hP₀).1 (dvd_zero _)
  have h_loc_24741 : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have h_loc_8043 : Loc (V 1) := by
    have hL := ((h_loc_24741.prime_power_lift_condition_reindex g).exi_114 h_loc_24741).comp fun p : ℤ × ℤ => (p.1 - p.2) / (finite_place_sum : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, exi_114] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast h_le_4160)]
  have hloc : ∀ α, Loc (V α) := by
    intro α
    fin_cases α
    · exact h_loc_24741
    · exact h_loc_8043
  have hab : ∀ α, nonnegative_function_family_bound n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have noe_100 : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hcard : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hst : prime_family_estimate ω S n (fun _ => ![a, c]) := ⟨fun P _ => ⟨hab, noe_100⟩, hcard, hn⟩
  have h_loc_4299 : ∀ P ∈ ω.S, ∃ E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 (local_component_lifting S) E V := by
    intro P hP
    obtain ⟨E, hE, -⟩ := (h_le_7967 P hP).2
    exact ⟨E, hE⟩
  choose! E hE using h_loc_4299
  have homogeneous_component_mem_move := FlatUltrafilterModel.prime_weight_estimate_1.move hst hloc h g
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hfy⟩ := h
  obtain ⟨y₂, f₂, hy₂, h_arg_3812, h_arg_13965, h_arg_11108⟩ := homogeneous_component_mem_move
  have h_loc_2946 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hyh := hy.smul w.exists_bihomogeneous_coordinates (1 / 2 : ℝ≥0)
  have h_loc_17713 := hy₂.smul w.exists_bihomogeneous_coordinates (1 / 2 : ℝ≥0)
  rw [h_loc_2946] at hyh h_loc_17713
  have root_relations : S ^ 3 + 1 ≤ S ^ 4 := by
    have h3 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    nlinarith [show S ^ 4 = S * S ^ 3 by ring]
  have h_le_7309 : S ^ 3 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 3 ≤ 50)).trans h_loc_22808
  have h_loc_20888 : G ^ 10 ≤ ω.Λ := (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ G) (by norm_num : 10 ≤ 1000)).trans hΛ
  obtain ⟨z, hz, -, h_le_1494⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω (S := G) (δ := G⁻¹) hG (by rw [one_div])
    (inv_le_one_of_one_le₀ (by linarith)) (by linarith : 1 / 2 * S ^ 3 ≤ G) (by linarith : 1 / 2 * S ^ 3 ≤ G)
    (by linarith : 1 / 2 * B ≤ G) (by linarith : 1 / 2 * B ≤ G) h_loc_20888 hyh h_loc_17713
  have hb : nonnegative_function_family_bound n (combine_weight_profiles a c) := family_bound_combine ha hc
  have h_le_3715 : ∀ m μ, ((combine_weight_profiles a c m μ : ℝ≥0) : ℝ) ≤ S := by
    intro m μ
    have h1 := haS m μ
    have h2 : ((c m μ : ℝ≥0) : ℝ) ≤ S := (NNReal.coe_le_coe.2 (hca m μ)).trans h1
    simp only [combine_weight_profiles, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    linarith
  have h_loc_3113 : SublatticeShiftAndTailConditions ω S n (fun _ => ![combine_weight_profiles a c, combine_weight_profiles a c]) V := by
    refine ⟨hloc, hcard, fun P hP => ⟨?_, ?_, hn P hP, E P, hE P hP⟩⟩
    · intro α
      fin_cases α <;> exact hb
    · intro α m μ
      fin_cases α <;> exact h_le_3715 m μ
  have h_le_4907 : 0 ≤ local_component_lifting S := by unfold local_component_lifting; positivity
  have hτ1 : 3 * local_component_lifting S ≤ 1 := by
    have : local_component_lifting S ≤ 1 / 100 := by
      unfold local_component_lifting
      have hi : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
      calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
        _ ≤ 1 / 100 := by simpa using hi
    linarith
  have hx0 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have hx1 : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have rational_field_compatibility : G⁻¹ ≤ S⁻¹ ^ 9 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans h_loc_22808)
  have h_loc_18716 : S⁻¹ ^ 9 + 1 / 2 * S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := by
    have h_loc_18967 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 4 := pow_le_pow_of_le_one hx0 (by linarith) (by norm_num)
    have h42 : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 * (1 / 100) ^ 2 := by
      rw [show S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 by ring]
      gcongr
    nlinarith [pow_nonneg hx0 2]
  have key : ∀ P ∈ ω.S,
      dist (w.A.map_105 P z) (w.A.map_105 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.map_105 P ((1 / 2 : ℝ≥0) • y₂)) ≤ G⁻¹ →
      dist (w.A.map_105 P z) (w.homogeneous_mem_span_of_degree_gt P n ![combine_weight_profiles a c, combine_weight_profiles a c] (E P)) ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by
    intro P hP h_loc_3506
    have h_le_1176 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
    have h_loc_5202 := hE P hP
    set E₀ := E P 0 with h_loc_16118
    set E₁ := E P 1 with h_loc_9427
    have h_loc_25010 : E P = ![E₀, E₁] := fin_pair_eta _
    have h_loc_22855 : siegel_uniformization_1 fun o α => ![E₀, E₁] α o := by rw [← h_loc_25010]; exact h_loc_5202.1
    have hunit : IsUnit ((finite_place_sum : ℕ) : ZMod ((P : ℕ) ^ n)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd P.2).2 (h_le_7967 P hP).1).symm
    set β := hunit.unit with h_arg_7427
    have hβ : (β : ZMod ((P : ℕ) ^ n)) = (finite_place_sum : ZMod ((P : ℕ) ^ n)) := hunit.unit_spec
    set h_loc_9778 : characteristic_locus → ZMod ((P : ℕ) ^ n) := fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + 1 * E₀ o with h_ne_zero_84
    have d1 : dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P n ![a, c] ![E₀, h_loc_9778]) ≤ f P := by
      rw [prime_power_weight_bound_2 w h_le_1176 ha hc (fun m μ => hca m μ) h_loc_22855 β 1, ← h_loc_25010]
      exact hfy P hP (E P) h_loc_5202
    set G' : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n) := fun α => prime_power_lift_condition_reindex g (E P α) with hG'
    have h_loc_3896 : prime_power_residue_condition_1 (local_component_lifting S) G' (fun α => prime_power_lift_condition_reindex g (V α)) := prime_power_residue_condition_reindex h_loc_5202 hloc g
    have h_loc_24807 := h_arg_11108 P hP G' h_loc_3896
    set F' : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n) := ![h_loc_9778, fun o => -E₁ o] with hF'
    have h_loc_14964 : siegel_uniformization_1 fun o α => F' α o := by
      have h1 := h_loc_22855.comp (uniform_fibers_of_equiv (unit_pair_equiv β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have hvm : ∀ o, prime_power_lift_condition_reindex g (V 0) o = V 0 o + (finite_place_sum : ℤ) * V 1 o := fun o => congrFun hg0 o
    have h_loc_7368 : ∀ o, prime_power_lift_condition_reindex g (V 1) o = -V 1 o := fun o => congrFun hg1 o
    have hpr : ∀ α, thi_100 (fun o => G' α o ≠ F' α o) ≤ 3 * local_component_lifting S := by
      have height_cons_one_le_sum := h_loc_3896.2 0
      have hv1 := h_loc_3896.2 1
      have he0 := h_loc_5202.2 0
      have he1 := h_loc_5202.2 1
      intro α
      fin_cases α
      · have hsub := (WeightFiltrationSplitting.measure_le_add_of_cover (A := fun o => G' 0 o ≠ F' 0 o)
          (B := fun o => G' 0 o ≠ derivation_residue_set _ (prime_power_lift_condition_reindex g (V 0)) o)
          (C := fun o => E P 0 o ≠ derivation_residue_set _ (V 0) o ∨ E P 1 o ≠ derivation_residue_set _ (V 1) o) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h2, h3⟩ := hno
            apply ho
            rw [h1]
            simp only [derivation_residue_set, hvm, hF', h_ne_zero_84, Matrix.cons_val_zero] at h2 h3 ⊢
            rw [show E₀ o = _ from h2, show E₁ o = _ from h3, hβ]
            push_cast
            ring).trans (add_le_add le_rfl (WeightFiltrationSplitting.measure_le_add_of_cover fun o ho => ho))
        simp only [Fin.zero_eta, Fin.isValue] at hsub ⊢
        linarith
      · have hsub := (WeightFiltrationSplitting.measure_le_add_of_cover (A := fun o => G' 1 o ≠ F' 1 o)
          (B := fun o => G' 1 o ≠ derivation_residue_set _ (prime_power_lift_condition_reindex g (V 1)) o)
          (C := fun o => E P 1 o ≠ derivation_residue_set _ (V 1) o) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h3⟩ := hno
            apply ho
            rw [h1]
            simp only [derivation_residue_set, h_loc_7368, hF', Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at h3 ⊢
            rw [show E₁ o = _ from h3]
            push_cast
            ring)
        simp only [Fin.mk_one, Fin.isValue] at hsub ⊢
        linarith
    have h_le_4873 : dist (w.homogeneous_mem_span_of_degree_gt P n ![a, c] G') (w.homogeneous_mem_span_of_degree_gt P n ![a, c] F') ≤ S⁻¹ ^ 4 := by
      have h_le_110 : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hM := w.weighted_residue_comparison P hab noe_100 h_loc_3896.1 h_loc_14964 (τ' := 3 * local_component_lifting S) (by linarith) hτ1 hpr
      have hk := scaled_entropy_error_le_inv_pow (τ' := 3 * local_component_lifting S) (h := (n : ℝ) * Real.log P) hS (by linarith)
        (by linarith) h_le_110 (hn P hP)
      have hκ : 0 ≤ int_to_lex_product (3 * local_component_lifting S) (n * Real.log P) := Real.sqrt_nonneg _
      have hmul : 4 * S * ((Fintype.card (Fin 2) : ℕ) : ℝ) * int_to_lex_product (3 * local_component_lifting S) (n * Real.log P) ≤
          4 * S * S * int_to_lex_product (3 * local_component_lifting S) (n * Real.log P) := by
        have h0 : 0 ≤ 4 * S * int_to_lex_product (3 * local_component_lifting S) (n * Real.log P) := mul_nonneg (by linarith) hκ
        have h_le_950 : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by simp; linarith
        nlinarith
      exact hM.trans (hmul.trans hk)
    have h_loc_3759 : w.homogeneous_mem_span_of_degree_gt P n ![a, c] F' = w.homogeneous_mem_span_of_degree_gt P n ![c, a] ![E₀, h_loc_9778] := by
      have hs := prime_power_weight_bound_2 w h_le_1176 ha hc (fun m μ => hca m μ) h_loc_14964 β 1
      have h_loc_24996 : (fun o => (β : ZMod ((P : ℕ) ^ n)) * (fun o => -E₁ o) o + 1 * h_loc_9778 o) = E₀ := by
        funext o
        simp only [h_ne_zero_84]
        ring
      rw [h_loc_24996] at hs
      rw [hF', ← hs, homogeneous_pair_swap w h_le_1176]
    have d2 : dist (w.A.map_105 P y₂) (w.homogeneous_mem_span_of_degree_gt P n ![c, a] ![E₀, h_loc_9778]) ≤ f₂ P + S⁻¹ ^ 4 := by
      rw [← h_loc_3759]
      exact (dist_triangle _ _ _).trans (add_le_add h_loc_24807 h_le_4873)
    have h_loc_12803 : siegel_uniformization_1 fun o α => ![E₀, h_loc_9778] α o := by
      have h1 := h_loc_22855.comp (uniform_fibers_of_equiv (unit_pair_dual_equiv β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have h_loc_21451 := homogeneous_pair_symmetrization w h_le_1176 ha hc h_loc_12803
    have hT : w.homogeneous_mem_span_of_degree_gt P n ![combine_weight_profiles a c, combine_weight_profiles a c] (E P) =
        w.homogeneous_mem_span_of_degree_gt P n ![combine_weight_profiles a c, combine_weight_profiles a c] ![E₀, h_loc_9778] := by
      rw [h_loc_25010, prime_power_weight_bound_2 w h_le_1176 hb hb (fun _ _ => le_rfl) h_loc_22855 β 1]
    rw [hT, ← h_loc_21451]
    calc dist (w.A.map_105 P z) ((1 / 2 : ℝ≥0) • w.homogeneous_mem_span_of_degree_gt P n ![a, c] ![E₀, h_loc_9778] ⊞₂
          (1 / 2 : ℝ≥0) • w.homogeneous_mem_span_of_degree_gt P n ![c, a] ![E₀, h_loc_9778])
        ≤ dist (w.A.map_105 P z) (w.A.map_105 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.map_105 P ((1 / 2 : ℝ≥0) • y₂)) +
          dist (w.A.map_105 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.map_105 P ((1 / 2 : ℝ≥0) • y₂))
            ((1 / 2 : ℝ≥0) • w.homogeneous_mem_span_of_degree_gt P n ![a, c] ![E₀, h_loc_9778] ⊞₂ (1 / 2 : ℝ≥0) • w.homogeneous_mem_span_of_degree_gt P n ![c, a] ![E₀, h_loc_9778]) :=
          dist_triangle _ _ _
      _ ≤ G⁻¹ + (dist (w.A.map_105 P ((1 / 2 : ℝ≥0) • y)) ((1 / 2 : ℝ≥0) • w.homogeneous_mem_span_of_degree_gt P n ![a, c] ![E₀, h_loc_9778]) +
          dist (w.A.map_105 P ((1 / 2 : ℝ≥0) • y₂)) ((1 / 2 : ℝ≥0) • w.homogeneous_mem_span_of_degree_gt P n ![c, a] ![E₀, h_loc_9778])) :=
          add_le_add h_loc_3506 (dist_translate_scaled_sum _ _ _ _)
      _ = G⁻¹ + (1 / 2 * dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P n ![a, c] ![E₀, h_loc_9778]) +
          1 / 2 * dist (w.A.map_105 P y₂) (w.homogeneous_mem_span_of_degree_gt P n ![c, a] ![E₀, h_loc_9778])) := by
          rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, MetricCone.dist_smul_smul, h_loc_2946]
      _ ≤ G⁻¹ + (1 / 2 * f P + 1 / 2 * (f₂ P + S⁻¹ ^ 4)) := by gcongr
      _ ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by linarith
  have h_le_1650 : ∀ P, 0 ≤ (f P + f₂ P) / 2 := fun P => by
    have := eq_zero_of_rat_mul_integral P
    have := h_arg_3812 P
    positivity
  have has_independent_restrictions : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) ≤ e := by
    have h1 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) =
        (∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * f₂ P) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [h1]
    linarith
  have h_le_1608 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + G⁻¹ ≤ S ^ 7 := by
    have h1 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_loc_8553 : ω.hol_101 (S⁻¹ ^ 9) fun P =>
      dist (w.A.map_105 P z) (w.homogeneous_mem_span_of_degree_gt P n ((fun _ => ![combine_weight_profiles a c, combine_weight_profiles a c]) P) (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 :=
    indexed_polynomial_family_parameter_condition.hol_101.mono ω h_le_1494 rational_field_compatibility fun P hP h_loc_3506 => key P hP h_loc_3506.1
  have h_mem_361 : ∀ P ∈ ω.S, prime_power_residue_condition_1 (4 * local_component_lifting S) (E P) V := fun P hP => prime_power_residue_condition_mono (hE P hP) (by linarith)
  have hfin := w.rational_scale_sum_estimate hreg h_loc_3113 hz h_le_1608 E h_mem_361 h_le_1650 (by linarith) has_independent_restrictions h_loc_8553
  refine hfin.mono ?_ ?_
  · have hle_124 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
    have h1 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
    have h2 : (10 : ℝ) ^ 4 * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G ≤ S ^ 2 * S ^ 4 * S := by
      have h3 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 ≤ S ^ 4 := by linarith
      gcongr
    have h4 : S ^ 2 * S ^ 4 * S ≤ S ^ 30 := by
      rw [show S ^ 2 * S ^ 4 * S = S ^ 7 by ring]
      exact pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  · have h1 : 0 ≤ 1 / S := by positivity
    have h2 : (2 : ℝ) / S = 2 * (1 / S) := by ring
    linarith


end PrimeDistribution_7
end com_125
