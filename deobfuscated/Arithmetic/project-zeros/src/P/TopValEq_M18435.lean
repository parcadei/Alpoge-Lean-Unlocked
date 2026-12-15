module

public import P.RationalUltrascale_M24752
import P.IndependentPairApproximation_M17583
import P.BilinearFormLeResidue_M16892
import P.FinsetSumCharacterCongr_M81169
import P.ExistsMaximalIdealOfValuation_M89781
import P.EntropyLeOfObservable_M67268
import P.PrimePowerLiftConditionReindex_M74183
import P.BoundedParameterSetOfLoc_M68071
import P.ExistsUniformAdjointResidualBound_M84161
import P.DisjointAverageNormDistBounds_M28661
import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.ResidueThresholds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone

theorem div_mod_mul_add {Q a b : ℕ} (hb : b < Q) : (a * Q + b) / Q = a ∧ (a * Q + b) % Q = b := by
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem high_part_add_lt {q₀ m k : ℕ} [NeZero q₀] (uniform_intermediate_valuation_condition_1 : m ≤ k) (c : ZMod (q₀ ^ k)) {x : ℕ} (hx : x < q₀ ^ m) :
    c.val / q₀ ^ m * q₀ ^ m + x < q₀ ^ k := by
  have hN : q₀ ^ k = q₀ ^ (k - m) * q₀ ^ m := by rw [← pow_add, Nat.sub_add_cancel uniform_intermediate_valuation_condition_1]
  have hV : c.val / q₀ ^ m < q₀ ^ (k - m) :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt c) (by rw [hN, mul_comm]))
  calc c.val / q₀ ^ m * q₀ ^ m + x < c.val / q₀ ^ m * q₀ ^ m + q₀ ^ m := Nat.add_lt_add_left hx _
    _ = (c.val / q₀ ^ m + 1) * q₀ ^ m := by ring
    _ ≤ q₀ ^ (k - m) * q₀ ^ m := Nat.mul_le_mul_right _ hV
    _ = q₀ ^ k := hN.symm

def low (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) : ZMod (q₀ ^ m) := (c.val : ZMod (q₀ ^ m))

def top (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) : ZMod (q₀ ^ k) :=
  ((c.val / q₀ ^ m * q₀ ^ m + x.val : ℕ) : ZMod (q₀ ^ k))

section Digits

variable {q₀ m k : ℕ} [NeZero q₀]

theorem low_val_eq_mod (c : ZMod (q₀ ^ k)) : (low q₀ m k c).val = c.val % q₀ ^ m := by
  unfold low; rw [ZMod.val_natCast]

theorem top_val_eq (uniform_intermediate_valuation_condition_1 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val = c.val / q₀ ^ m * q₀ ^ m + x.val := by
  unfold top; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (high_part_add_lt uniform_intermediate_valuation_condition_1 c (ZMod.val_lt x))]

theorem adjoin_ratios_eq_top (uniform_intermediate_valuation_condition_1 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val / q₀ ^ m = c.val / q₀ ^ m := by
  rw [top_val_eq uniform_intermediate_valuation_condition_1]; exact (div_mod_mul_add (ZMod.val_lt x)).1

theorem top_val_mod_pow (uniform_intermediate_valuation_condition_1 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val % q₀ ^ m = x.val := by
  rw [top_val_eq uniform_intermediate_valuation_condition_1]; exact (div_mod_mul_add (ZMod.val_lt x)).2

theorem top_add_low (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    top q₀ m k c x + (((low q₀ m k c).val : ℤ) : ZMod (q₀ ^ k)) = c + (x.val : ZMod (q₀ ^ k)) := by
  rw [low_val_eq_mod, Int.cast_natCast]
  unfold top
  rw [← Nat.cast_add]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  rw [← Nat.cast_add]
  congr 1
  rw [Nat.add_right_comm, Nat.div_add_mod']

theorem bijective_digit_swap (uniform_intermediate_valuation_condition_1 : m ≤ k) :
    Function.Injective fun p : ZMod (q₀ ^ k) × ZMod (q₀ ^ m) => (top q₀ m k p.1 p.2, low q₀ m k p.1) := by
  rintro ⟨c, x⟩ ⟨c', x'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := congrArg ZMod.val h1
  have e2 : c.val % q₀ ^ m = c'.val % q₀ ^ m := by
    rw [← low_val_eq_mod, ← low_val_eq_mod, h2]
  have height_ratio_le : c.val / q₀ ^ m = c'.val / q₀ ^ m := by
    rw [← adjoin_ratios_eq_top uniform_intermediate_valuation_condition_1 c x, ← adjoin_ratios_eq_top uniform_intermediate_valuation_condition_1 c' x', e1]
  have hc : c.val = c'.val :=
    calc c.val = c.val / q₀ ^ m * q₀ ^ m + c.val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
      _ = c'.val / q₀ ^ m * q₀ ^ m + c'.val % q₀ ^ m := by rw [height_ratio_le, e2]
      _ = c'.val := Nat.div_add_mod' _ _
  have hx : x.val = x'.val := by
    rw [← top_val_mod_pow uniform_intermediate_valuation_condition_1 c x, ← top_val_mod_pow uniform_intermediate_valuation_condition_1 c' x', e1]
  exact Prod.ext (ZMod.val_injective _ hc) (ZMod.val_injective _ hx)

end Digits

theorem digit_scale_weight_estimate (w : com_125.FlatUltrafilterModel) {sc : RationalUltrascale} {q₀ m k : ℕ} [NeZero q₀] (uniform_intermediate_valuation_condition_1 : m ≤ k)
    {a η : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc (q₀ ^ k) a) (J' : w.InvariantPairApproximation sc (q₀ ^ k) η)
    (hle : ∀ j μ, a j μ ≤ η j μ) (height_bound_scaled_monomial : 4 * (q₀ : ℝ) ^ m ≤ sc.τ * (q₀ : ℝ) ^ k) {ε₀ : ℝ}
    (h_loc_8795 : ∀ X : characteristic_locus → ZMod (q₀ ^ k), siegel_uniformization_1 X →
      matrix_family_bilinear_form (J'.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (X o).val / q₀ ^ m) ≤ ε₀)
    {M : characteristic_locus → ZMod (q₀ ^ k)} {X₀ : characteristic_locus → ZMod (q₀ ^ m)} (analytic_differentiability_14 : siegel_uniformization_1 (exi_114 M X₀)) :
    matrix_family_bilinear_form (J.Y fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction M) ≤
      ε₀ + 1000 * sc.e * sc.T + 50 * sc.e * Real.sqrt sc.T := by
  classical
  set L := fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))
  set r : characteristic_locus → ZMod (q₀ ^ m) := fun o => low q₀ m k (M o)
  set L₀ : characteristic_locus → ZMod (q₀ ^ k) := fun o => top q₀ m k (M o) (X₀ o)
  set V : characteristic_locus → ℕ := fun o => (L₀ o).val / q₀ ^ m
  have h_loc_8730 : siegel_uniformization_1 M := siegel_uniformization_fst_of_prod_1 analytic_differentiability_14
  have hML : Loc M := h_loc_8730.1
  have h_loc_7251 : siegel_uniformization_1 (exi_114 L₀ r) :=
    siegel_uniformization_comp_equiv analytic_differentiability_14 (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (bijective_digit_swap uniform_intermediate_valuation_condition_1)))
  obtain ⟨h_arg_8004, h_loc_16199, hind⟩ := uniform_pair_iff.mp h_loc_7251
  have h_lt_1324 : Loc r := h_loc_16199.1
  have hrM : observable_relation r M := fun ω ω' h => by
    show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h]
  have h_loc_11910 : observable_relation V L₀ := fun ω ω' h => by
    show (L₀ ω).val / q₀ ^ m = (L₀ ω').val / q₀ ^ m; rw [h]
  have h_subset_62 : Loc V := Loc.smooth_curve_pair_function h_arg_8004.1 h_loc_11910
  have h_mem_97 : ∀ o, V o = (M o).val / q₀ ^ m := fun o => adjoin_ratios_eq_top uniform_intermediate_valuation_condition_1 (M o) (X₀ o)
  have hN : Real.log ((q₀ ^ k : ℕ) : ℝ) ≤ sc.T := J.measure_eq_1
  have h_loc_13571 : H M = Real.log ((q₀ ^ k : ℕ) : ℝ) := by rw [h_loc_8730.H, ZMod.card]
  have h_loc_2273 : H r ≤ sc.G := le_trans (entropy_le_of_observable hML hrM) (by rw [h_loc_13571]; exact hN.trans sc.cubic_splitting_bound)
  have analytic_polynomial_condition_94 : H V ≤ sc.T := le_trans (entropy_le_of_observable h_arg_8004.1 h_loc_11910) (by rw [h_arg_8004.H, ZMod.card]; exact hN)
  have h_le_6398 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction M) ≤ √sc.T := by
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), local_value_sq_eq hML, h_loc_13571]; exact Real.sqrt_le_sqrt hN
  have h1 := MetricCone.pairing_box_add_of_opposite (witt_lift_matrix_condition w.A.toNormalizedMeasureAction M) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction r) (J.Y L)
  have h2 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction M) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction r) = H r := pairing_eq_entropy_of_observable hML hrM
  let infinite_place_bounds_1 : ZMod (q₀ ^ m) → ℤ := fun c => (c.val : ℤ)
  have hκ : ∀ c, |((infinite_place_bounds_1 c : ℤ) : ℝ)| ≤ sc.τ * ((q₀ ^ k : ℕ) : ℝ) / 4 := by
    intro c
    have hc : (c.val : ℝ) < (q₀ : ℝ) ^ m := by exact_mod_cast ZMod.val_lt c
    show |((c.val : ℤ) : ℝ)| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    linarith
  have h_loc_20222 := FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation w J h_arg_8004 h_lt_1324 hind h_loc_2273 infinite_place_bounds_1 hκ
  have h_loc_2546 : valuation_of_directional_difference L₀ (infinite_place_bounds_1 ∘ r) = L := by
    funext o; exact top_add_low (M o) (X₀ o)
  rw [h_loc_2546] at h_loc_20222
  have h3 := MetricCone.pairing_sub_profile_bound (witt_lift_matrix_condition w.A.toNormalizedMeasureAction M) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction r ⊞₂ J.Y L)
    (witt_lift_matrix_condition w.A.toNormalizedMeasureAction r ⊞₂ J.Y L₀)
  have h4 : dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction r ⊞₂ J.Y L) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction r ⊞₂ J.Y L₀) ≤ 50 * sc.e := by
    rw [binary_sum_comm (witt_lift_matrix_condition w.A.toNormalizedMeasureAction r), binary_sum_comm (witt_lift_matrix_condition w.A.toNormalizedMeasureAction r)]; exact h_loc_20222
  have height_bound_prod : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction M) *
      dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction r ⊞₂ J.Y L) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction r ⊞₂ J.Y L₀) ≤ √sc.T * (50 * sc.e) :=
    mul_le_mul h_le_6398 h4 dist_nonneg (Real.sqrt_nonneg _)
  have h_loc_11005 : Indep r V := hind.symm.mono (random_variable_relation_refl r) h_loc_11910
  have h_le_5627 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction M = witt_lift_matrix_condition w.A.toNormalizedMeasureAction r ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction V := by
    rw [← (independent_sum_and_orthogonality h_loc_11005).1]
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h' : r ω = r ω' ∧ V ω = V ω' := Prod.mk.inj h
      have e1 : (M ω).val % q₀ ^ m = (M ω').val % q₀ ^ m :=
        (low_val_eq_mod (M ω)).symm.trans ((congrArg ZMod.val h'.1).trans (low_val_eq_mod (M ω')))
      have e2 : (M ω).val / q₀ ^ m = (M ω').val / q₀ ^ m := (h_mem_97 ω).symm.trans (h'.2.trans (h_mem_97 ω'))
      refine ZMod.val_injective _ ?_
      calc (M ω).val = (M ω).val / q₀ ^ m * q₀ ^ m + (M ω).val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
        _ = (M ω').val / q₀ ^ m * q₀ ^ m + (M ω').val % q₀ ^ m := by rw [e1, e2]
        _ = (M ω').val := Nat.div_add_mod' _ _
    · show (r ω, V ω) = (r ω', V ω')
      rw [Prod.mk.injEq]
      exact ⟨by show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h], by rw [h_mem_97, h_mem_97, h]⟩
  have h_mem_2089 := (PrimeAverages.orthogonal_dist_sq_add (W := w.A.toNormalizedMeasureAction) hind.symm (mem_polar_cone_of_local h_lt_1324) (bounded_parameter_set_of_loc h_lt_1324)
    (bou_100.mono (bounded_parameter_set_of_loc h_subset_62) h_loc_11910) (J.fix L₀ h_arg_8004) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul] at h_mem_2089
  rw [local_value_sq_eq h_lt_1324] at h_mem_2089
  have h5 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction M) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction r ⊞₂ J.Y L₀) =
      H r + matrix_family_bilinear_form (J.Y L₀) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) := by
    rw [h_le_5627, matrix_family_pairing_comm (J.Y L₀)]
    linarith [h_mem_2089]
  have hmono := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.ultrascale_uniformization_estimate w J J' hle h_arg_8004 h_subset_62 analytic_polynomial_condition_94
  have hf : matrix_family_bilinear_form (J'.Y L₀) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ≤ ε₀ := h_loc_8795 L₀ h_arg_8004
  rw [matrix_family_pairing_comm]
  linarith [(abs_sub_le_iff.mp h3).1]

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.ResidueThresholds
