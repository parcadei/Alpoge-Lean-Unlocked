module

public import P.ExistsBoundAfterMatrixMap_M59365
public import P.UniformJointFiberBound_M87152
import P.ValuationDataSum_M28683

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.MatrixMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open FiniteIndexData MatrixMeasure_5

variable {w : com_125.FlatUltrafilterModel}

theorem lattice_point_scale_comparison {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_loc_4634 : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, Inv_100 w (Γ' α)) {o : ℝ} (hz : ∀ v α, wit_102 (z v α) (R' / t) o) :
    SquareCornerBounds (has_100 hν pt t R fun v => Inv_100.wei_100 (z v)) (Inv_100.wei_100 fun α => has_100 hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) := by
  intro X hX
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have tan_101 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := exists_ad_nilpotent_eigenvector_of_row_pairings.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => X o α := fun α =>
    uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition _ (uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.piSplitAt α Γ')) X hX)
  choose u hu hud using fun v α => hz v α (fun o => X o α) (h_loc_2770 α)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
  set n : ℕ := Fintype.card σ with hn
  set a : Fin k → σ → w.A.M.F := fun v α => (z v α).Y fun o => X o α with ha
  set scaled_pair_sum : Fin k → σ → w.A.M.F := fun v α => weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • a v α) with h_le_2
  have outside_exceptional_primes : ∀ v α, weighted_atlas_transform.is_bounded_integral_filtration (scaled_pair_sum v α) R' := fun v α => weighted_atlas_transform.bounded_integral_filtration_of_element R' _
  have hfix : ∀ v α, bou_100 (fun o => X o α) (scaled_pair_sum v α) := fun v α =>
    bounded_filtration_smul_2 (bounded_parameter_smul ((z v α).fix _ (h_loc_2770 α)) t) R'
  set F : σ → w.A.M.F := fun α => (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v))
    (pairwise_projective_cross_products_ne_1 hν) (fun v => scaled_pair_sum v α) R' (fun v => outside_exceptional_primes v α)).exi_107.exi_113 q with hF
  set lie_word_valuation_family := wei_102 hν t R (fun v => Inv_100.wei_100 (z v)) X with hDL
  have hlen : (Finset.univ : Finset σ).toList.length = n := by rw [Finset.length_toList, Finset.card_univ]
  have hS : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (((Finset.univ : Finset σ).toList.map (scaled_pair_sum v)).foldr (· ⊞₂ ·) 0)
      ((Finset.univ : Finset σ).toList.length * R') := fun v => filtration_fold_le_length_mul _ (outside_exceptional_primes v)
  set bounded_power_series_subring := unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
    (fun v => ((Finset.univ : Finset σ).toList.map (scaled_pair_sum v)).foldr (· ⊞₂ ·) 0)
    ((Finset.univ : Finset σ).toList.length * R') hS with h_mem_2232
  have h_loc_24869 : lie_word_valuation_family.g = bounded_power_series_subring.g := by rw [hDL, h_mem_2232]; rfl
  have h_mem_2075 : ∀ v, lie_word_valuation_family.z v = weighted_atlas_transform.filtration_eq_self_of_bounded R (t • prime_power_fiber_scaling_finset_sum Finset.univ (a v)) := fun v => by rw [hDL]; rfl
  have h_mem_158 : ∀ v, bounded_power_series_subring.z v = prime_power_fiber_scaling_finset_sum Finset.univ (scaled_pair_sum v) := fun v => by rw [h_mem_2232]; rfl
  have c1 : dist (lie_word_valuation_family.exi_107.exi_113 q) (bounded_power_series_subring.exi_107.exi_113 q) ≤ k * (n * (2 * (t * o) + 3)) := by
    refine (weighted_atlas_transform.dist_eval_le_sum_dist lie_word_valuation_family bounded_power_series_subring h_loc_24869 q tan_101).trans ?_
    calc _ ≤ ∑ _v : Fin k, ((n : ℝ) * (2 * (t * o) + 3)) := Finset.sum_le_sum fun v _ => by
          rw [h_mem_2075, h_mem_158]
          have h_loc_6735 : (Finset.univ : Finset σ).card * R' ≤ R := by rw [Finset.card_univ]; exact h_loc_4634
          have := filtration_smul_compare (R := R) (R' := R') (Finset.univ : Finset σ) ht h_loc_6735
            (u := u v) (a := a v) (fun α => hu v α) (fun α => hud v α)
          rw [Finset.card_univ] at this
          exact this
      _ = k * (n * (2 * (t * o) + 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have c2 : dist (bounded_power_series_subring.exi_107.exi_113 q) (prime_power_fiber_scaling_finset_sum Finset.univ F) ≤ 10 * k * n := by
    have := lattice_uniform_pair_estimate hν exists_ad_nilpotent_eigenvector_of_row_pairings hX outside_exceptional_primes hfix (Finset.univ : Finset σ).toList (Finset.nodup_toList _)
      ((Finset.univ : Finset σ).toList.length * R') hS
    refine this.trans (le_of_eq ?_)
    rw [hlen]
  have hY : (has_100 hν pt t R fun v => Inv_100.wei_100 (z v)).Y X = ((k : ℝ≥0) * t)⁻¹ • (lie_word_valuation_family.exi_107.exi_113 q).exists_maximal_ideal_of_valuation := rfl
  have hY' : (Inv_100.wei_100 fun α => has_100 hν pt t R' fun v => z v α).Y X =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => ((k : ℝ≥0) * t)⁻¹ • (F α).exists_maximal_ideal_of_valuation := rfl
  rw [hY, hY', ← smul_finset_sum_character, ← valuation_sum_character, Ari_102.MetricCone.dist_smul_smul]
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have curve_point_vanishing_of_fiber_hypotheses := Mri_100.dist_normalize_le_of_zero hm (lie_word_valuation_family.exi_107.exi_113 q) (prime_power_fiber_scaling_finset_sum Finset.univ F)
  have h_mem_1479 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [h_mem_1479]
  have prime_condition_of_integral_matrix : (0 : ℝ) < k * t := mul_pos matrix_comparison_of_local_data exc_101
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (n * (2 * (t * o) + 3)) + 10 * k * n) :=
        mul_le_mul_of_nonneg_left (curve_point_vanishing_of_fiber_hypotheses.trans ((dist_triangle _ _ _).trans (add_le_add c1 c2)))
          (inv_nonneg.mpr prime_condition_of_integral_matrix.le)
    _ = (2 * o + 13 / t) * n := by field_simp; ring
    _ ≤ (2 * o + 22 / t) * n := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
        have : (13 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) exc_101.le
        linarith

end ExtendedRiemannHypothesis_1.MatrixMeasure_1
