module
public import P.GaloisResidueModelEstimate_M18545
public import P.ExistsCommonSupport_M23833
public import P.DisjointLocalDivisorEstimate_M68621
public import P.LocalSplitCoordinates_M51206
public import P.ApproximateTranslationWeightBound_M73080
public import P.ParameterConditionOfLoc_M13953
public import P.FinitePolynomialSystemEstimate_M25480
public import P.BoundedParameterSetOfLoc_M68071
public import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

namespace RankOneComparisonData
variable (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) {X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair}

open Classical in
theorem siegel_rational_shift_estimate (hX : siegel_uniformization_1 fun o i => X i o) {shi_101 shifted_entries_eq_blocks ŷ Adj_101 : w.W.M.F} {scale_eq_1 : Type} [Fintype scale_eq_1] {Z : characteristic_locus → scale_eq_1}
    {R B B₁ B₂ δ κ' ρ E E₀ U₁ U₂ : ℝ}
    (hyA : w.IsRat shi_101 R B) (h_mem_824 : w.IsRat shifted_entries_eq_blocks R B) (hme_110 : w.local_divisor_weight (D.ν X) shi_101 ≤ U₁) (h_loc_2730 : w.local_divisor_weight (D.ν X) shifted_entries_eq_blocks ≤ U₂)
    (h_le_1245 : dist shi_101 (w.invariant_approximation_element (fun i : κ × Fin D.N => D.unit_scale_pair_approx i.1) (fun i o => reduce_coordinates (add_le_pow_add_succ i.1) (X i o))) ≤ E)
    (h_loc_15222 : dist shifted_entries_eq_blocks (w.invariant_approximation_element (fun i : κ × Fin D.N => D.JB i.1) X) ≤ E)
    (hΦ₁ : w.WeightedFiberEstimate (witt_lift_matrix_condition w.W fun o i => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)) R B₁ δ)
    (hΦ₂ : w.WeightedFiberEstimate (witt_lift_matrix_condition w.W fun o i => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o)) R B₁ δ)
    (int_109 : siegel_uniformization_1 fun o => ((fun i => X i o), Z o))
    (h_arg_7297 : mem_polar_cone_1 ŷ ∧ ŷ.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (fun o i => X i o) ŷ) (h_loc_16118 : dist (D.rank_one_element X) ŷ ≤ E₀)
    (hS : mem_polar_cone_1 Adj_101 ∧ Adj_101.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 Z Adj_101)
    (h_lt_1192 : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.extension_set_of_finset * R * Real.log (100 * R / δ)) ∧
      is_admissible_point S₁ ∧ dist S₁ Adj_101 ≤ κ')
    (hFa : ∃ f : w.W.M.F, w.IsRat f (22 * R + 56) B₂ ∧ is_admissible_point f ∧ dist f (ρ.toNNReal • D.section_coordinate_condition X) ≤ κ')
    (hcap : ∀ p ∈ D.Ps, (w.exists_alg_closed_valuation_extension p).b (ŷ ⊞₂ Adj_101) ((D.ν X).n p) ≤
      ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
      D.g.β / D.ultrascale.T)
    (hip : matrix_family_bilinear_form (ŷ ⊞₂ Adj_101) (D.section_coordinate_condition X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) +
      Fintype.card κ * D.N / D.ultrascale.T)
    (h_loc_6445 : isi_100 (ŷ ⊞₂ Adj_101) ^ 2 ≤ D.ultrascale.T ^ 9)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ')
    (h_le_1469 : κ' ≤ 1) (hρ : 0 < ρ) (hE : 0 ≤ E) (h_le_1408 : 0 ≤ E₀) :
    let R' := 22 * R + 56
    let B' := 2 * B + 2 * B₁ + 100 * w.extension_set_of_finset * R * Real.log (100 * R / δ)
    let exists_ring_maps_with_nilpotent_images := w.local_divisor_measure (D.ν X)
    0 ≤ U₁ + U₂ + 2 * B₁ + B₂ + 100 * w.extension_set_of_finset * R * Real.log (100 * R / δ) + 30 * δ * exists_ring_maps_with_nilpotent_images +
      ∑ p ∈ D.Ps, w.log_place_weight p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.ultrascale.T) +
      ∑ p ∈ D.P₂, w.log_place_weight p * (D.a₂ * (Fintype.card κ * D.N / D.ultrascale.T + D.ultrascale.T ^ 9 / (2 * ρ))) +
      100 * w.extension_set_of_finset ^ 3 * R' * Real.log (100 * w.extension_set_of_finset * R' * (B' + B₂ + 3) / κ') ^ 2 +
      10 * w.extension_set_of_finset * (2 * E + 30 * δ + E₀ + κ') * exists_ring_maps_with_nilpotent_images := by
  dsimp only
  have h_loc_4242 : Loc (fun o (i : κ × Fin D.N) => X i o) := hX.1
  have matrix_field_condition : Indep (fun o (i : κ × Fin D.N) => X i o) Z := siegel_uniformization_1.alg_100 int_109
  have h_loc_11070 : (witt_lift_matrix_condition w.W fun o (i : κ × Fin D.N) => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    (w.W.eventual_residue_invariants (eventual_residue_model_of_local (h_loc_4242.comp fun x (i : κ × Fin D.N) => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (x i)))).1
  have h_loc_13202 : (witt_lift_matrix_condition w.W fun o (i : κ × Fin D.N) => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o)).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    (w.W.eventual_residue_invariants (eventual_residue_model_of_local (h_loc_4242.comp fun x (i : κ × Fin D.N) => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (x i)))).1
  obtain ⟨y, hyR, h_loc_14963, hyU⟩ := ScaleStepHypotheses.exists_common_support w (D.ν X) hyA h_mem_824 hme_110 h_loc_2730 h_le_1245 h_loc_15222 h_loc_11070 h_loc_13202 hΦ₁ hΦ₂ hR hδ hδ1
  have h_le_8049 : dist y ŷ ≤ 2 * E + 30 * δ + E₀ := by
    have h1 : dist y (D.rank_one_element X) ≤ 2 * E + 30 * δ := h_loc_14963
    linarith [dist_triangle y (D.rank_one_element X) ŷ]
  have extension_size_le : 0 ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  have exh_100 : 0 ≤ Real.log (100 * R / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have hB' : 0 ≤ 2 * B + 2 * B₁ + 100 * w.extension_set_of_finset * R * Real.log (100 * R / δ) := by
    have : 0 ≤ 100 * w.extension_set_of_finset * R * Real.log (100 * R / δ) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) extension_size_le) (by linarith : (0:ℝ) ≤ R)) exh_100
      exact this
    linarith
  have hwt : ∀ p : PadicComplexValuation L, 0 ≤ w.log_place_weight p := fun p =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.prop.one_lt.le)) (Nat.cast_nonneg _)
  have ha₂ : 0 ≤ D.a₂ :=
    le_trans (div_nonneg D.g.beta_condition.le (by linarith [D.sc.hundred_le_thirtieth_power])) D.beta_div_scale_le
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := local_divisor_spaces_support _ _
  have hn : ∀ p ∈ (D.ν X).supp, (D.ν X).n p = (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (D.padic_coordinate_value X p) := fun p hp =>
    local_component_eq _ (hsupp ▸ hp)
  have hP₂ : ∀ p ∈ D.P₂, D.padic_coordinate_value X p = D.a₂.toNNReal • D.section_coordinate_condition X := fun p hp => by
    have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.prime_sets_disjoint hp
    simp only [RankOneComparisonData.padic_coordinate_value, if_neg hp']
  obtain ⟨hF0, h_loc_20310, h_le_891⟩ := D.section_finite_action hX
  have hyf : is_admissible_point y := Ext.type_a_weight_parity_condition.parameter_condition_of_loc hyR.fin
  have key := ScaleStepHypotheses.disjoint_local_divisor_estimate w.toMaskedCoefficientBounds w.radial_contraction h_loc_4242 matrix_field_condition.2.1 matrix_field_condition (D.ν X) D.prime_sets_disjoint hsupp (D.padic_coordinate_value X) hn
    (fun p _ => ⟨D.padic_coordinate_mem_polar_cone hX p, D.padic_masked_bounds hX p, D.bounded_padic_coordinates hX p⟩) hP₂ hF0 h_loc_20310 h_le_891 le_rfl hyR hyf h_le_8049
    h_arg_7297.1 h_arg_7297.2.1 h_arg_7297.2.2 hyU hS.1 hS.2.1 hS.2.2 h_lt_1192 hFa (by linarith) hB' hB₂ (by linarith) hκ h_le_1469
    (Real.toNNReal_pos.mpr hρ)
  rw [Real.coe_toNNReal _ ha₂, Real.coe_toNNReal _ hρ.le] at key
  have h1 : ∑ p ∈ D.Ps, w.log_place_weight p * (w.exists_alg_closed_valuation_extension p).b (ŷ ⊞₂ Adj_101) ((D.ν X).n p) ≤
      ∑ p ∈ D.Ps, w.log_place_weight p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.ultrascale.T) :=
    Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcap p hp) (hwt p)
  have h2 : ∑ p ∈ D.P₂, w.log_place_weight p * (D.a₂ * (matrix_family_bilinear_form (ŷ ⊞₂ Adj_101) (D.section_coordinate_condition X) + isi_100 (ŷ ⊞₂ Adj_101) ^ 2 / (2 * ρ))) ≤
      ∑ p ∈ D.P₂, w.log_place_weight p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) +
        Fintype.card κ * D.N / D.ultrascale.T) + D.ultrascale.T ^ 9 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha₂) (hwt p)
    have := div_le_div_of_nonneg_right h_loc_6445 (by positivity : (0:ℝ) ≤ 2 * ρ)
    linarith
  have h3 := D.weighted_log_sum_bound_1 hX
  have h4 : ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * ∑ i : κ × Fin D.N, D.affine_product_remainder_le i.1 p * Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) =
      ∑ p ∈ D.Ps, w.log_place_weight p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) +
      ∑ p ∈ D.P₂, w.log_place_weight p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.FiniteSystemHypotheses i.1))) := by
    rw [Finset.sum_union D.prime_sets_disjoint]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [RankOneComparisonData.affine_product_remainder_le, if_pos hp]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.prime_sets_disjoint hp
      simp only [RankOneComparisonData.affine_product_remainder_le, if_neg hp', if_pos hp, Finset.mul_sum]
  have h5 : ∑ p ∈ D.Ps, w.log_place_weight p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.ultrascale.T) =
      ∑ p ∈ D.Ps, w.log_place_weight p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.ultrascale.T) +
      ∑ p ∈ D.Ps, w.log_place_weight p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add]
    congr 1
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have abv_100 : ∑ p ∈ D.P₂, w.log_place_weight p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) +
        Fintype.card κ * D.N / D.ultrascale.T) + D.ultrascale.T ^ 9 / (2 * ρ))) =
      ∑ p ∈ D.P₂, w.log_place_weight p * (D.a₂ * (Fintype.card κ * D.N / D.ultrascale.T + D.ultrascale.T ^ 9 / (2 * ρ))) +
      ∑ p ∈ D.P₂, w.log_place_weight p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.FiniteSystemHypotheses i.1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith [key, h1, h2, h3, h4, h5, abv_100]

end RankOneComparisonData
end com_125.Field.Quantitative_1
