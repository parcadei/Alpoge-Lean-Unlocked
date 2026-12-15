module
public import P.EvalValuationSubringCompatibility_M82553
public import P.WeightedPrimeComponentEq_M13231
public import P.UniformizationCoord_M89846
public import P.PairingResidueWeights_M05742
public import P.FinsetSumMemCone_M24116
public import P.HomogeneousFormBound_M62594

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PolynomialMoments.PolynomialDensity

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.ring_lift_compatible ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Filter.NormalizedActionData

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}

theorem sign_order_add {a b : SignOrderData r} (ha : sign_order_condition_1 n a) (hb : sign_order_condition_1 n b) : sign_order_condition_1 n (a + b) := by
  intro i
  obtain ⟨map_tensor_action_1, ⟨A, hA⟩, adjoin_bound_of_polynomial_relation, norm_sub_real_le_one_add_im⟩ := ha i
  obtain ⟨combine_algebra_blocks, ⟨B, hB⟩, pulled_back_operator_condition, analytic_action_of_algebraic_data⟩ := hb i
  refine ⟨fun m => (map_tensor_action_1 m).add (combine_algebra_blocks m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (adjoin_bound_of_polynomial_relation m μ) (pulled_back_operator_condition m μ), fun m hm => ?_⟩
  funext μ
  simp [Pi.add_apply, norm_sub_real_le_one_add_im m hm, analytic_action_of_algebraic_data m hm]

theorem bounded_parameter_of_coordinate {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (k : Fin κ) {y : W.M.F}
    (h : bou_100 (fun ω => Z ω k) y) : bou_100 Z y :=
  h.mono fun _ _ hω => congrFun hω k

theorem bounded_optional_weight_sum {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z)
    {a : SignOrderData r} (ha : sign_order_condition_1 n a) (s : Finset (Fin κ)) (w : marked_geometric_fiber) :
    admissible_parameter (prime_power_fiber_scaling_finset_sum s fun k => optional_residue_weight S n a (fun ω => Z ω k) w) := by
  refine bou_100.parameter_condition_of_local ?_ int_109.1
  have key : ∀ l : List (Fin κ),
      bou_100 Z ((l.map fun k => optional_residue_weight S n a (fun ω => Z ω k) w).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun g _ => pri_109 g
    | cons k l ih =>
      exact com_125.Cone.bounded_parameter_set_add (bounded_parameter_of_coordinate k (bounded_optional_residue_weight S ha (ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeResidueWeight.uniformization_coord int_109 k) w)) ih
  exact key s.toList

theorem optional_weight_sum_erase {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {a : SignOrderData r}
    (ha : sign_order_condition_1 n a) (k : Fin κ) (w : marked_geometric_fiber) :
    marked_fiber_measure S n a Z w = optional_residue_weight S n a (fun ω => Z ω k) w ⊞₂
      prime_power_fiber_scaling_finset_sum (Finset.univ.erase k) fun k' => optional_residue_weight S n a (fun ω => Z ω k') w := by
  classical
  obtain ⟨ℒ, h_arg_13434, hmem, -⟩ := PrimeIntegrals_3.exists_residue_weight_cone S int_109 w
  unfold marked_fiber_measure
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
  exact com_125.Cone.LocalResidueMeasures.finset_sum_character_insert h_arg_13434 (Finset.notMem_erase k _) fun i _ => hmem a ha i

end ExtendedRiemannHypothesis_1.Filter.PolynomialMoments.PolynomialDensity

namespace ExtendedRiemannHypothesis_1.Filter.PolynomialMoments

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.ring_lift_compatible ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Filter.NormalizedActionData

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}

theorem valuation_compatibility_estimate (hW : com_125.pri_102) (hp : 7 ≤ p) (hn : 1 ≤ n)
    {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z)
    {f g : (ZMod p)[X]} {e : Fin 3 → ℕ} {t : marked_geometric_fiber} (h_loc_3150 : eval_valuation_subring_compatibility p f g e t)
    {σ : SignOrderData r} (hσ : sign_order_condition_1 n σ) (h_loc_2414 : prime_sign_condition p σ)
    (y y₀ : Fin 3 → SignOrderData r) (hy : ∀ v, sign_order_condition_1 n (y v)) (definable_irreducible_chart_criterion : ∀ v, denominator_growth_condition p (y v))
    (hy₀ : ∀ v, sign_order_condition_1 n (y₀ v)) (h_loc_13143 : ∀ v, denominator_growth_condition p (y₀ v))
    (weight_difference_bound : ∀ v, sign_order_weight_condition p (fun μ => ((e v : ℝ) * μ).toNNReal) (y v)) (hy0 : ∀ v, e v = 0 → y v = 0) :
    (κ : ℝ) * (∑ v, (sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ) - (polynomial_pair_index f g : ℝ) * sign_order_measure p n σ) ≤
      matrix_family_bilinear_form (real_place_factor p (projective_residues_1 p) (fun x => marked_fiber_measure S n (y (projective_residue_class p x) + y₀ (projective_residue_class p x)) Z (faithful_killing_representation (projective_residue_class p x))) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)))
        (marked_fiber_measure S n σ Z t) := by
  classical
  obtain ⟨hfg, hδ, hfix, ht⟩ := h_loc_3150
  obtain ⟨z, hz⟩ : ∃ z, z = real_place_factor p (projective_residues_1 p)
      (fun x => marked_fiber_measure S n (y (projective_residue_class p x) + y₀ (projective_residue_class p x)) Z (faithful_killing_representation (projective_residue_class p x))) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)) := ⟨_, rfl⟩
  rw [← hz]
  have h_loc_7969 : ∀ v, sign_order_condition_1 n (y v + y₀ v) := fun v => PolynomialDensity.sign_order_add (hy v) (hy₀ v)
  have h_loc_3813 : ∀ k : Fin κ, ∑ v, (sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ) - (polynomial_pair_index f g : ℝ) * sign_order_measure p n σ ≤
      matrix_family_bilinear_form z (optional_residue_weight S n σ (fun ω => Z ω k) t) := by
    intro k
    have h_lt_1098 : siegel_uniformization_1 fun ω => Z ω k := ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeResidueWeight.uniformization_coord int_109 k
    have key := projective_polynomial_pair_estimate S hW hn h_lt_1098 hσ h_loc_2414 f g hfg hδ (projective_residues_1 p) (fun x => e (projective_residue_class p x))
      (fun x hx hex => by
        have h := hfix (projective_residue_class p x) hex
        rwa [PrimeIntegrals_3.projective_residue_left_inverse hx] at h)
      (fun x => y (projective_residue_class p x)) (fun x => y₀ (projective_residue_class p x)) (fun _ => hy _) (fun _ hx => hy0 _ hx)
      (fun _ => hy₀ _) (fun _ => h_loc_13143 _) (fun x i l μ hμ _ => weight_difference_bound (projective_residue_class p x) i l μ hμ)
      (PrimeIntegrals_3.projective_matrix_point p) (PrimeIntegrals_3.projective_matrix_point p) PrimeIntegrals_3.projective_matrix_point_left_inverse PrimeIntegrals_3.projective_matrix_point_left_inverse
      (fun _ _ => definable_irreducible_chart_criterion _)
      (fun x => prime_power_fiber_scaling_finset_sum (Finset.univ.erase k) fun k' =>
        optional_residue_weight S n (y (projective_residue_class p x) + y₀ (projective_residue_class p x)) (fun ω => Z ω k') (PrimeIntegrals_3.projective_matrix_point p x))
      (fun _ => PolynomialDensity.bounded_optional_weight_sum S int_109 (h_loc_7969 _) _ _) (some 0) t ht
    rw [PrimeIntegrals_3.sum_projective_residue_class (fun v => sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ)] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    rw [hz]
    apply real_place_factor_congr_1
    intro x hx
    have hnx : PrimeIntegrals_3.projective_matrix_point p x = faithful_killing_representation (projective_residue_class p x) := by
      unfold PrimeIntegrals_3.projective_matrix_point
      rw [if_pos hx]
    rw [hnx, PolynomialDensity.optional_weight_sum_erase S int_109 (h_loc_7969 _) k, optional_residue_weight_add_1 S (hy _) (hy₀ _) h_lt_1098]
  calc (κ : ℝ) * (∑ v, (sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ) - (polynomial_pair_index f g : ℝ) * sign_order_measure p n σ)
      = ∑ _k : Fin κ, (∑ v, (sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ) - (polynomial_pair_index f g : ℝ) * sign_order_measure p n σ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ k : Fin κ, matrix_family_bilinear_form z (optional_residue_weight S n σ (fun ω => Z ω k) t) := Finset.sum_le_sum fun k _ => h_loc_3813 k
    _ ≤ matrix_family_bilinear_form z (marked_fiber_measure S n σ Z t) := sum_bilinear_form_le z Finset.univ fun k => optional_residue_weight S n σ (fun ω => Z ω k) t

end ExtendedRiemannHypothesis_1.Filter.PolynomialMoments
