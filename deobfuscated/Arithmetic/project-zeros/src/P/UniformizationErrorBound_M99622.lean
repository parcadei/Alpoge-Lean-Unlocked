module
public import P.NonnegativeFamilyBoundZero_M44270
public import P.BoundedParameterSetZero_M18810

public import P.IdentityPolynomialPairIndex_M02170
public import P.SignOrderAdd_M19510
public import P.SumQuadraticRange_M48031
public import P.TruncatedWeightEq_M01333
public import P.MeasurableLevelSetBound_M44260
public import P.EvalEqQuadraticRemainder_M11484
public import P.NonnegativeFamilyBoundZero_M44270
public import P.BoundedParameterSetZero_M18810

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.NormalizedActionData

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}

open Polynomial in
private theorem uniformization_error_bound_1 (hW : com_125.pri_102) (hp : 7 ≤ p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z)
    {ε : ℝ} (hε : 0 < ε) {norm_kronecker_eq_mul : ℝ≥0} (h_loc_9611 : 1 ≤ norm_kronecker_eq_mul)
    {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * norm_kronecker_eq_mul) (norm_kronecker_eq_mul : ℝ) ⊆ 𝒥) (h_loc_18809 : 𝒥 ⊆ ima_100 p)
    {U : Set ℝ} (hU : MeasurableSet U) (h_loc_11555 : U ⊆ Set.Ioc (ε * norm_kronecker_eq_mul) (norm_kronecker_eq_mul : ℝ))
    {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / norm_kronecker_eq_mul) = e ∧ 0 < ideal_tuple_condition (μ / norm_kronecker_eq_mul))
    {f g : (ZMod p)[X]} {e' : Fin 3 → ℕ} {t : marked_geometric_fiber} (h_loc_3150 : PolynomialMoments.eval_valuation_subring_compatibility p f g e' t)
    (lie_bracket_eq_zero_of_ne : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * ((polynomial_pair_index f g : ℕ) : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ)) :
    norm_kronecker_eq_mul * r * κ * sign_weight p n (sign_order_of_set r U) + κ * (rational_matrix_point_condition r : ℝ) * norm_kronecker_eq_mul * ∫ μ in U, ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ ≤
      matrix_family_bilinear_form (real_place_factor p (projective_residues_1 p) (fun x => prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
               optional_residue_weight S n ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) • sign_order_data r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (faithful_killing_representation (projective_residue_class p x))) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)))
        (marked_fiber_measure S n (sign_order_of_set r U) Z t) := by
  have h_loc_24525 : (0 : ℝ) < norm_kronecker_eq_mul := by
    have : (1 : ℝ) ≤ norm_kronecker_eq_mul := by exact_mod_cast h_loc_9611
    linarith
  have h_subset_43 : U ⊆ ima_100 p := fun μ hμ => h_loc_18809 (hsub (h_loc_11555 hμ))
  have hT := fun v : Fin 3 => PolynomialMoments.normalized_weight_sign_order (p := p) hrn h_arg_1708 (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v)
  have h_loc_11649 : (fun x => prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
      optional_residue_weight S n ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) • sign_order_data r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun ω => Z ω k) (faithful_killing_representation (projective_residue_class p x))) =
      fun x => marked_fiber_measure S n (sign_order_data r r (PolynomialMoments.localized_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) (e' (projective_residue_class p x)) 𝒥) +
        sign_order_data r r (PolynomialMoments.interval_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) (e' (projective_residue_class p x)) 𝒥)) Z (faithful_killing_representation (projective_residue_class p x)) := by
    funext x
    rw [marked_fiber_measure, (hT (projective_residue_class p x)).2.2.2.2.2.2.1]
  rw [h_loc_11649]
  obtain ⟨-, -, con_105, h_loc_18941, hσ, h_loc_2414⟩ := PolynomialMoments.sign_order_distance_indicator (n := n) hW hrn hU h_subset_43 (hT 0).2.2.2.2.2.2.2.1
  have hB := PolynomialMoments.valuation_compatibility_estimate S hW hp hn int_109 h_loc_3150 hσ h_loc_2414
    (fun v => sign_order_data r r (PolynomialMoments.localized_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥))
    (fun v => sign_order_data r r (PolynomialMoments.interval_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥))
    (fun v => (hT v).1) (fun v => (hT v).2.1) (fun v => (hT v).2.2.1) (fun v => (hT v).2.2.2.1)
    (fun v => (hT v).2.2.2.2.1) (fun v h => (hT v).2.2.2.2.2.1 h)
  refine le_trans ?_ hB
  have hg : ∀ v, sign_order_distance p n (sign_order_data r r (PolynomialMoments.localized_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥)) (sign_order_of_set r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + rational_matrix_point_condition r) / 2 *
        ∫ μ in U, (PolynomialMoments.localized_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (PolynomialMoments.sign_order_distance_indicator (n := n) hW hrn hU h_subset_43 (hT v).2.2.2.2.2.2.2.1).1
  have hG : ∀ v, sign_order_pairing p n (sign_order_data r r (PolynomialMoments.interval_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥)) (sign_order_of_set r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - rational_matrix_point_condition r) / 2 *
        ∫ μ in U, (PolynomialMoments.interval_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (PolynomialMoments.sign_order_distance_indicator (n := n) hW hrn hU h_subset_43 (hT v).2.2.2.2.2.2.2.2).2.1
  have h_le_527 := PolynomialMoments.measurable_level_set_bound (norm_kronecker_eq_mul := norm_kronecker_eq_mul) (by exact_mod_cast h_loc_24525) (b := ε * norm_kronecker_eq_mul) (mul_pos hε h_loc_24525) hU h_loc_11555
    (fun μ hμ => hsub (h_loc_11555 hμ)) he lie_bracket_eq_zero_of_ne hsum ((r : ℝ) * ((r : ℝ) * (r + 1) / 2)) (rational_matrix_point_condition r) (Nat.cast_nonneg _)
  have hk := mul_le_mul_of_nonneg_left h_le_527 (Nat.cast_nonneg (α := ℝ) κ)
  simp only [hg, hG, con_105, h_loc_18941]
  convert hk using 1 <;> ring

theorem prime_measure_uniform_estimate (hW : com_125.pri_102) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_lt_1030 : 20 / ε < p) {norm_kronecker_eq_mul : ℝ≥0} (h_loc_9611 : 1 ≤ norm_kronecker_eq_mul)
    {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * norm_kronecker_eq_mul) (norm_kronecker_eq_mul : ℝ) ⊆ 𝒥) (h_loc_18809 : 𝒥 ⊆ ima_100 p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (h_loc_11555 : U ⊆ Set.Ioc ((norm_kronecker_eq_mul : ℝ) / 2) norm_kronecker_eq_mul) (hD : ∀ μ ∈ U, 0 < ideal_tuple_condition (μ / norm_kronecker_eq_mul)) :
    norm_kronecker_eq_mul * r * κ * sign_weight p n (sign_order_of_set r U) + κ * (rational_matrix_point_condition r : ℝ) * norm_kronecker_eq_mul * ∫ μ in U, ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ ≤
      matrix_family_bilinear_form (real_place_factor p (projective_residues_1 p) (fun x => prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
               optional_residue_weight S n ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) • sign_order_data r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (faithful_killing_representation (projective_residue_class p x))) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)))
        (marked_fiber_measure S n (sign_order_of_set r U) Z (some 0)) := by
  have h_loc_24525 : (0 : ℝ) < norm_kronecker_eq_mul := by
    have : (1 : ℝ) ≤ norm_kronecker_eq_mul := by exact_mod_cast h_loc_9611
    linarith
  obtain ⟨h_loc_3150, exists_weighted_homogeneous_monic_relation⟩ := PolynomialMoments.identity_polynomial_pair_index hp
  have h_subset_85 : U ⊆ Set.Ioc (ε * norm_kronecker_eq_mul) (norm_kronecker_eq_mul : ℝ) := fun μ hμ =>
    ⟨lt_of_le_of_lt (by nlinarith) (h_loc_11555 hμ).1, (h_loc_11555 hμ).2⟩
  refine uniformization_error_bound_1 S hW hp hn hrn int_109 hε h_loc_9611 h_arg_1708 hsub h_loc_18809 hU h_subset_85 (e := fun _ => 1) (fun μ hμ => ⟨?_, hD μ hμ⟩)
    h_loc_3150 (fun _ => le_rfl) ?_
  · funext v
    apply ev_eq_one
    have h1 := (h_loc_11555 hμ).1
    rw [lt_div_iff₀ h_loc_24525]
    linarith
  · rw [exists_weighted_homogeneous_monic_relation]
    simp

theorem prime_measure_uniform_approximation (hW : com_125.pri_102) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_lt_1030 : 20 / ε < p) {norm_kronecker_eq_mul : ℝ≥0} (h_loc_9611 : 1 ≤ norm_kronecker_eq_mul)
    {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * norm_kronecker_eq_mul) (norm_kronecker_eq_mul : ℝ) ⊆ 𝒥) (h_loc_18809 : 𝒥 ⊆ ima_100 p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (h_loc_11555 : U ⊆ Set.Ioc (ε * norm_kronecker_eq_mul) (2 / 5 * norm_kronecker_eq_mul)) {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / norm_kronecker_eq_mul) = e)
    (hD : ∀ μ ∈ U, 0 < ideal_tuple_condition (μ / norm_kronecker_eq_mul)) :
    ∃ t : marked_geometric_fiber, norm_kronecker_eq_mul * r * κ * sign_weight p n (sign_order_of_set r U) + κ * (rational_matrix_point_condition r : ℝ) * norm_kronecker_eq_mul * ∫ μ in U, ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ ≤
      matrix_family_bilinear_form (real_place_factor p (projective_residues_1 p) (fun x => prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
               optional_residue_weight S n ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) • sign_order_data r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (faithful_killing_representation (projective_residue_class p x))) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)))
        (marked_fiber_measure S n (sign_order_of_set r U) Z t) := by
  have h_loc_24525 : (0 : ℝ) < norm_kronecker_eq_mul := by
    have : (1 : ℝ) ≤ norm_kronecker_eq_mul := by exact_mod_cast h_loc_9611
    linarith
  have h_subset_85 : U ⊆ Set.Ioc (ε * norm_kronecker_eq_mul) (norm_kronecker_eq_mul : ℝ) := fun μ hμ =>
    ⟨(h_loc_11555 hμ).1, le_trans (h_loc_11555 hμ).2 (by nlinarith)⟩
  rcases Set.eq_empty_or_nonempty U with h_loc_10578 | ⟨μ₀, hμ₀⟩
  · obtain ⟨h_loc_3150, exists_weighted_homogeneous_monic_relation⟩ := PolynomialMoments.identity_polynomial_pair_index hp
    refine ⟨some 0, uniformization_error_bound_1 S hW hp hn hrn int_109 hε h_loc_9611 h_arg_1708 hsub h_loc_18809 hU h_subset_85 (e := fun _ => 1)
      (fun μ hμ => by rw [h_loc_10578] at hμ; exact absurd hμ (Set.notMem_empty μ)) h_loc_3150 (fun _ => le_rfl) ?_⟩
    rw [exists_weighted_homogeneous_monic_relation]
    simp
  have hx : 0 < μ₀ / norm_kronecker_eq_mul := div_pos (lt_trans (mul_pos hε h_loc_24525) (h_loc_11555 hμ₀).1) h_loc_24525
  have hex : ev (μ₀ / norm_kronecker_eq_mul) = e := he μ₀ hμ₀
  have hA : ∀ v, 0 ≤ A v := fun v => by fin_cases v <;> norm_num [A]
  have hfl : ∀ v, 0 ≤ ⌊A v / (μ₀ / norm_kronecker_eq_mul)⌋ := fun v => Int.floor_nonneg.2 (div_nonneg (hA v) hx.le)
  have he1 : ∀ v, 1 ≤ e v := by
    intro v
    rw [← hex]
    unfold ev
    have := Finset.sum_nonneg (s := Finset.univ.erase v) (fun v' _ => hfl v')
    linarith
  have heN : ∀ v, (((e v).toNat : ℕ) : ℤ) = e v := fun v => Int.toNat_of_nonneg (by linarith [he1 v])
  have hF0 : 0 ≤ ∑ v, ⌊A v / (μ₀ / norm_kronecker_eq_mul)⌋ := Finset.sum_nonneg fun v _ => hfl v
  have hd : (((∑ v, ⌊A v / (μ₀ / norm_kronecker_eq_mul)⌋ + 1).toNat : ℕ) : ℤ) = ∑ v, ⌊A v / (μ₀ / norm_kronecker_eq_mul)⌋ + 1 :=
    Int.toNat_of_nonneg (by linarith)
  have h_mem_2128 : ∑ v, e v = 2 * ∑ v, ⌊A v / (μ₀ / norm_kronecker_eq_mul)⌋ + 3 := by rw [← hex]; exact sum_ev_eq_floor_sum _
  have h_loc_10212 : ∑ v, (e v).toNat = 2 * (∑ v, ⌊A v / (μ₀ / norm_kronecker_eq_mul)⌋ + 1).toNat + 1 := by
    have : ((∑ v, (e v).toNat : ℕ) : ℤ) = ((2 * (∑ v, ⌊A v / (μ₀ / norm_kronecker_eq_mul)⌋ + 1).toNat + 1 : ℕ) : ℤ) := by
      push_cast
      rw [Finset.sum_congr rfl (fun v _ => heN v), h_mem_2128, hd]
      ring
    exact_mod_cast this
  have h_loc_7251 : ∀ v v', v ≠ v' → (∑ v, ⌊A v / (μ₀ / norm_kronecker_eq_mul)⌋ + 1).toNat < (e v).toNat + (e v').toNat := by
    intro v v' h
    have h1 := sum_floor_add_one_lt_pair hx h
    rw [hex] at h1
    have : (((∑ v, ⌊A v / (μ₀ / norm_kronecker_eq_mul)⌋ + 1).toNat : ℕ) : ℤ) < (((e v).toNat + (e v').toNat : ℕ) : ℤ) := by
      push_cast
      rw [heN, heN, hd]
      exact h1
    exact_mod_cast this
  obtain ⟨f, g, e', t, h_loc_3150, hle, hsum'⟩ := PolynomialMoments.exists_compatible_valuation_extension hp (fun v => (e v).toNat) _ h_loc_10212 h_loc_7251
  refine ⟨t, uniformization_error_bound_1 S hW hp hn hrn int_109 hε h_loc_9611 h_arg_1708 hsub h_loc_18809 hU h_subset_85 (e := e)
    (fun μ hμ => ⟨he μ hμ, hD μ hμ⟩) h_loc_3150 (fun v => ?_) ?_⟩
  · rw [← heN v]
    exact_mod_cast hle v
  · have h2 : ((∑ v, (e v).toNat + 2 * polynomial_pair_index f g + 1 : ℕ) : ℤ) ≤ ((2 * ∑ v, e' v : ℕ) : ℤ) := by
      exact_mod_cast hsum'
    push_cast at h2
    rw [Finset.sum_congr rfl (fun v _ => heN v)] at h2
    exact h2

end ExtendedRiemannHypothesis_1.Filter.NormalizedActionData
