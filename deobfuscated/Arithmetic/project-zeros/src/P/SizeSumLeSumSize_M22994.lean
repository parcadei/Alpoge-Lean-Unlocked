module

public import P.WeightBoundOfPointwiseLe_M11702
public import P.LocalSizeAddLe_M12783
public import P.ExistsUniformEncodingBounds_M40757
public import P.ResidueAlgebraMapMul_M37888
public import P.ConeSumLeAdd_M07095

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalFieldMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem relative_differential_point_data (E : BlowupSequenceOpenCover L) {m r r' q : ℕ} (h : E.RelativeDifferentialPointData m r q) (hr : r' ≤ r) : E.RelativeDifferentialPointData m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem relative_differential_parameter_le_top (E : BlowupSequenceOpenCover L) {m r q : ℕ} (h : E.RelativeDifferentialPointData m r q) : (q : ℝ) ≤ E.top := by
  have h_le_468 : 0 < E.Υ := pow_pos E.p.1.P.prop.pos _
  rcases h.2.2 with h' | h'
  · exact_mod_cast (Nat.le_mul_of_pos_right q h_le_468).trans h'
  · exact_mod_cast h'.le

open Classical in
theorem conjugate_index_le_complexity (E : BlowupSequenceOpenCover L) (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.conjugate_index_1 f V ≤ E.lie_word_functional_of_graph_condition f := by
  unfold conjugate_index_1 lie_word_functional_of_graph_condition
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

def prime_parameters_of_polynomial_bounds (f : PolynomialListBounds L) : PrimeSumParameters_1 L := fun τ j k => if k < f τ j then 1 else 0

theorem frame_vanishing_transform_eq (E : BlowupSequenceOpenCover L) (f : PolynomialListBounds L) : E.frame_vanishing_and_independence (prime_parameters_of_polynomial_bounds f) = E.exists_multiple_of_eigenvalue_mem f := by
  funext τ k μ
  unfold frame_vanishing_and_independence exists_multiple_of_eigenvalue_mem prime_parameters_of_polynomial_bounds
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem size_sum_le_sum_size {Y : Type} [MetricSpace Y] [MetricCone Y] [Had_100 Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (com_125.FinitePrimeSets_1.cone_sum_le_add _ _).trans (add_le_add le_rfl ih)

theorem encoding_size_family_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (∀ i, E.EncodingSizeBounds m (a i) (q i)) → (∀ i, siegel_uniformization_1 (X i)) →
      isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) ≤ Fintype.card ν * (2 * E.Z ^ 2) := by
  obtain ⟨c₁, h₁⟩ := NumberFieldIntegration_1.sq_common_multiple_le_pairing_add (L := L)
  obtain ⟨c₂, h₂⟩ := NumberFieldIntegration_1.galois_self_pairing_le_cube (L := L)
  refine ⟨c₁ + c₂, fun E hE ν _ _ m a q _ X ha hX => ?_⟩
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.hundred_le_thirtieth_power])
  have hi : ∀ i, isi_100 (E.ℛ.pow_100 (a i) (q i) (X i)) ≤ 2 * E.Z ^ 2 := by
    intro i
    rw [← ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]
    have hsq := h₁ E (hE.mono (by omega)) m (q i) (a i) (X i) (ha i) (hX i)
    have hg := h₂ E (hE.mono (by omega)) m (a i) (ha i).2.2.2.1 (ha i).2.2.1
    have h0 := matrix_norm_nonneg (E.commute_or_bounded_common_multiple (a i) (q i) (X i))
    have h_loc_478 : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]
  unfold residue_family_element
  refine (size_sum_le_sum_size _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hi i).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]

theorem residue_specialization_coordinate (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {r r' : ℕ} (hr : r' ≤ r) {q' : ℕ}
    (W : characteristic_locus → mem_of_coordinate_extension E.w.D q') {q : ι → ℕ} (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (i : ι) (o : characteristic_locus)
    (h : E.exists_residue_specialization r W o = E.matrix_prime_power_coordinates G r X i o) : E.exists_residue_specialization r' W o = E.matrix_prime_power_coordinates G r' X i o := by
  funext d
  have hd := congrArg (ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r'))) (congrFun h d)
  simpa [exists_residue_specialization, matrix_prime_power_coordinates, basis_coordinates_mod, Finset.sum_apply, map_sum, map_zsmul, map_intCast,
    ZMod.cast_mul (pow_dvd_pow E.P hr), ZMod.cast_intCast (pow_dvd_pow E.P hr)] using hd

theorem residue_specialization_matrix (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q q' : ι → ℕ}
    (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (X' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)) (i : ι) (o : characteristic_locus)
    (h : ∀ j, G i j ≠ 0 → E.exists_residue_specialization r (X j) o = E.exists_residue_specialization r (X' j) o) : E.matrix_prime_power_coordinates G r X i o = E.matrix_prime_power_coordinates G r X' i o := by
  unfold matrix_prime_power_coordinates
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : G i j = 0
  · simp [hj]
  · rw [h j hj]

theorem nonzero_entry_index {μ : Type} [DecidableEq μ] {G : Matrix (Option μ) (Option μ) ℤ} (hG : G = 1 ∨ G = augmented_integer_matrix_1 μ)
    (i j : Option μ) (h : G i j ≠ 0) : j = i ∨ j = none := by
  rcases hG with rfl | rfl
  · by_contra hc
    push_neg at hc
    exact h (Matrix.one_apply_ne (Ne.symm hc.1))
  · unfold augmented_integer_matrix_1 at h
    split_ifs at h with h'
    · rcases h' with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'.2
    · exact absurd rfl h

theorem residue_specialization_singleton (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (i : Option Empty) (ω : characteristic_locus) :
    E.matrix_prime_power_coordinates 1 r (fun _ : Option Empty => X) i ω = E.exists_residue_specialization r X ω := by
  cases i with
  | some e => exact e.elim
  | none =>
    have hd : (default : Option Empty) = none := rfl
    simp [matrix_prime_power_coordinates, Fintype.sum_option, hd]

theorem integral_height_comparison (E : BlowupSequenceOpenCover L) {κ k : ℕ} {N : ℝ} (hN : N ≤ E.Z ^ κ) (x y x' y' : E.S.R.F)
    (hx : dist x x' ≤ (E.Z ^ (k + κ + 4))⁻¹) (hy : dist y y' ≤ (E.Z ^ (k + κ + 4))⁻¹)
    (hnx : isi_100 x ≤ N * (2 * E.Z ^ 2)) (hny : isi_100 y' ≤ N * (2 * E.Z ^ 2))
    (h : matrix_family_bilinear_form x' y' ≤ (E.Z ^ (k + κ + 4))⁻¹) : matrix_family_bilinear_form x y ≤ (E.Z ^ k)⁻¹ := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  set ε := (E.Z ^ (k + κ + 4))⁻¹
  set C := N * (2 * E.Z ^ 2)
  have e1 : matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form x y' + C * ε := by
    have := abs_le.1 (pairing_sub_profile_bound x y y')
    nlinarith [matrix_norm_nonneg x, dist_nonneg (x := y) (y := y')]
  have e2 : matrix_family_bilinear_form x y' ≤ matrix_family_bilinear_form x' y' + C * ε := by
    have h' := pairing_sub_profile_bound y' x x'
    rw [matrix_family_pairing_comm y' x, matrix_family_pairing_comm y' x'] at h'
    have := abs_le.1 h'
    nlinarith [matrix_norm_nonneg y', dist_nonneg (x := x) (y := x')]
  have hC : 1 + 2 * C ≤ E.Z ^ κ * E.Z ^ 4 := by
    have h_le_1571 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    have : C ≤ E.Z ^ κ * (2 * E.Z ^ 2) := mul_le_mul_of_nonneg_right hN (by positivity)
    have h4 : 1 + 4 * E.Z ^ 2 ≤ E.Z ^ 4 := by
      have hz2 : 10000 ≤ E.Z ^ 2 := by nlinarith
      rw [show E.Z ^ 4 = E.Z ^ 2 * E.Z ^ 2 by ring]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ E.Z ^ κ)
    nlinarith
  have hε : ε = (E.Z ^ k)⁻¹ / (E.Z ^ κ * E.Z ^ 4) := by
    simp only [ε]
    rw [pow_add, pow_add]
    ring
  calc matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form x' y' + 2 * C * ε := by linarith
    _ ≤ ε + 2 * C * ε := by linarith
    _ = (E.Z ^ k)⁻¹ * (1 + 2 * C) / (E.Z ^ κ          * E.Z ^ 4) := by rw [hε]; ring
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hC (by        positivity)

theorem scale_error_le_inverse_power (E : BlowupSequenceOpenCover L) (k : ℕ) (hcR : k + 8 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have h_le_1699 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) E.log_terms_le_fractional_powers.1.2.2.2.1
  have he0 := E.sc.ramification_index_pos
  have h_le_967 : E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ 1 := by
    have h1 : E.Z ^ (k + 6) ≤ E.sc.T ^ (k + 6) := pow_le_pow_left₀ (by linarith) hZT _
    have h2 : E.sc.T ^ (k + 8) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ (by linarith) hcR
    have h3 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 6) := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 8) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.nat_matrix_to_real := by gcongr
      _ ≤ 1 := h3
  have h_lt_1098 : (E.Z ^ (k + 3))⁻¹ = E.Z ^ 3 / E.Z ^ (k + 6) := by
    rw [show k + 6 = (k + 3) + 3 by omega, pow_add E.Z (k + 3) 3,
      div_mul_cancel_right₀ (by positivity : E.Z ^ 3 ≠ 0)]
  rw [h_lt_1098]
  have hpos : 0 < E.Z ^ (k + 6) := by positivity
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ 1 / E.Z ^ (k + 6) := by
    rw [le_div_iff₀ hpos]; linarith [h_le_967]
  calc E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ 1 / E.Z ^ (k + 6) * (E.g.β * E.Z ^ 3) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (by positivity))
    _ = E.g.β * (E.Z ^ 3 / E.Z ^ (k + 6)) := by ring

theorem card_weighted_error_le (E : BlowupSequenceOpenCover L) (k : ℕ) (hβ : 1 ≤ E.g.β) :
    (E.configuration_weight_sum.card : ℝ) * (2 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hcard := NumberFieldMeasure_10.configuration_card_le_sq E
  have h_lt_1098 : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ k)⁻¹ / E.Z ^ 3 := by rw [pow_add, mul_inv, div_eq_mul_inv]
  rw [h_lt_1098]
  have h1 : (E.configuration_weight_sum.card : ℝ) * 2 ≤ E.Z ^ 3 := by nlinarith
  have matrix_comparison_of_local_data : 0 < (E.Z ^ k)⁻¹ := by positivity
  rw [show (E.configuration_weight_sum.card : ℝ) * (2 * (E.g.β * ((E.Z ^ k)⁻¹ / E.Z ^ 3))) =
    E.g.β * (E.Z ^ k)⁻¹ * ((E.configuration_weight_sum.card : ℝ) * 2 / E.Z ^ 3) by ring]
  have h2 : (E.configuration_weight_sum.card : ℝ) * 2 / E.Z ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  exact le_trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) matrix_comparison_of_local_data.le)) (le_of_eq (mul_one _))

theorem restrict_polynomial_bounds_le (E : BlowupSequenceOpenCover L) (f : PolynomialListBounds L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    NumberFieldMeasure_10.restrict_polynomial_bounds E f A τ j ≤ f τ j := by
  simp only [NumberFieldMeasure_10.restrict_polynomial_bounds]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem restrict_polynomial_bounds_eq_zero (E : BlowupSequenceOpenCover L) (f : PolynomialListBounds L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    (hj : E.preserves_product_and_polynomial ≤ j) : NumberFieldMeasure_10.restrict_polynomial_bounds E f A τ j = 0 := by
  simp only [NumberFieldMeasure_10.restrict_polynomial_bounds]
  rw [if_neg (fun h => absurd h.1 (by omega))]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalFieldMeasure_1

end
