import P.ComplexFamilyCondition_M01950
import P.IsDependentOverSetMono_M79974
import P.ArithmeticValuationConditionHolds_M06449
import P.DefinableFormulaBlockMatrixData_M25579
import P.HomogeneousSumEqModIffAevalEq_M31669

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z.PolynomialAbsoluteValue_3
open finite_scale_index finite_scale_index.Z finite_scale_index.Z.Ari_100 finite_scale_index.H finite_scale_index.L finite_scale_index.fib_100 Matrix AckermannBounds_1
attribute [local irreducible] exists_uniform_valuation_bound_of_is_algebraic
variable {n k l R X a b q d : ℕ} {F : ℕ → ℕ} {D : IsHypersurfacePresentation} {L : IntegralLieBracket n} {M N g g' : transform_compatible n ℝ} {y : complex_coordinate_condition n ℝ}
theorem bound_mono_left (h : k ≤ l) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) h R
theorem graded_generator_bound (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (k : ℕ) (h : k ≤ 99 := by omega) : exists_uniform_valuation_bound_of_is_algebraic^[k] R ≤ F R := (special_linear_small_rank b).trans ((bound_mono_left (by omega)).trans (g.le R))
theorem iterate_le_successor_bound_1 (g : GradedFractionGenerators F) (h : k ≤ 99) : F^[k] R ≤ mem_succ_of_bounded_iteration F R :=
  Function.monotone_iterate_of_id_le (f := F) (fun x => (bound_mono_left (Nat.zero_le 9)).trans (g.le x)) h R
theorem dependent_of_bounded_fraction {K : Type} [CommRing K] {z : K} {u v : ℤ} (p : 0 < u) (h : u ≤ b) (h' : |v| ≤ b) (e : u * z = v) : is_dependent_over_set b z := by
  have c : ∀ i, (Polynomial.C u * .X + .C (-v)).coeff i = (if i = 1 then u else 0) + if i = 0 then -v else 0 :=
    fun i => by rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have d : 1 ≤ b := by omega
  refine ⟨Polynomial.C u * Polynomial.X + Polynomial.C (-v), fun z => ?_, (Polynomial.natDegree_linear_le (a := u) (b := -v)).trans d,
    fun i => ?_, ?_⟩
  · have := c 1
    rw [z, Polynomial.coeff_zero, if_pos rfl, if_neg one_ne_zero] at this
    omega
  · rw [c, abs_le]
    rw [abs_le] at h'
    split_ifs <;> omega
  · rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, eq_intCast, e, Int.cast_neg, add_neg_cancel]
theorem dependent_frame_coordinate {r : ℚ} (h : r.den ≤ b) (h' : |r.num| ≤ b) : is_dependent_over_set b r :=
  dependent_of_bounded_fraction (Nat.cast_pos.2 r.den_pos) (Nat.cast_le.2 h) h' ((congrArg (· * r) (Int.cast_natCast _)).trans r.den_mul_eq_num)
def has_normalized_inverse_data (X k : ℕ) (M : transform_compatible n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
theorem cont_diff_at_smul_fderiv_apply (c : n ≤ X) {f : Fin n → ℝ} (h : ∀ i, |f i| ≤ (X : ℝ) ^ k) : |∑ i, f i| ≤ (X : ℝ) ^ (k + 1) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by
    rw [Finset.card_fin, nsmul_eq_mul, pow_succ']; gcongr))
theorem scaled_det_eq_of_mem_span {u v : ℝ} (h : |u| ≤ (X : ℝ) ^ k) (h' : |v| ≤ (X : ℝ) ^ l) : |u * v| ≤ (X : ℝ) ^ (k + l) := by rw [abs_mul, pow_add]; gcongr
theorem has_normalized_inverse_data.mul (h : has_normalized_inverse_data X k M) (c : n ≤ X) (h' : has_normalized_inverse_data X l N) : has_normalized_inverse_data X (k + l + 1) (M * N) := fun _ _ => cont_diff_at_smul_fderiv_apply c fun _ => scaled_det_eq_of_mem_span (h _ _) (h' _ _)
theorem exists_common_pullback_ring {B : transform_compatible n ℤ} (h : ∀ i j, |B i j| ≤ X) : has_normalized_inverse_data X 1 (B.map Int.cast) := fun i j => by
  rw [pow_one, map_apply]; exact_mod_cast h i j
theorem bilinear_operation_bound (s : projective_point_field_condition L X) : has_normalized_inverse_data X 4 (scaled_mul_mem_filtration L ℝ) := fun i j => by
  have := cont_diff_at_smul_fderiv_apply s.1 fun a => (exists_common_pullback_ring (s.2 i)).mul s.1 (exists_common_pullback_ring (s.2 j)) a a
  simpa [scaled_mul_mem_filtration, trace, mul_apply] using this
theorem normalized_inverse_data_of_eval (s : projective_point_field_condition L X) (c : 3 ≤ X) (h : ∀ i, |y i| ≤ X) : has_normalized_inverse_data X 13 (finite_type_of_open_fiber_point L y) := fun i j => by
  have a : has_normalized_inverse_data X 3 (ad L ℝ y) := fun i j => by
    rw [ad, Matrix.sum_apply]; exact cont_diff_at_smul_fderiv_apply s.1 fun a => scaled_det_eq_of_mem_span ((h a).trans_eq (pow_one _).symm) (exists_common_pullback_ring (s.2 a) i j)
  refine (abs_neg _).trans_le ((bilinear_operation_bound s).mul (l := 8) s.1 (fun i j => ?_) i j)
  have t : |(ad L ℝ y * ad L ℝ y) i j| ≤ (X : ℝ) ^ 7 := a.mul s.1 a i j
  have x : (3 : ℝ) ≤ X := by exact_mod_cast c
  have o : |(1 : transform_compatible n ℝ) i j| ≤ (X : ℝ) ^ 7 := le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (by linarith))
  change |(1 : transform_compatible n ℝ) i j + 2 * (ad L ℝ y ^ 2) i j| ≤ _
  rw [pow_two, pow_succ _ 7]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith [mul_le_mul_of_nonneg_left x ((abs_nonneg _).trans o)]
theorem quadratic_form_invariant_1 (h : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) (y v) : g *ᵥ v ⬝ᵥ finite_type_of_open_fiber_point L (g *ᵥ y) *ᵥ g *ᵥ v = v ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ v := by
  have t : affine_map_intertwines L (g *ᵥ y) * g = g * affine_map_intertwines L y := by
    rw [affine_map_intertwines, affine_map_intertwines, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_two, pow_two, mul_assoc, ← h y, ← mul_assoc, ← h y,
      mul_assoc]
  change _ ⬝ᵥ (-(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L _)) *ᵥ _ = _ ⬝ᵥ (-(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L _)) *ᵥ _
  rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, h.scaled_mul_mem_filtration e]
theorem quadratic_form_cauchy_schwarz_1 (h : y ∈ homogeneous_system_of_integral_extension L) (u w) : (u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ w) ^ 2 ≤ (u ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ u) * (w ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ w) := by
  have auxiliary_polynomial_substitution_1 : ∀ M : transform_compatible n ℝ, Mᵀ = M → ∀ u w, u ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ u := fun M e u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, e, dotProduct_comm]
  have e : ∀ w, finite_type_of_open_fiber_point L y *ᵥ w = -(scaled_mul_mem_filtration L ℝ *ᵥ affine_map_intertwines L y *ᵥ w) := fun w => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  have := discrim_le_zero (a := u ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ u) (b := -2 * (u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ w)) (c := w ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ w) fun t => by
    have := (fiber_matrix_pos_def h).posSemidef.dotProduct_mulVec_nonneg (t • u + affine_map_intertwines L y *ᵥ w)
    rw [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, auxiliary_polynomial_substitution_1 (finite_type_of_open_fiber_point L y) (fiber_matrix_pos_def h).1 (affine_map_intertwines L y *ᵥ w) (t • u), e (affine_map_intertwines L y *ᵥ w), hom_200 h,
      dotProduct_neg (affine_map_intertwines L y *ᵥ w), auxiliary_polynomial_substitution_1 (scaled_mul_mem_filtration L ℝ) (Matrix.ext fun _ _ => congrArg Int.cast (trace_mul_comm _ _)) (affine_map_intertwines L y *ᵥ w), ← dotProduct_neg,
      ← e] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_neg] at this
    linarith
  rw [discrim] at this
  linarith
theorem bounded_polynomial_data_of_mul {α γ} (q0 : 0 < q) (h : BoundedPolynomialData D q α) (m : γ ∈ D.norm_kronecker_eq_mul 3) : BoundedPolynomialData D q (inv_height_bound_iff_mul_mem γ * α) :=
  ⟨ordered_family_iso_mul_1 (congruence_subgroup_decomposition m) h.1, denominator_dvd_of_integral_smul q0 (by rw [← mul_smul_comm]; exact mul_mem ⟨γ.1, rfl⟩ (smul_mem_of_den_dvd h.2))⟩

theorem number_field_matrix_property_2 : prime_matrix_condition_22 := fun F transfer_invariant_valuation_predicate pow_100 _ D R b s l q rational_matrix_to_real_1 q0 α h => by
  obtain ⟨γ, m, P, lower_block_projection_1, distinguished_field_element_1, χ, -, tez_100, twm_100, analytic_tensor_entry⟩ := (pow_100 D R s).1 _ (mul_vec_apply_mem_subring h.1 (mem_connectedComponentIn D.mem))
  have h' := bounded_polynomial_data_of_mul q0 h m
  rw [← eval_mul_arithmetic_action, ← paired_matrix_action_mul] at distinguished_field_element_1 twm_100 analytic_tensor_entry
  refine ⟨γ, m, ?_⟩
  generalize inv_height_bound_iff_mul_mem γ * α = β at *
  have x1 : R + 1 ≤ F R := le_trans (by nlinarith) ((reduced_gram_coordinate_bound R).trans (graded_generator_bound transfer_invariant_valuation_predicate s.1 1))
  have variable_degree_and_coeff_sum_le : 65536 ≤ F R := le_trans s.1 (by omega)
  replace l : F R ^ 18 ≤ b := (pow_le_span_bounded_monomials (by omega) (by omega)).trans ((graded_generator_bound transfer_invariant_valuation_predicate variable_degree_and_coeff_sum_le 1).trans ((iterate_le_successor_bound_1 (k := 2) transfer_invariant_valuation_predicate (by omega)).trans l))
  generalize F R = X at *
  have c : D.n ≤ X := s.2.1.1.trans (by omega)
  have x0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have B := normalized_inverse_data_of_eval (L := D.L) (y := D.y₀) ⟨c, fun i j k => (s.2.1.2 i j k).trans (by omega)⟩ (by omega) fun i => by
    obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := s.2.2 (i, ())
    have := (K.ValuedSubfields_1.arithmetic_valuation_condition_holds R (D.y₀ i) ⟨p, p1, p2, projection_eq_of_bracket_eq_zero, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ p).trans
      ((congrArg _ transpose_mul_form_eq_form_mul).trans (map_zero _))⟩).1
    rw [Complex.norm_real] at this
    exact this.trans (by exact_mod_cast x1)
  have e : exists_positive_trace_ratio β * exists_positive_trace_ratio β⁻¹ = 1 := by rw [← matrix_transform_mul_1, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso h'.1), trace_ratio_one]
  have hm : SurjectiveParabolicLieEndomorphism D.L (exists_positive_trace_ratio β) := hom_intertwines_ad h'.1.2.2
  have component_mul_projection_apply : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map Int.cast = 1 := (map_mul (Int.castRingHom ℝ).mapMatrix _ _).symm.trans (by simp)
  have v : ∀ j, exists_positive_trace_ratio β *ᵥ Pi.single j 1 ⬝ᵥ finite_type_of_open_fiber_point D.L (exists_positive_trace_ratio β *ᵥ D.y₀) *ᵥ exists_positive_trace_ratio β *ᵥ Pi.single j 1 ≤ (X : ℝ) ^ 13 := fun j => by
    rw [quadratic_form_invariant_1 hm e]; simpa using (le_abs_self _).trans (B j j)
  have commuting_span_involution_bound : ∀ (T : transform_compatible D.n ℝ) u, u ⬝ᵥ (Tᵀ * D.exists_exponential_summability (aeval_preserves_congruence D β D.y₀) * T) *ᵥ u = T *ᵥ u ⬝ᵥ finite_type_of_open_fiber_point D.L (exists_positive_trace_ratio β *ᵥ D.y₀) *ᵥ T *ᵥ u := fun T u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  obtain ⟨Z, int_109⟩ := smul_mem_of_den_dvd h'.2
  have lo : ∀ i, 1 ≤ (X : ℝ) ^ 16 * χ i := fun i => by
    have t : ∀ j, ((P.1ᵀ * scaled_mul_mem_filtration D.L ℤ * Z) i j : ℝ) = q * (P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ exists_positive_trace_ratio β *ᵥ Pi.single j 1) := fun j => by
      have : (Int.castRingHom ℝ).mapMatrix (P.1ᵀ * scaled_mul_mem_filtration D.L ℤ * Z) = (q : ℝ) • ((P.1.map Int.cast)ᵀ * scaled_mul_mem_filtration D.L ℝ * exists_positive_trace_ratio β) := by
        rw [map_mul, map_mul, ← mul_smul_comm]
        exact congrArg _ (Matrix.ext fun a j => by simpa [exists_positive_trace_ratio] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ int_109 a j))
      rw [← vecMul_transpose (P.1.map _), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, single_one_dotProduct]
      exact congrFun₂ this i j
    obtain ⟨j, n⟩ : ∃ j, (P.1ᵀ * scaled_mul_mem_filtration D.L ℤ * Z) i j ≠ 0 := by_contra fun z => by
      have : finite_type_countable_fibre_relations _ (P.1ᵀ * scaled_mul_mem_filtration D.L ℤ * Z) = (inv_height_bound_iff_mul_mem P)ᵀ * scaled_mul_mem_filtration D.L ℚ * q • β := by rw [map_mul, map_mul, int_109]; rfl
      replace := congrArg det this
      rw [← RingHom.map_det, det_eq_zero_of_row_eq_zero i (not_exists_not.1 z), map_zero, det_mul, det_mul, det_transpose,
        ← Nat.cast_smul_eq_nsmul ℚ, det_smul] at this
      exact mul_ne_zero (mul_ne_zero ((isUnit_iff_isUnit_det _).1 (P.isUnit.map (finite_type_countable_fibre_relations _))).ne_zero (killing_det_ne_zero D.mem))
        (mul_ne_zero (by positivity) (is_unit_det_of_ordered_family_iso h'.1).ne_zero) this.symm
    have a := quadratic_form_cauchy_schwarz_1 (connectedComponentIn_subset _ _ distinguished_field_element_1) (P.1.map Int.cast *ᵥ Pi.single i 1) (exists_positive_trace_ratio β *ᵥ Pi.single j 1)
    have u : P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ finite_type_of_open_fiber_point D.L (exists_positive_trace_ratio β *ᵥ D.y₀) *ᵥ P.1.map Int.cast *ᵥ Pi.single i 1 ≤ X * χ i := by
      rw [← commuting_span_involution_bound, mulVec_single_one, single_one_dotProduct]
      exact (le_abs_self _).trans ((inv_mul_le_iff₀ x0).1 (one_div (X : ℝ) ▸ twm_100 i i))
    have o : (1 : ℝ) ≤ ((P.1ᵀ * scaled_mul_mem_filtration D.L ℤ * Z) i j : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs n)
    have := tez_100 i
    rw [t, mul_pow] at o
    exact o.trans ((mul_le_mul (pow_le_pow_left₀ q.cast_nonneg (Nat.cast_le.2 (by omega : q ≤ X)) 2) (a.trans (mul_le_mul u (v j)
      ((fiber_matrix_pos_def (connectedComponentIn_subset _ _ distinguished_field_element_1)).posSemidef.dotProduct_mulVec_nonneg _) (by positivity))) (sq_nonneg _)
        (sq_nonneg _)).trans_eq (by ring))
  have bounded_rename_monomial_mul_var : has_normalized_inverse_data X 15 (P⁻¹.1.map Int.cast * exists_positive_trace_ratio β) := fun i j => abs_le_of_sq_le_sq (by
    have := analytic_tensor_entry ((P⁻¹.1.map Int.cast * exists_positive_trace_ratio β) *ᵥ Pi.single j 1)
    rw [commuting_span_involution_bound, mulVec_mulVec _ (P.1.map _), ← mul_assoc, component_mul_projection_apply, one_mul, one_div, inv_mul_le_iff₀ x0, mulVec_single_one (_ * _)] at this
    have := ((Finset.single_le_sum (fun a _ => mul_nonneg (tez_100 a).le (sq_nonneg _)) (Finset.mem_univ i)).trans this).trans
      (mul_le_mul_of_nonneg_left (v j) x0.le)
    exact (le_mul_of_one_le_left (sq_nonneg _) (lo i)).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left this
      (by positivity)).trans_eq (by ring)))) (by positivity)
  intro i j
  have := (exists_common_pullback_ring fun i j => (lower_block_projection_1 i j).1).mul c bounded_rename_monomial_mul_var i j
  rw [← mul_assoc, component_mul_projection_apply, one_mul] at this
  have d : (β i j).den ≤ X := (Nat.le_of_dvd q0 (h'.2 i j)).trans (by omega)
  refine is_dependent_over_set_mono_1 (dependent_frame_coordinate (d.trans (Nat.le_self_pow (by omega) X)) ?_) l
  have := scaled_det_eq_of_mem_span (k := 1) (u := (β i j).den) (by rw [Nat.abs_cast, pow_one]; exact_mod_cast d) this
  rw [show ((β i j).den : ℝ) * exists_positive_trace_ratio β i j = (β i j).num by rw [exists_positive_trace_ratio, map_apply]; exact_mod_cast Rat.den_mul_eq_num _] at this
  exact_mod_cast this

theorem exists_uniform_representation_parameters (q0 : 0 < q) (d0 : 0 < d) {B₀} (hA : finite_type_countable_fibre_relations _ B₀ = d • (scaled_mul_mem_filtration D.L ℚ)⁻¹) (S : transform_compatible D.n ℚ → Prop) (s1 : S 1)
    (s2 : ∀ α, BoundedPolynomialData D q α → ∃ γ ∈ D.norm_kronecker_eq_mul 3, S (inv_height_bound_iff_mul_mem γ * α)) : ∃ 𝒜 : Fin (((3 * (d * q) ^ 2) ^ D.n) ^ D.n + 1) → transform_compatible D.n ℚ, 𝒜 0 = 1 ∧
      Sig_100 (3 * (d * q) ^ 2) 𝒜 ∧ (∀ i, S (𝒜 i)) ∧ ∀ α, BoundedPolynomialData D q α → ∃ i, ∃ δ ∈ D.norm_kronecker_eq_mul 3, α = inv_height_bound_iff_mul_mem δ * 𝒜 i := by
  have entry_condition := Nat.mul_pos d0 q0
  have shifted_commutator_sandwich_eq_zero : ∀ α, BoundedPolynomialData D q α → (d * q) • α ∈ matrix_degree_condition_1 D.n ∧ (d * q) • α⁻¹ ∈ matrix_degree_condition_1 D.n := fun α h => by
    obtain ⟨B, e⟩ := smul_mem_of_den_dvd h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (smul_mem_of_den_dvd h.2) d, B₀ * Bᵀ * scaled_mul_mem_filtration D.L ℤ, ?_⟩
    rw [map_mul, map_mul, hA, show finite_type_countable_fibre_relations _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show finite_type_countable_fibre_relations _ (scaled_mul_mem_filtration D.L ℤ) = scaled_mul_mem_filtration D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (scaled_mul_mem_filtration D.L ℚ)⁻¹ * αᵀ * scaled_mul_mem_filtration D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, preserves_bilinear_form h.1, nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : BoundedPolynomialData D q 1 := ⟨ordered_family_iso_one, denominator_dvd_of_integral_smul q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at entry_condition shifted_commutator_sandwich_eq_zero
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (shifted_commutator_sandwich_eq_zero α h).1
  choose r r1 r2 using fun t : transform_compatible D.n (ZMod (3 * Q ^ 2)) => show ∃ β, BoundedPolynomialData D q β ∧ ∀ α, BoundedPolynomialData D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, BoundedPolynomialData D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  choose! γ g1 g2 using s2
  have e : transform_compatible D.n (ZMod (3 * Q ^ 2)) ≃ Fin (((3 * Q ^ 2) ^ D.n) ^ D.n) :=
    Fintype.equivFinOfCardEq (α := Fin D.n → Fin D.n → ZMod (3 * Q ^ 2)) (by simp)
  have mul_106 : ∀ i, BoundedPolynomialData D q ((Fin.cons 1 fun i => inv_height_bound_iff_mul_mem (γ (r (e.symm i))) * r (e.symm i) : Fin (_ + 1) → transform_compatible D.n ℚ) i) :=
    Fin.cases o fun i => bounded_polynomial_data_of_mul q0 (r1 _) (g1 _ (r1 _))
  refine ⟨_, rfl, ⟨by positivity, ⟨Q, dvd_rfl, fun i => ⟨⟨(mul_106 i).1, denominator_dvd_of_integral_smul entry_condition (shifted_commutator_sandwich_eq_zero _ (mul_106 i)).1⟩, ordered_family_iso_inv (mul_106 i).1, denominator_dvd_of_integral_smul entry_condition (shifted_commutator_sandwich_eq_zero _ (mul_106 i)).2⟩⟩,
    fun i γ g => ?_⟩, Fin.cases s1 fun i => g2 _ (r1 _), fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := affine_relation_arithmetic_action (mul_106 i).1 (shifted_commutator_sandwich_eq_zero _ (mul_106 i)).1 (shifted_commutator_sandwich_eq_zero _ (mul_106 i)).2 dvd_rfl (exists_entry_sub_one_eq_mul g)
    obtain ⟨δ, evr_100, blm_100⟩ := exists_witness_of_equiv_pullbacks (ordered_family_iso_mul_1 (ordered_family_iso_mul_1 (mul_106 i).1 (congruence_subgroup_decomposition g)) (ordered_family_iso_inv (mul_106 i).1)) s c
    exact ⟨δ, evr_100, by rw [blm_100, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_ordered_family_iso (mul_106 i).1)]⟩
  · obtain ⟨S, s, c⟩ := substitution_sub_one_radius.1 (local_conjugacy_of_period_lattice.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := eq_of_nsmul_eq_of_pos entry_condition (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, evr_100, blm_100⟩ := exists_witness_of_equiv_pullbacks (M := 3) (ordered_family_iso_mul_1 h.1 (ordered_family_iso_inv b.1)) (mul_mem s (shifted_commutator_sandwich_eq_zero β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    refine ⟨δ * (γ β)⁻¹, mul_mem evr_100 (inv_mem (g1 β b)), ?_⟩
    rw [← mul_assoc, show inv_height_bound_iff_mul_mem _ * inv_height_bound_iff_mul_mem _ = inv_height_bound_iff_mul_mem δ from (lift_mul_eq_lift_add _ _).symm.trans (by rw [inv_mul_cancel_right]; rfl), blm_100,
      nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_ordered_family_iso b.1)]
theorem projective_specialization_bound : number_field_polynomial_estimate_34 := fun F transfer_invariant_valuation_predicate cont_diff_at_smul_fderiv_apply D R b s l q rational_matrix_to_real_1 q0 => by
  replace l : F R ≤ b := (iterate_le_successor_bound_1 (k := 1) transfer_invariant_valuation_predicate (by omega)).trans l
  have r : 65536 ≤ R := s.1
  have c : ((scaled_mul_mem_filtration D.L ℤ).det : ℚ) = (scaled_mul_mem_filtration D.L ℚ).det := Int.cast_det _
  have n : (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := fun z => killing_det_ne_zero D.mem (by rw [← c, z, Int.cast_zero])
  have u : R ≤ F R := graded_generator_bound transfer_invariant_valuation_predicate s.1 0
  obtain ⟨𝒜, h⟩ := exists_uniform_representation_parameters (B₀ := (scaled_mul_mem_filtration D.L ℤ).det.sign • (scaled_mul_mem_filtration D.L ℤ).adjugate) q0 (Int.natAbs_pos.2 n) (by
    rw [map_zsmul, RingHom.map_adjugate, inv_def, Ring.inverse_eq_inv', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_natCast,
      ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, c, mul_inv_cancel_right₀ (killing_det_ne_zero D.mem), Int.cast_smul_eq_zsmul]; rfl) (IteratedIdealBounds b)
    (fun i j => is_dependent_over_set_mono_1 (dependent_frame_coordinate (b := 1) (by rw [one_apply]; split_ifs <;> simp) (by rw [one_apply]; split_ifs <;> simp))
      (by omega)) (cont_diff_at_smul_fderiv_apply D R b s l q rational_matrix_to_real_1 q0)
  refine ⟨_, _, 𝒜, le_trans ?_ ((graded_generator_bound transfer_invariant_valuation_predicate s.1 9).trans l), h⟩
  have d : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ D.n.factorial * (R ^ 4) ^ D.n := by
    have := det_le (A := scaled_mul_mem_filtration D.L ℤ) (abv := .abs) (x := R ^ 4) fun i j => by
      have := bilinear_operation_bound s.2.1 i j
      simp only [scaled_mul_mem_filtration, of_apply, AbsoluteValue.abs_apply, Int.cast_id] at this ⊢
      exact_mod_cast this
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have t : ∀ k, exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic^[k] R) = exists_uniform_valuation_bound_of_is_algebraic^[k + 1] R := fun k => (Function.iterate_succ_apply' _ _ _).symm
  have m : ∀ k {a b}, a ≤ exists_uniform_valuation_bound_of_is_algebraic^[k] R → b ≤ exists_uniform_valuation_bound_of_is_algebraic^[k] R → a * b ≤ exists_uniform_valuation_bound_of_is_algebraic^[k + 1] R := fun k _ _ a b => (mat_101 a b).trans_eq (t k)
  have p : ∀ k {a b}, a ≤ exists_uniform_valuation_bound_of_is_algebraic^[k] R → b ≤ R → a ^ b ≤ exists_uniform_valuation_bound_of_is_algebraic^[k + 1] R := fun k _ _ a b =>
    (pow_le_span_bounded_monomials (a.trans (Nat.le_add_right _ _)) ((b.trans (le_iterate_bounded_step k R)).trans (Nat.le_add_right _ _))).trans_eq (t k)
  have a := m 5 (a := 3) (le_trans (by omega) (le_iterate_bounded_step _ R)) (p 4 (b := 2) (m 3 (d.trans (m 2 ((Nat.factorial_le (s.2.1.1.trans (le_iterate_bounded_step 1 R))).trans
    ((is_unit_factorial_of_le_1 _).trans_eq (t 1))) (p 1 (p 0 le_rfl (by omega)) s.2.1.1))) (rational_matrix_to_real_1.trans (le_iterate_bounded_step _ R))) (by omega))
  have a' := p 7 (p 6 a s.2.1.1) s.2.1.1
  replace a := a.trans (iterate_le_iterate_of_le (l := 8) (by omega) R)
  exact (add_le_add a a').trans (le_trans (by nlinarith) ((reduced_gram_coordinate_bound (exists_uniform_valuation_bound_of_is_algebraic^[8] R)).trans_eq (t 8)))

end PolynomialMethods.Z.PolynomialAbsoluteValue_3
