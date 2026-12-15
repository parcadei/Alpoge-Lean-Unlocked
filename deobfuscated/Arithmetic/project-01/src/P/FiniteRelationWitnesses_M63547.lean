import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.ModularInvariantIdentity_M17997

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.B

open Filter Topology MvPolynomial
open AnalyticFieldExtensions_1.Z (analytic_on_complex_ball analytic_parameter_space)

noncomputable section

abbrev FiniteRelationWitnesses (n : ℕ) : Type := (Fin n × Fin 4) ⊕ ((Fin n × Fin 4) ⊕ Unit)

def upper_half_plane_quadruple {n : ℕ} (z : Fin n → analytic_on_complex_ball) (has_fderiv_at_im_of_has_deriv_at : ∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im) (i : Fin n) : Fin 4 → analytic_on_complex_ball :=
  ![transform_of_pointwise_pos_im_1 (z i) (has_fderiv_at_im_of_has_deriv_at i), positive_imaginary_lift (z i) (has_fderiv_at_im_of_has_deriv_at i), transform_of_pointwise_pos_im (z i) (has_fderiv_at_im_of_has_deriv_at i), positive_imaginary_transform (z i) (has_fderiv_at_im_of_has_deriv_at i)]

def analytic_relation_fraction [IsDomain analytic_on_complex_ball] {n : ℕ} (z : Fin n → analytic_on_complex_ball) (has_fderiv_at_im_of_has_deriv_at : ∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im)
    (exists_uniform_exponent_for_matrix_coefficients : Fin n → Fin 4 → ℂ) : FiniteRelationWitnesses n → FractionRing analytic_on_complex_ball :=
  Sum.elim (fun p => algebraMap analytic_on_complex_ball _ (upper_half_plane_quadruple z has_fderiv_at_im_of_has_deriv_at p.1 p.2))
    (Sum.elim (fun p => algebraMap ℂ _ (exists_uniform_exponent_for_matrix_coefficients p.1 p.2)) fun _ => algebraMap analytic_on_complex_ball _ analytic_ball_element)

def optional_relation_witness {n : ℕ} (q : Option (Fin n)) : FiniteRelationWitnesses n := q.elim (.inr (.inr ())) fun b => .inl (b, 0)

def analytic_ball_coordinate {n : ℕ} (z : Fin n → analytic_on_complex_ball) (has_fderiv_at_im_of_has_deriv_at : ∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im) (q : Option (Fin n)) : analytic_on_complex_ball :=
  q.elim analytic_ball_element fun b => transform_of_pointwise_pos_im_1 (z b) (has_fderiv_at_im_of_has_deriv_at b)

theorem valuation_exponent_eq_algebra_map [IsDomain analytic_on_complex_ball] {n : ℕ} (z : Fin n → analytic_on_complex_ball) (has_fderiv_at_im_of_has_deriv_at : ∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im)
    (exists_uniform_exponent_for_matrix_coefficients : Fin n → Fin 4 → ℂ) (q : Option (Fin n)) :
    analytic_relation_fraction z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients (optional_relation_witness q) = algebraMap analytic_on_complex_ball _ (analytic_ball_coordinate z has_fderiv_at_im_of_has_deriv_at q) := by cases q <;> rfl

theorem eval_optional_coordinate_eq {n : ℕ} (z : Fin n → analytic_on_complex_ball) (has_fderiv_at_im_of_has_deriv_at : ∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im) (s : analytic_parameter_space)
    (q : Option (Fin n)) : bind_constants_eq_eval s (analytic_ball_coordinate z has_fderiv_at_im_of_has_deriv_at q) = eval_optional_coordinate z q s := by cases q <;> rfl

theorem bind_constants_algebra_map (s : analytic_parameter_space) (c : ℂ) : bind_constants_eq_eval s (algebraMap ℂ analytic_on_complex_ball c) = c := rfl

theorem map_ne_zero_of_fraction_ne_zero [IsDomain analytic_on_complex_ball] {k : IntermediateField ℚ ℂ} {E : IntermediateField k (FractionRing analytic_on_complex_ball)}
    (φ : E →ₐ[k] ℂ) {u : E} (h : (u : FractionRing analytic_on_complex_ball) ≠ 0) : φ u ≠ 0 := fun h' =>
  h (by simp [(map_eq_zero φ).1 h'])

variable [IsDomain analytic_on_complex_ball] {n : ℕ} {k : IntermediateField ℚ ℂ}

set_option maxHeartbeats 800000 in
theorem analytic_ball_derivation_lift (z : Fin n → analytic_on_complex_ball) (has_fderiv_at_im_of_has_deriv_at : ∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im) (exists_uniform_exponent_for_matrix_coefficients : Fin n → Fin 4 → ℂ)
    (padic_field_derivation : Derivation ℂ (FractionRing analytic_on_complex_ball) (FractionRing analytic_on_complex_ball))
    (hD0 : ∀ f : analytic_on_complex_ball, ∃ g : analytic_on_complex_ball, (g : analytic_parameter_space → ℂ) = AnalyticFieldExtensions_1.Z.det_eq_vandermonde_sum f ∧
      padic_field_derivation (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) f) = algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) g)
    {E : IntermediateField k (FractionRing analytic_on_complex_ball)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : FiniteRelationWitnesses n → E)
    (hy1 : ∀ j, (y' j : FractionRing analytic_on_complex_ball) = analytic_relation_fraction z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients j)
    (level_ne_one : ∀ j, (l' j : FractionRing analytic_on_complex_ball) = padic_field_derivation (analytic_relation_fraction z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (s0 : analytic_parameter_space) (i : Fin n) :
    valuation_subring_index_condition D (φ (y' (.inl (i, 0)))) (φ (y' (.inl (i, 1)))) (φ (y' (.inl (i, 2)))) (φ (y' (.inl (i, 3)))) := by
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    refine map_ne_zero_of_fraction_ne_zero φ ?_
    push_cast [hy1]
    exact cube_sub_square_ne_zero (z i) (has_fderiv_at_im_of_has_deriv_at i) s0
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 1)) : FractionRing analytic_on_complex_ball) =
      ((l' (.inl (i, 0)) * (y' (.inl (i, 1)) ^ 2 - y' (.inl (i, 2))) : E) : FractionRing analytic_on_complex_ball) by
        push_cast [level_ne_one, hy1]; exact (fraction_field_derivation_formula padic_field_derivation hD0 (z i) (has_fderiv_at_im_of_has_deriv_at i)).1))
    simpa only [map_mul, map_sub, map_pow] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 2)) : FractionRing analytic_on_complex_ball) =
      ((l' (.inl (i, 0)) * (4 * (y' (.inl (i, 1)) * y' (.inl (i, 2)) - y' (.inl (i, 3)))) : E) :
        FractionRing analytic_on_complex_ball) by
        push_cast [level_ne_one, hy1]; exact (fraction_field_derivation_formula padic_field_derivation hD0 (z i) (has_fderiv_at_im_of_has_deriv_at i)).2.1))
    simpa only [map_mul, map_sub, map_ofNat] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 3)) : FractionRing analytic_on_complex_ball) =
      ((l' (.inl (i, 0)) * (6 * (y' (.inl (i, 1)) * y' (.inl (i, 3)) - y' (.inl (i, 2)) ^ 2)) : E) :
        FractionRing analytic_on_complex_ball) by
        push_cast [level_ne_one, hy1]; exact (fraction_field_derivation_formula padic_field_derivation hD0 (z i) (has_fderiv_at_im_of_has_deriv_at i)).2.2))
    simpa only [map_mul, map_sub, map_ofNat, map_pow] using this

set_option synthInstance.maxHeartbeats 200000 in
theorem fraction_field_derivation_representation (z : Fin n → analytic_on_complex_ball) (has_fderiv_at_im_of_has_deriv_at : ∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im) (exists_uniform_exponent_for_matrix_coefficients : Fin n → Fin 4 → ℂ)
    (padic_field_derivation : Derivation ℂ (FractionRing analytic_on_complex_ball) (FractionRing analytic_on_complex_ball))
    (exists_det_difference_representation : ∀ u : FractionRing analytic_on_complex_ball, padic_field_derivation u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing analytic_on_complex_ball) c = u)
    {E : IntermediateField k (FractionRing analytic_on_complex_ball)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : FiniteRelationWitnesses n → E)
    (level_ne_one : ∀ j, (l' j : FractionRing analytic_on_complex_ball) = padic_field_derivation (analytic_relation_fraction z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) : D (φ (y' (.inl (i, 0)))) = 0 ↔ ∃ c, ∀ s, (z i : analytic_parameter_space → ℂ) s = c := by
  rw [hD, map_eq_zero, ← ZeroMemClass.coe_eq_zero, level_ne_one]
  show padic_field_derivation (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (transform_of_pointwise_pos_im_1 (z i) (has_fderiv_at_im_of_has_deriv_at i))) = 0 ↔ _
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := exists_det_difference_representation _ h
    rw [IsScalarTower.algebraMap_apply ℂ analytic_on_complex_ball (FractionRing analytic_on_complex_ball)] at hd
    have h2 := IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball) hd
    refine ⟨12 * d / (2 * Real.pi * Complex.I), fun s => ?_⟩
    have h3 := congrArg (bind_constants_eq_eval s) h2
    rw [bind_constants_algebra_map, polynomial_evaluation_eq_binary_application] at h3
    rw [eq_div_iff hκ, h3]
    simp only [is_term_binary_apply]
    ring
  · rintro ⟨c, hc⟩
    have e : transform_of_pointwise_pos_im_1 (z i) (has_fderiv_at_im_of_has_deriv_at i) = algebraMap ℂ analytic_on_complex_ball (2 * Real.pi * Complex.I * c / 12) := eq_of_common_integral_witnesses fun s => by
      rw [bind_constants_algebra_map, polynomial_evaluation_eq_binary_application]
      simp only [is_term_binary_apply, hc s]
    rw [e, ← IsScalarTower.algebraMap_apply, padic_field_derivation.map_algebraMap]

theorem analytic_coordinate_field_relation_1 (z : Fin n → analytic_on_complex_ball) (has_fderiv_at_im_of_has_deriv_at : ∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im) (exists_uniform_exponent_for_matrix_coefficients : Fin n → Fin 4 → ℂ)
    (padic_field_derivation : Derivation ℂ (FractionRing analytic_on_complex_ball) (FractionRing analytic_on_complex_ball))
    {E : IntermediateField k (FractionRing analytic_on_complex_ball)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : FiniteRelationWitnesses n → E)
    (level_ne_one : ∀ j, (l' j : FractionRing analytic_on_complex_ball) = padic_field_derivation (analytic_relation_fraction z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) (e : Fin 4) : D (φ (y' (.inr (.inl (i, e))))) = 0 := by
  rw [hD]
  have : l' (.inr (.inl (i, e))) = 0 := Subtype.ext (by
    rw [level_ne_one, ZeroMemClass.coe_zero]
    exact padic_field_derivation.map_algebraMap _)
  rw [this, map_zero]

theorem analytic_coordinate_field_relation (z : Fin n → analytic_on_complex_ball) (has_fderiv_at_im_of_has_deriv_at : ∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im) (exists_uniform_exponent_for_matrix_coefficients : Fin n → Fin 4 → ℂ)
    {E : IntermediateField k (FractionRing analytic_on_complex_ball)} (φ : E →ₐ[k] ℂ) (y' : FiniteRelationWitnesses n → E)
    (hy1 : ∀ j, (y' j : FractionRing analytic_on_complex_ball) = analytic_relation_fraction z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients j) (s0 : analytic_parameter_space) (i : Fin n) (o : Option (Fin n))
    (hmo : ∀ s, exists_uniform_exponent_for_matrix_coefficients i 2 * eval_optional_coordinate z o s + exists_uniform_exponent_for_matrix_coefficients i 3 ≠ 0 ∧
      is_term_binary_apply (z i) s * (exists_uniform_exponent_for_matrix_coefficients i 2 * eval_optional_coordinate z o s + exists_uniform_exponent_for_matrix_coefficients i 3) = exists_uniform_exponent_for_matrix_coefficients i 0 * eval_optional_coordinate z o s + exists_uniform_exponent_for_matrix_coefficients i 1) :
    φ (y' (.inr (.inl (i, 2)))) * φ (y' (optional_relation_witness o)) + φ (y' (.inr (.inl (i, 3)))) ≠ 0 ∧
      φ (y' (.inl (i, 0))) * (φ (y' (.inr (.inl (i, 2)))) * φ (y' (optional_relation_witness o)) + φ (y' (.inr (.inl (i, 3))))) =
        φ (y' (.inr (.inl (i, 0)))) * φ (y' (optional_relation_witness o)) + φ (y' (.inr (.inl (i, 1)))) := by
  have hAn : transform_of_pointwise_pos_im_1 (z i) (has_fderiv_at_im_of_has_deriv_at i) * (algebraMap ℂ analytic_on_complex_ball (exists_uniform_exponent_for_matrix_coefficients i 2) * analytic_ball_coordinate z has_fderiv_at_im_of_has_deriv_at o + algebraMap ℂ analytic_on_complex_ball (exists_uniform_exponent_for_matrix_coefficients i 3)) =
      algebraMap ℂ analytic_on_complex_ball (exists_uniform_exponent_for_matrix_coefficients i 0) * analytic_ball_coordinate z has_fderiv_at_im_of_has_deriv_at o + algebraMap ℂ analytic_on_complex_ball (exists_uniform_exponent_for_matrix_coefficients i 1) := eq_of_common_integral_witnesses fun s => by
    simp only [map_mul, map_add, bind_constants_algebra_map, eval_optional_coordinate_eq, polynomial_evaluation_eq_binary_application]
    exact (hmo s).2
  refine ⟨?_, ?_⟩
  · rw [← map_mul, ← map_add]
    refine map_ne_zero_of_fraction_ne_zero φ ?_
    push_cast [hy1]
    rw [valuation_exponent_eq_algebra_map]
    show algebraMap ℂ (FractionRing analytic_on_complex_ball) (exists_uniform_exponent_for_matrix_coefficients i 2) * _ + algebraMap ℂ (FractionRing analytic_on_complex_ball) (exists_uniform_exponent_for_matrix_coefficients i 3) ≠ 0
    rw [IsScalarTower.algebraMap_apply ℂ analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (exists_uniform_exponent_for_matrix_coefficients i 2),
      IsScalarTower.algebraMap_apply ℂ analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (exists_uniform_exponent_for_matrix_coefficients i 3), ← map_mul, ← map_add]
    refine fraction_map_ne_zero s0 ?_
    simp only [map_mul, map_add, bind_constants_algebra_map, eval_optional_coordinate_eq]
    exact (hmo s0).1
  · have := congrArg φ (Subtype.ext (show
      ((y' (.inl (i, 0)) * (y' (.inr (.inl (i, 2))) * y' (optional_relation_witness o) + y' (.inr (.inl (i, 3)))) : E) : FractionRing analytic_on_complex_ball) =
      ((y' (.inr (.inl (i, 0))) * y' (optional_relation_witness o) + y' (.inr (.inl (i, 1))) : E) : FractionRing analytic_on_complex_ball) by
        push_cast [hy1]
        rw [valuation_exponent_eq_algebra_map]
        have h := congrArg (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball)) hAn
        simp only [map_mul, map_add, ← IsScalarTower.algebraMap_apply ℂ analytic_on_complex_ball (FractionRing analytic_on_complex_ball)] at h
        exact h))
    simpa only [map_mul, map_add] using this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem analytic_intermediate_field_criterion_2 (z : Fin n → analytic_on_complex_ball) (has_fderiv_at_im_of_has_deriv_at : ∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im) (exists_uniform_exponent_for_matrix_coefficients : Fin n → Fin 4 → ℂ)
    (hj : ∀ i, (fun s => AnalyticFieldExtensions_1.complex_differential_factor ((z i : analytic_parameter_space → ℂ) s)) ∈ analytic_on_complex_ball)
    {E : IntermediateField k (FractionRing analytic_on_complex_ball)} (φ : E →ₐ[k] ℂ) (y' : FiniteRelationWitnesses n → E)
    (hy1 : ∀ j, (y' j : FractionRing analytic_on_complex_ball) = analytic_relation_fraction z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients j) (s0 : analytic_parameter_space) (G : MvPolynomial (Fin n) k) :
    aeval (AnalyticFieldExtensions_1.coordinate_combination (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3))))) G = 0 ↔
      ∀ s, aeval (fun i => AnalyticFieldExtensions_1.complex_differential_factor ((z i : analytic_parameter_space → ℂ) s)) G = 0 := by
  let h_loc_13930 : Fin n → analytic_on_complex_ball := fun i => ⟨_, hj i⟩
  let h_loc_6950 : Fin n → E := fun i => 1728 * y' (.inl (i, 2)) ^ 3 / (y' (.inl (i, 2)) ^ 3 - y' (.inl (i, 3)) ^ 2)
  have e1 : AnalyticFieldExtensions_1.coordinate_combination (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3)))) = fun i => φ (h_loc_6950 i) := by
    funext i; simp only [AnalyticFieldExtensions_1.coordinate_combination, h_loc_6950, map_div₀, map_mul, map_pow, map_sub, map_ofNat]
  have e2 : (fun i => E.val (h_loc_6950 i)) = fun i => IsScalarTower.toAlgHom k analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (h_loc_13930 i) := by
    funext i
    show ((h_loc_6950 i : E) : FractionRing analytic_on_complex_ball) = algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (h_loc_13930 i)
    simp only [h_loc_6950]
    push_cast [hy1]
    exact modular_invariant_identity (z i) (has_fderiv_at_im_of_has_deriv_at i) s0 (h_loc_13930 i) fun s => rfl
  rw [e1, ← comp_aeval_apply, map_eq_zero, ← map_eq_zero E.val, comp_aeval_apply, e2, ← comp_aeval_apply,
    map_eq_zero_iff _ (by exact IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball))]
  exact ⟨fun h s => by
      have := congrArg ((bind_constants_eq_eval s).restrictScalars k) h
      rwa [map_zero, comp_aeval_apply] at this,
    fun h => eq_of_common_integral_witnesses fun s => by
      have := comp_aeval_apply h_loc_13930 ((bind_constants_eq_eval s).restrictScalars k) G
      rw [AlgHom.restrictScalars_apply] at this
      rw [this, map_zero]
      exact h s⟩

end

end AnalyticFieldExtensions_2.B
