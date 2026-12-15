import P.PolynomialExpressionBoundMapOfMonomial_M73713
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.continuous_polynomial_bound
open Matrix Complex SiegelGeometry SiegelGeometry.holds_for_admissible_forms
open scoped ComplexOrder
variable {g G : ℕ} {E : Matrix (Fin G) (Fin g) ℂ} {T T' X : WittCoordinateLift G}

theorem localized_indicator_weight_sub_eq (height_succ_le_pow_two : mv_polynomial_continuity_condition) {τ s : WittCoordinateLift g} (h : τ ∈ exi_130 g) (hs : s ∈ scaled_ball_mean_le_integral τ) {x : WittCoordinateLift g} (e : x = s * (τ - smooth_mollifier_commutator_deriv_bound τ)) :
    ∃ k : WittCoordinateLift g, k.PosDef ∧ ((1 - smooth_mollifier_commutator_deriv_bound x * x) * k).PosDef ∧ ((1 - x * smooth_mollifier_commutator_deriv_bound x) * k).PosDef := by
  have z := ((height_succ_le_pow_two g τ h).1 τ h).1.2
  have p := hs.2
  rw [(height_succ_le_pow_two g τ h).2.2.1, Matrix.mul_zero, sub_zero] at z
  have a : (τ.map im).map ofReal * (τ.map im)⁻¹.map ofReal = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans (by
    rw [mul_nonsing_inv _ h.2.det_pos.ne'.isUnit]; exact Matrix.map_one _ rfl rfl)
  have b : τ - smooth_mollifier_commutator_deriv_bound τ = (2 * I) • (τ.map im).map ofReal := by ext i j; simp [Complex.sub_conj]; ring
  have c : smooth_mollifier_commutator_deriv_bound ((1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal) = (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal := by ext i j; simp [map_ofNat]
  have d : (1 - smooth_mollifier_commutator_deriv_bound x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal =
      (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal - sᴴ * (τ.map im).map ofReal * s := by
    rw [sub_mul, one_mul, e, map_mul, map_sub, matrix_involution_involutive, ← neg_sub τ, b, show smooth_mollifier_commutator_deriv_bound s = sᴴ from congrArg smooth_mollifier_commutator_deriv_bound hs.1.symm]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, mul_one, smul_neg, smul_smul, ← neg_smul]
    rw [show -(1 / 4 * (2 * (I * (2 * I)))) = 1 by linear_combination (-1 : ℂ) * I_mul_I, one_smul]
  rw [← d] at p
  have q : (smooth_mollifier_commutator_deriv_bound ((1 - smooth_mollifier_commutator_deriv_bound x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal)).PosDef := p.conjTranspose.transpose
  rw [map_mul, map_sub, map_mul, map_one, matrix_involution_involutive, c] at q
  exact ⟨_, z, p, q⟩
theorem is_unit_det_sub_conjugate (height_succ_le_pow_two : mv_polynomial_continuity_condition) {τ τ' : WittCoordinateLift g} (h : τ ∈ exi_130 g) (h' : τ' ∈ exi_130 g) : IsUnit (τ' - smooth_mollifier_commutator_deriv_bound τ).det := by
  have := ((height_succ_le_pow_two g τ h).2.1 _ ((height_succ_le_pow_two g τ h).1 τ' h').1).2.2
  rw [co, add_sub_cancel] at this
  exact isUnit_nonsing_inv_det_iff.1 this.isUnit
theorem vanishing_of_homogeneous_saturation {n : ℕ} (A : WittCoordinateLift G) (L : (Fin n → ℂ) →ₗ[ℂ] WittCoordinateLift G) (s : Set (Fin n → ℂ)) :
    matrix_analytic_on ℂ (fun w => A + L w) s ∧ ∀ w y, matrix_directional_derivative ℂ (fun w => A + L w) w y = L y :=
  ⟨fun i j w _ => analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).analyticAt w),
    fun w y => Matrix.ext fun i j => congrArg (· y)
      ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).hasFDerivAt.const_add (A i j)).fderiv⟩
theorem fderiv_block_component {n : ℕ} {Φ : (Fin n → ℂ) → WittCoordinateLift G} {w : Fin n → ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (y : Fin n → ℂ) :
    of (fderiv ℂ (fun w i j => Φ w i j) w y) = matrix_directional_derivative ℂ Φ w y :=
  congrArg (fun f => of (f y)) (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (h i j).differentiableAt.hasFDerivAt).fderiv

def InvolutionPreservingRepresentation (E : Matrix (Fin G) (Fin g) ℂ) : Set (WittCoordinateLift G) := {T | T.IsSymm ∧ Eᵀ * T * E ∈ exi_130 g}
abbrev transfer_of_algebraic_independent_images (E : Matrix (Fin G) (Fin g) ℂ) (T' T : WittCoordinateLift G) : WittCoordinateLift G := 1 - E * Eᵀ - (T' - smooth_mollifier_commutator_deriv_bound T) * (E * Eᵀ)
def witt_pullback (E : Matrix (Fin G) (Fin g) ℂ) (y : WittCoordinateLift g) : WittCoordinateLift G →ₗ[ℂ] WittCoordinateLift g :=
  ⟨⟨fun X => Eᵀ * X * E * y⁻¹, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def PairedRepresentationBounds (H : upper_half_plane_relation G ℂ) (W : Submodule ℂ (upper_half_plane_relation G ℂ)) : Prop :=
  (∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) ∧ (∀ A ∈ W, smooth_mollifier_commutator_deriv_bound A ∈ W) ∧ ∀ A ∈ W, H * A - A * H ∈ W
variable (height_succ_le_pow_two : mv_polynomial_continuity_condition) (hE : Eᵀ * E = 1) (hc : E.map (starRingEnd ℂ) = E)
section
include hc
theorem commutator_bound_congruence (A : WittCoordinateLift G) : smooth_mollifier_commutator_deriv_bound (Eᵀ * A * E) = Eᵀ * smooth_mollifier_commutator_deriv_bound A * E := by
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]
theorem transpose_mul_difference_mul : Eᵀ * (T' - smooth_mollifier_commutator_deriv_bound T) * E = Eᵀ * T' * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E) := by rw [commutator_bound_congruence hc, Matrix.mul_sub, Matrix.sub_mul]
include hE
theorem transpose_mul_transfer : Eᵀ * transfer_of_algebraic_independent_images E T' T = -((Eᵀ * T' * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E)) * Eᵀ) := by
  simp only [← transpose_mul_difference_mul hc, Matrix.mul_sub _ (_ - _), Matrix.mul_sub _ 1, ← Matrix.mul_assoc, hE, Matrix.one_mul, Matrix.mul_one,
    sub_self, zero_sub]
theorem congruent_matrix_correction_identity (rel : (T' - T) * (1 + E * Eᵀ * X) = transfer_of_algebraic_independent_images E T T * X) :
    (Eᵀ * T' * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E)) * (1 + Eᵀ * X * E) = Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E) := by
  have := congrArg (Eᵀ * · * E) rel
  simp only [← Matrix.mul_assoc _ (transfer_of_algebraic_independent_images E T T), transpose_mul_transfer hE hc] at this
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_assoc] at this ⊢
  linear_combination (norm := abel) this
include height_succ_le_pow_two
theorem transfer_is_unit (h : T ∈ InvolutionPreservingRepresentation E) (h' : T' ∈ InvolutionPreservingRepresentation E) : IsUnit (transfer_of_algebraic_independent_images E T' T) := by
  have n : -(E * (Eᵀ * T' * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E))⁻¹ * Eᵀ) * transfer_of_algebraic_independent_images E T' T = E * Eᵀ := by
    rw [neg_mul, Matrix.mul_assoc, transpose_mul_transfer hE hc, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ (is_unit_det_sub_conjugate height_succ_le_pow_two h.2 h'.2)]
  generalize -(E * (Eᵀ * T' * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E))⁻¹ * Eᵀ) = N at n
  exact IsUnit.of_mul_eq_one_right (N + 1 + (T' - smooth_mollifier_commutator_deriv_bound T) * N) (by
    rw [add_mul, add_mul, mul_assoc, n, one_mul, transfer_of_algebraic_independent_images]; abel)
theorem witt_pullback_symmetric (h : T ∈ InvolutionPreservingRepresentation E) (auxiliary_polynomial_substitution_1 : (transfer_of_algebraic_independent_images E T T * X).IsSymm) : (witt_pullback E (Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E)) X).IsSymm := by
  have y : (Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E))⁻¹.IsSymm := (h.2.1.sub (h.2.1.map (starRingEnd ℂ))).inv
  have : witt_pullback E (Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E)) X = -((Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E))⁻¹ * (Eᵀ * (transfer_of_algebraic_independent_images E T T * X) * E) *
      (Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E))⁻¹) := by
    rw [← Matrix.mul_assoc Eᵀ, transpose_mul_transfer hE hc, Matrix.neg_mul, Matrix.neg_mul, mul_neg, neg_mul, neg_neg, Matrix.mul_assoc _ Eᵀ,
      Matrix.mul_assoc _ (Eᵀ * X), nonsing_inv_mul_cancel_left _ _ (is_unit_det_sub_conjugate height_succ_le_pow_two h.2 h.2)]; rfl
  rw [this]
  refine IsSymm.neg ?_
  rw [IsSymm, transpose_mul, transpose_mul, y.eq, transpose_mul, transpose_mul, auxiliary_polynomial_substitution_1.eq, transpose_transpose]
  simp only [Matrix.mul_assoc]
theorem exi_109 (h : T ∈ InvolutionPreservingRepresentation E) (auxiliary_polynomial_substitution_1 : (transfer_of_algebraic_independent_images E T T * X).IsSymm) (hs : witt_pullback E (Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E)) X ∈ scaled_ball_mean_le_integral (Eᵀ * T * E)) :
    IsUnit (1 + E * Eᵀ * X).det ∧ ∀ T', (T' - T) * (1 + E * Eᵀ * X) = transfer_of_algebraic_independent_images E T T * X → T' ∈ InvolutionPreservingRepresentation E := by
  have u := is_unit_det_sub_conjugate height_succ_le_pow_two h.2 h.2
  obtain ⟨a, -, b⟩ := (height_succ_le_pow_two g _ h.2).2.1 _ hs
  have x : 1 + Eᵀ * X * E = ((Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E))⁻¹ + witt_pullback E _ X) * (Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E)) :=
    (congrArg₂ (· + ·) (nonsing_inv_mul _ u).symm (nonsing_inv_mul_cancel_right _ _ u).symm).trans (add_mul _ _ _).symm
  have k : IsUnit (1 + E * Eᵀ * X).det := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, x, det_mul]; exact b.isUnit.mul u
  refine ⟨k, fun T' rel => ⟨?_, ?_⟩⟩
  · have k' := (isUnit_iff_isUnit_det _).2 k
    have exists_unique_adic_variable_lift : (E * Eᵀ)ᵀ = E * Eᵀ := transpose_mul _ _
    have r := congrArg transpose rel
    have s := auxiliary_polynomial_substitution_1.eq
    rw [s] at r
    simp only [transpose_mul (_ - _), transpose_mul _ X, transpose_sub, transpose_add, transpose_one, exists_unique_adic_variable_lift, h.1.eq,
      show (smooth_mollifier_commutator_deriv_bound T)ᵀ = smooth_mollifier_commutator_deriv_bound T from (h.1.map _).eq] at r s
    refine k'.mul_left_injective (((isUnit_transpose _).2 k').mul_right_injective ?_)
    simp only [transpose_add, transpose_mul _ X, transpose_one, exists_unique_adic_variable_lift, transfer_of_algebraic_independent_images] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) r * (1 + e * X) - (1 + Xᵀ * e) * rel - s * e * X
  · have r := congruent_matrix_correction_identity hE hc rel
    rw [x, ← mul_assoc, ((isUnit_iff_isUnit_det _).2 u).mul_eq_right] at r
    exact (sub_eq_iff_eq_add'.1 (inv_eq_left_inv r).symm).symm.subst (motive := (· ∈ exi_130 g)) a
theorem surjective_aeval_of_presentation_equiv (h : T ∈ InvolutionPreservingRepresentation E) (h' : T' ∈ InvolutionPreservingRepresentation E) : ∃ X, (T' - T) * (1 + E * Eᵀ * X) = transfer_of_algebraic_independent_images E T T * X ∧
    witt_pullback E (Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E)) X ∈ scaled_ball_mean_le_integral (Eᵀ * T * E) := by
  obtain ⟨X, e⟩ : ∃ X, transfer_of_algebraic_independent_images E T' T * X = T' - T :=
    ⟨_, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (transfer_is_unit height_succ_le_pow_two hE hc h h'))⟩
  have rel : (T' - T) * (1 + E * Eᵀ * X) = transfer_of_algebraic_independent_images E T T * X := by
    simp only [transfer_of_algebraic_independent_images] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) -e
  have r := congrArg (· * (Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E))⁻¹) (congruent_matrix_correction_identity hE hc rel)
  simp only [mul_nonsing_inv _ (is_unit_det_sub_conjugate height_succ_le_pow_two h.2 h.2), mul_assoc (_ - _), add_mul, one_mul] at r
  exact ⟨X, rel, (sub_eq_iff_eq_add'.2 (inv_eq_right_inv r)).subst (motive := (· ∈ scaled_ball_mean_le_integral _)) ((height_succ_le_pow_two g _ h.2).1 _ h'.2).1⟩

theorem exists_chart_for_parameter_fiber (u1 : dedekind_valuation_condition_1) (mem_subfield_of_algebraic_sequence : matrix_inv_and_det_derivative_formulas) {H : WittCoordinateLift G → upper_half_plane_relation G ℂ}
    (hH : ∀ T ∈ InvolutionPreservingRepresentation E, IsUnit (exists_fraction_of_adjoin_eq (E * Eᵀ) T).det ∧ H T * exists_fraction_of_adjoin_eq (E * Eᵀ) T = exists_fraction_of_adjoin_eq (E * Eᵀ) T * integral_differential_tensor_lattice) (h : T ∈ InvolutionPreservingRepresentation E)
    {W : Submodule ℂ (upper_half_plane_relation G ℂ)} (g_of_lefschetz_and_symmetric_operators : PairedRepresentationBounds (H T) W) (auxiliary_polynomial_substitution_1 : ∀ Z ∈ W.map (ev T), Z.IsSymm) {n : ℕ}
    (hn : n = Module.finrank ℂ (W.map (ev T))) : ∃ (D : Set (Fin n → ℂ)) (Φ : (Fin n → ℂ) → WittCoordinateLift G) (Ξ : Fin n → WittCoordinateLift G),
    (IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = {T' ∈ InvolutionPreservingRepresentation E | H T' - H T ∈ W}) ∧ matrix_analytic_on ℂ Φ D ∧ LinearIndependent ℂ Ξ ∧
    (∀ w ∈ D, ∃ k : WittCoordinateLift G, k.det ≠ 0 ∧ stacked_period_matrix (Φ w) * k = exists_fraction_of_adjoin_eq (E * Eᵀ) T * fromRows (1 : WittCoordinateLift G) (∑ i, w i • Ξ i)) ∧
    (∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
      ∀ Z, Z ∈ W.map (ev (Φ w)) ↔ ∃ y, Z = of (fderiv ℂ (fun w i j => Φ w i j) w y)) ∧
    ∀ W', PairedRepresentationBounds (H T) W' → ∃ U : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ U = Module.finrank ℂ ((W ⊓ W').map (ev T)) ∧
      (∀ w ∈ D, Φ w ∈ {T' ∈ InvolutionPreservingRepresentation E | H T' - H T ∈ W'} ↔ w ∈ U) ∧
      ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ W'.map (ev T) ↔ y ∈ U := by
  obtain ⟨u, hT⟩ := hH T h
  have K := transfer_is_unit height_succ_le_pow_two hE hc h h
  have K' := (isUnit_iff_isUnit_det _).1 K
  have e0 : ∀ W, PairedRepresentationBounds (H T) W → ∀ X, transfer_of_algebraic_independent_images E T T * X ∈ W.map (ev T) ↔ exists_alg_equiv_of_fixed_values (exists_fraction_of_adjoin_eq (E * Eᵀ) T) (lo G X) ∈ W := fun W g X => by
    rw [mem_eval_image_iff u (X := 0) (by simp) g.1 hT g.2.2 (by simp) (by simp), mul_zero, add_zero, mul_one]
    exact ⟨fun ⟨ζ, a, b⟩ => K.mul_right_injective b ▸ a, fun a => ⟨X, a, rfl⟩⟩
  have ln : ∀ W, PairedRepresentationBounds (H T) W → ∀ T' ∈ InvolutionPreservingRepresentation E, ∀ X, (T' - T) * (1 + E * Eᵀ * X) = transfer_of_algebraic_independent_images E T T * X → witt_pullback E _ X ∈ scaled_ball_mean_le_integral (Eᵀ * T * E) →
      (H T' - H T ∈ W ↔ exists_alg_equiv_of_fixed_values (exists_fraction_of_adjoin_eq (E * Eᵀ) T) (lo G X) ∈ W) := fun W g T' a X rel s =>
    (localized_indicator_weight_sub_eq height_succ_le_pow_two h.2 s (nonsing_inv_mul_cancel_right _ (Eᵀ * X * E) (is_unit_det_sub_conjugate height_succ_le_pow_two h.2 h.2)).symm).elim fun k ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ =>
      polynomial_expression_bound_map_of_monomials u rel g.1 hT g.2.2 (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE, Matrix.one_mul])
        (by simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]) g.2.1 (hH T' a).2 fun ζ z =>
          positive_definite_matrix_equation shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection (by rw [commutator_bound_congruence hc]; simpa only [Matrix.mul_assoc] using z)
  obtain ⟨L, L1, L2⟩ : ∃ L : (Fin n → ℂ) →ₗ[ℂ] WittCoordinateLift G, Function.Injective L ∧
      LinearMap.range (LinearMap.mulLeft ℂ (transfer_of_algebraic_independent_images E T T) ∘ₗ L) = W.map (ev T) := by
    let b := (Module.finBasisOfFinrankEq ℂ _ hn.symm).equivFun.symm
    refine ⟨LinearMap.mulLeft ℂ (transfer_of_algebraic_independent_images E T T)⁻¹ ∘ₗ (Submodule.subtype _ ∘ₗ b.toLinearMap), ((isUnit_nonsing_inv_iff.2 K).mul_right_injective.comp
      (Subtype.val_injective.comp b.injective) :), ?_⟩
    rw [← LinearMap.comp_assoc, ← LinearMap.mulLeft_mul, mul_nonsing_inv _ K', LinearMap.mulLeft_one, LinearMap.id_comp,
      LinearMap.range_comp_of_range_eq_top _ b.range, Submodule.range_subtype]
  have period_coordinate_list : ∀ w, transfer_of_algebraic_independent_images E T T * L w ∈ W.map (ev T) := fun w => L2.le ⟨w, rfl⟩
  have exponential_coordinate_list : ∀ X, exists_alg_equiv_of_fixed_values (exists_fraction_of_adjoin_eq (E * Eᵀ) T) (lo G X) ∈ W → ∃ w, L w = X := fun X a =>
    (L2.ge ((e0 W g_of_lefschetz_and_symmetric_operators X).2 a)).imp fun w b => K.mul_right_injective b
  obtain ⟨-, -, c0, commuting_span_involution_bound, ⟨O, def_101, ist_100⟩, -⟩ := height_succ_le_pow_two g _ h.2
  let S := witt_pullback E (Eᵀ * T * E - smooth_mollifier_commutator_deriv_bound (Eᵀ * T * E)) ∘ₗ L
  have P := fun w (a : w ∈ S ⁻¹' scaled_ball_mean_le_integral (Eᵀ * T * E)) => exi_109 height_succ_le_pow_two hE hc h (auxiliary_polynomial_substitution_1 _ (period_coordinate_list w)) a
  have z : 0 ∈ S ⁻¹' scaled_ball_mean_le_integral (Eᵀ * T * E) := (c0.trans S.map_zero.symm).subst (motive := (· ∈ scaled_ball_mean_le_integral _)) ((height_succ_le_pow_two g _ h.2).1 _ h.2).1
  have a1 := vanishing_of_homogeneous_saturation T (LinearMap.mulLeft ℂ (smooth_mollifier_commutator_deriv_bound T * (E * Eᵀ) + (1 - E * Eᵀ)) ∘ₗ L)
  have a2 := vanishing_of_homogeneous_saturation 1 (LinearMap.mulLeft ℂ (E * Eᵀ) ∘ₗ L)
  obtain ⟨ana_103, mollify_support_and_fderiv⟩ := (u1 ℂ _ _).1 _ _ _ _ _ (a1 _).1 (((u1 ℂ _ _).2.2 _ _ (a2 _).1).2.2 fun w a => (P w a).1.ne_zero)
  simp only [(a1 ∅).2] at mollify_support_and_fderiv
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin n → ℂ) → WittCoordinateLift G, Φ = fun w => (T + (smooth_mollifier_commutator_deriv_bound T * (E * Eᵀ) + (1 - E * Eᵀ)) * L w) * (1 + E * Eᵀ * L w)⁻¹ :=
    ⟨_, rfl⟩
  replace ana_103 : matrix_analytic_on ℂ Φ _ := hΦ ▸ ana_103
  have rel : ∀ w ∈ S ⁻¹' scaled_ball_mean_le_integral (Eᵀ * T * E), (Φ w - T) * (1 + E * Eᵀ * L w) = transfer_of_algebraic_independent_images E T T * L w := fun w a => by
    rw [sub_mul, hΦ, nonsing_inv_mul_cancel_right _ _ (P w a).1, transfer_of_algebraic_independent_images]
    generalize E * Eᵀ = e
    noncomm_ring
  have d : ∀ w ∈ S ⁻¹' scaled_ball_mean_le_integral (Eᵀ * T * E), ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) w y) * (1 + E * Eᵀ * L w) =
      transfer_of_algebraic_independent_images E (Φ w) T * L y := fun w a y => by
    rw [fderiv_block_component fun i j => ana_103 i j w a, hΦ]
    refine (congrArg (· * _) (mollify_support_and_fderiv w a y)).trans ?_
    rw [(mem_subfield_of_algebraic_sequence ℂ _ _ _ w y (a2 _).1 (P w a).1.ne_zero).1, (a2 ∅).2]
    have := nonsing_inv_mul _ (P w a).1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, transfer_of_algebraic_independent_images]
    generalize E * Eᵀ = e at this ⊢
    generalize (1 + e * L w)⁻¹ = k at this ⊢
    linear_combination (norm := noncomm_ring)
      ((smooth_mollifier_commutator_deriv_bound T * e + (1 - e)) * L y - (T + (smooth_mollifier_commutator_deriv_bound T * e + (1 - e)) * L w) * (k * (e * L y))) * this
  have k : ∀ w ∈ S ⁻¹' scaled_ball_mean_le_integral (Eᵀ * T * E), IsUnit (1 + E * Eᵀ * L w) := fun w a => (isUnit_iff_isUnit_det _).2 (P w a).1
  have m := fun w a => (P w a).2 _ (rel w a)
  have p0 : Φ 0 = T := by simp [hΦ]
  refine ⟨_, Φ, L ∘ Pi.basisFun ℂ _, ⟨?_, commuting_span_involution_bound.linear_preimage (S.restrictScalars ℝ), z, p0, ?_⟩, ana_103,
    (Pi.basisFun ℂ _).linearIndependent.map' L (LinearMap.ker_eq_bot.2 L1), fun w a => ⟨_, (P w a).1.ne_zero, ?_⟩,
    fun w a => ⟨fun y y' e => L1 ((transfer_is_unit height_succ_le_pow_two hE hc h (m w a)).mul_right_injective
      ((d w a y).symm.trans ((congrArg (of · * _) e).trans (d w a y')))), fun Z => ?_⟩, fun W' g' =>
    ⟨(W'.map (ev T)).comap (LinearMap.mulLeft ℂ (transfer_of_algebraic_independent_images E T T) ∘ₗ L), ?_, fun w a =>
      (and_iff_right (m w a)).trans ((ln W' g' _ (m w a) _ (rel w a) a).trans (e0 W' g' _).symm), fun y => ?_⟩⟩
  · convert def_101.preimage S.continuous_of_finiteDimensional using 1
    exact Set.ext fun w => by rw [ist_100]; exact and_iff_left (witt_pullback_symmetric height_succ_le_pow_two hE hc h (auxiliary_polynomial_substitution_1 _ (period_coordinate_list w)))
  · refine Set.ext fun T' => ⟨?_, fun ⟨a, b⟩ => ?_⟩
    · rintro ⟨w, a, rfl⟩
      exact ⟨m w a, (ln W g_of_lefschetz_and_symmetric_operators _ (m w a) _ (rel w a) a).2 ((e0 W g_of_lefschetz_and_symmetric_operators _).1 (period_coordinate_list w))⟩
    · obtain ⟨X, r, s⟩ := surjective_aeval_of_presentation_equiv height_succ_le_pow_two hE hc h a
      obtain ⟨w, rfl⟩ := exponential_coordinate_list X ((ln W g_of_lefschetz_and_symmetric_operators _ a X r s).1 b)
      exact ⟨w, s, sub_left_injective ((k w s).mul_left_injective ((rel w s).trans r.symm))⟩
  · simp only [Function.comp, ← map_smul, ← map_sum]
    exact (block_row_factorization (rel w a)).trans (congrArg (fun y => _ * fromRows (1 : WittCoordinateLift G) (L y)) ((Pi.basisFun ℂ _).sum_repr w).symm)
  · rw [mem_eval_image_iff u (rel w a) g_of_lefschetz_and_symmetric_operators.1 hT g_of_lefschetz_and_symmetric_operators.2.2 ((e0 W g_of_lefschetz_and_symmetric_operators _).1 (period_coordinate_list w)) (k w a)]
    exact ⟨fun ⟨ζ, b, c⟩ => (exponential_coordinate_list ζ b).imp fun y (e : L y = ζ) => (k w a).mul_left_injective (c.trans (e ▸ (d w a y).symm)),
      fun ⟨y, e⟩ => ⟨L y, (e0 W g_of_lefschetz_and_symmetric_operators _).1 (period_coordinate_list y), e ▸ d w a y⟩⟩
  · rw [(Submodule.equivMapOfInjective _ (show Function.Injective (LinearMap.mulLeft ℂ (transfer_of_algebraic_independent_images E T T) ∘ₗ L) from
      K.mul_right_injective.comp L1) _).finrank_eq, Submodule.map_comap_eq, L2]
    refine congrArg (fun U : Submodule ℂ (WittCoordinateLift G) => Module.finrank ℂ U) (le_antisymm (fun Z ⟨a, b⟩ => ?_) (Submodule.map_inf_le _))
    obtain ⟨X, rfl⟩ : ∃ X, Z = transfer_of_algebraic_independent_images E T T * X := ⟨_, (mul_nonsing_inv_cancel_left _ _ K').symm⟩
    have := map_eval_homogeneous_smul u (X := 0) (T' := T) (by simp) 0 0 X 0
    simp only [mul_zero, add_zero, mul_one, sub_zero] at this
    exact ⟨_, ⟨(e0 W g_of_lefschetz_and_symmetric_operators X).1 a, (e0 W' g' X).1 b⟩, this⟩
  · have := d 0 z y
    rw [map_zero, mul_zero, add_zero, mul_one, p0] at this
    exact this ▸ Iff.rfl
end

end is_admissible_matrix.continuous_polynomial_bound
