import P.EvalAndPolyNeZeroOfValuationOne_M89608
import P.ExistsContinuousPolynomialDividedDiffe_M48218
import P.OneMatrixAction_M19561
import P.CoefficientNormEstimate_M19542
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace differential_continuity_condition.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry differential_continuity_condition.is_regular_within_at Filter Topology Metric
variable {g : ℕ}

instance transform_matrix_polynomial (g : ℕ) : MulAction (GermExpressionBound g) (exi_130 g) where
  smul γ τ := ⟨arithmeticAction_1 γ.1 τ.1, matrix_action_mem_of_maps_le γ τ.2⟩
  one_smul _ := Subtype.ext one_matrix_action
  mul_smul a b τ := Subtype.ext (matrix_mul_action_eq_comp_apply a b τ.2)
def exists_congruent_factor (τ σ : WittCoordinateLift g) : ℂ := (-I • (τ - disjoint_average_norm_dist_bounds σ)).det
def o153732 (τ : WittCoordinateLift g) : ℝ := √(2 ^ g * (τ.map im).det)
def exists_fraction_of_adjoin_eq (τ : WittCoordinateLift g) : upper_half_plane_relation g ℂ := fromCols (stacked_period_matrix τ) (stacked_period_matrix (disjoint_average_norm_dist_bounds τ))
theorem positive_and_sq_eq_scaled_det {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : 0 < o153732 τ ∧ o153732 τ * o153732 τ = 2 ^ g * (τ.map im).det :=
  have p : 0 < 2 ^ g * (τ.map im).det := mul_pos (by positivity) h.2.det_pos
  ⟨Real.sqrt_pos.2 p, Real.mul_self_sqrt p.le⟩
theorem congruent_factor_self {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : exists_congruent_factor τ τ = (o153732 τ * o153732 τ : ℝ) := by
  have e : -I • (τ - disjoint_average_norm_dist_bounds τ) = ofRealHom.mapMatrix ((2 : ℝ) • τ.map im) := by
    ext i j
    apply Complex.ext <;> simp [disjoint_average_norm_dist_bounds, two_mul]
  rw [exists_congruent_factor, e, ← RingHom.map_det, det_smul, Fintype.card_fin, (positive_and_sq_eq_scaled_det h).2]
  rfl
theorem exi_114 {a b : WittCoordinateLift g} {s t : ℂ} {A B : upper_half_plane_relation g ℂ} (ha : A * stacked_period_matrix a = s • stacked_period_matrix a) (hb : B * stacked_period_matrix b = t • stacked_period_matrix b)
    (hA : (J (Fin g) ℂ * A)ᵀ = J (Fin g) ℂ * A) (h : aᵀ = a) :
    (stacked_period_matrix a)ᵀ * ((2 : ℂ)⁻¹ • (-(J (Fin g) ℂ * B) + -(J (Fin g) ℂ * A))) * stacked_period_matrix b = (2⁻¹ * (s - t)) • (b - a) := by
  have e : (stacked_period_matrix a)ᵀ * (J (Fin g) ℂ * stacked_period_matrix b) = b - a := by
    simp [stacked_period_matrix, J, transpose_fromRows, fromBlocks_mul_fromRows, fromCols_mul_fromRows, h, sub_eq_neg_add]
  have e1 : (stacked_period_matrix a)ᵀ * (J (Fin g) ℂ * A) = -(s • ((stacked_period_matrix a)ᵀ * J (Fin g) ℂ)) := by
    rw [← hA, ← transpose_mul, Matrix.mul_assoc, ha, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
      Matrix.mul_neg, smul_neg]
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg, e1]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hb, Matrix.mul_smul, e]
  module
theorem conjugate_stacked_period_matrix (τ : WittCoordinateLift g) : (stacked_period_matrix τ).map (starRingEnd ℂ) = stacked_period_matrix (disjoint_average_norm_dist_bounds τ) := by
  ext (i | i) j <;> simp [stacked_period_matrix, disjoint_average_norm_dist_bounds, one_apply, apply_ite (starRingEnd ℂ)]
theorem witt_lift_involution (τ : WittCoordinateLift g) : disjoint_average_norm_dist_bounds (disjoint_average_norm_dist_bounds τ) = τ := Matrix.ext fun _ _ => Complex.conj_conj _
theorem symplectic_period_identities {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : toC (complex_of_rooted_direction_system τ) * stacked_period_matrix τ = I • stacked_period_matrix τ ∧
    toC (complex_of_rooted_direction_system τ) * stacked_period_matrix (disjoint_average_norm_dist_bounds τ) = -I • stacked_period_matrix (disjoint_average_norm_dist_bounds τ) ∧ toC (finite_type_of_open_fiber_point τ) = -(J (Fin g) ℂ * toC (complex_of_rooted_direction_system τ)) ∧
    (J (Fin g) ℂ * toC (complex_of_rooted_direction_system τ))ᵀ = J (Fin g) ℂ * toC (complex_of_rooted_direction_system τ) := by
  obtain ⟨-, -, h1, -, h2⟩ := (coefficient_norm_estimate g).1 τ h
  have e : toC (complex_of_rooted_direction_system τ) * stacked_period_matrix τ = I • stacked_period_matrix τ := (h2 _).2 rfl
  have blo_104 : (J (Fin g) ℝ).map ofRealHom = J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  have spe_100 : toC (finite_type_of_open_fiber_point τ) = -(J (Fin g) ℂ * toC (complex_of_rooted_direction_system τ)) := by
    rw [← blo_104]
    exact (Matrix.map_neg _ (map_neg ofRealHom) _).trans (congrArg Neg.neg (Matrix.map_mul (f := ofRealHom)))
  refine ⟨e, ?_, spe_100, neg_injective ?_⟩
  · have := congrArg (·.map (starRingEnd ℂ)) e
    simp only [Matrix.map_mul] at this
    rw [show (toC (complex_of_rooted_direction_system τ)).map (starRingEnd ℂ) = toC (complex_of_rooted_direction_system τ) from Matrix.ext fun _ _ => conj_ofReal _, conjugate_stacked_period_matrix] at this
    rw [this, ← conjugate_stacked_period_matrix]
    ext i j
    simp
  · rw [← transpose_neg, ← spe_100]
    exact congrArg toC (show (finite_type_of_open_fiber_point τ)ᵀ = finite_type_of_open_fiber_point τ from h1.1.eq)
theorem norm_det_eq_factor_sq {τ σ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (h' : σ ∈ exi_130 g) :
    ‖(exists_fraction_of_adjoin_eq σ).det‖ * |block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point σ)| * ‖(exists_fraction_of_adjoin_eq τ).det‖ = ‖exists_congruent_factor τ σ‖ * ‖exists_congruent_factor τ σ‖ := by
  obtain ⟨a1, a2, a3, -⟩ := symplectic_period_identities h
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := symplectic_period_identities h'
  have s1 : σᵀ = σ := h'.1
  have s2 : (disjoint_average_norm_dist_bounds σ)ᵀ = disjoint_average_norm_dist_bounds σ := h'.1.map _
  have e0 : ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (finite_type_of_open_fiber_point τ + finite_type_of_open_fiber_point σ)) = (2 : ℂ)⁻¹ • (toC (finite_type_of_open_fiber_point τ) + toC (finite_type_of_open_fiber_point σ)) := by
    ext i j
    simp [toC, mul_add]
  have e1 : (starRingEnd ℂ).mapMatrix (exists_fraction_of_adjoin_eq σ) = fromCols (stacked_period_matrix (disjoint_average_norm_dist_bounds σ)) (stacked_period_matrix σ) := by
    rw [RingHom.mapMatrix_apply, exists_fraction_of_adjoin_eq, fromCols_map, conjugate_stacked_period_matrix, conjugate_stacked_period_matrix, witt_lift_involution]
  have e2 : ((starRingEnd ℂ).mapMatrix (exists_fraction_of_adjoin_eq σ))ᵀ * ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (finite_type_of_open_fiber_point τ + finite_type_of_open_fiber_point σ)) * exists_fraction_of_adjoin_eq τ =
      fromBlocks (-I • (τ - disjoint_average_norm_dist_bounds σ)) 0 0 ((starRingEnd ℂ).mapMatrix (-I • (τ - disjoint_average_norm_dist_bounds σ))) := by
    rw [e0, e1, a3, def_100, exists_fraction_of_adjoin_eq, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, exi_114 blm_100 a1 par_102 s2, exi_114 blm_100 a2 par_102 s2,
      exi_114 evr_100 a1 par_102 s1, exi_114 evr_100 a2 par_102 s1, sub_self, sub_self, mul_zero, zero_smul, zero_smul,
      show 2⁻¹ * (-I - I) = -I by ring, show 2⁻¹ * (I - -I) = I by ring]
    congr 1
    ext i j
    simp [disjoint_average_norm_dist_bounds]
  have spe_100 := congrArg (fun A => ‖A.det‖) e2
  simp only [det_mul, det_transpose, ← RingHom.map_det, det_fromBlocks_zero₂₁, norm_mul, Complex.norm_conj] at spe_100
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  exact spe_100
theorem block_quadratic_form_bound {τ σ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (h' : σ ∈ exi_130 g) : 1 ≤ block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point σ) ∧
    (block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point σ) ≤ 1 → finite_type_of_open_fiber_point τ = finite_type_of_open_fiber_point σ) ∧ (∀ v, v ⬝ᵥ finite_type_of_open_fiber_point σ *ᵥ v ≤ 4 * block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point σ) ^ 2 * (v ⬝ᵥ finite_type_of_open_fiber_point τ *ᵥ v)) ∧
    ∀ κ, 1 ≤ κ → (∀ v, v ⬝ᵥ finite_type_of_open_fiber_point σ *ᵥ v ≤ κ * (v ⬝ᵥ finite_type_of_open_fiber_point τ *ᵥ v)) → block_diagonal_sum (finite_type_of_open_fiber_point τ) (finite_type_of_open_fiber_point σ) ≤ κ ^ Fintype.card (power_series_order_ideal g) :=
  exists_continuous_polynomial_divided_difference ((coefficient_norm_estimate g).1 τ h).2.2.1 ((coefficient_norm_estimate g).1 σ h').2.2.1 ((coefficient_norm_estimate g).1 τ h).2.2.2.1 ((coefficient_norm_estimate g).1 σ h').2.2.2.1
abbrev exists_residue_hom (x y : exi_130 g) : ℝ := lie_representation_of_adjoint_generation (fun x y : exi_130 g => exists_congruent_factor x.1 y.1) (fun x => o153732 x.1) x y
theorem residue_distance_lower_bound (x y : exi_130 g) : exists_residue_hom x y ^ 2 = block_diagonal_sum (finite_type_of_open_fiber_point x.1) (finite_type_of_open_fiber_point y.1) ∧ 1 ≤ exists_residue_hom x y := by
  have f : ∀ τ ∈ exi_130 g, ‖(exists_fraction_of_adjoin_eq τ).det‖ = o153732 τ * o153732 τ := fun τ h => by
    have e := norm_det_eq_factor_sq h h
    rw [block_diagonal_sum, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, ((coefficient_norm_estimate g).1 τ h).2.2.2.1, abs_one, mul_one, congruent_factor_self h,
      Complex.norm_real, Real.norm_of_nonneg (mul_self_nonneg _)] at e
    exact (mul_self_inj (norm_nonneg _) (mul_self_nonneg _)).1 e
  have e := norm_det_eq_factor_sq x.2 y.2
  have p := (positive_and_sq_eq_scaled_det x.2).1
  have q := (positive_and_sq_eq_scaled_det y.2).1
  have d := (block_quadratic_form_bound x.2 y.2).1
  rw [f _ x.2, f _ y.2, abs_of_nonneg (zero_le_one.trans d)] at e
  have e2 : exists_residue_hom x y ^ 2 = block_diagonal_sum (finite_type_of_open_fiber_point x.1) (finite_type_of_open_fiber_point y.1) := by
    rw [exists_residue_hom, lie_representation_of_adjoint_generation, div_pow, div_eq_iff (by positivity), sq, ← e]
    ring
  exact ⟨e2, (one_le_sq_iff₀ (div_nonneg (norm_nonneg _) (mul_pos p q).le)).1 (d.trans_eq e2.symm)⟩
theorem quadratic_form_invariant_under_action (γ : GermExpressionBound g) : Function.Surjective (toR (exists_derivation_over_algebraic_extension γ.1)).mulVec ∧ ∀ τ ∈ exi_130 g, ∀ v,
    (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ v) ⬝ᵥ finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ) *ᵥ (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ v) = v ⬝ᵥ finite_type_of_open_fiber_point τ *ᵥ v := by
  obtain ⟨h1, h2, -, h4⟩ := nondegenerate_matrix_conditions_hold g
  have blo_104 : (J (Fin g) ℚ).map (Rat.castHom ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have e := congrArg (·.map (Rat.castHom ℝ)) (SymplecticGroup.mem_iff'.1 (h2 γ).1)
  simp only [Matrix.map_mul, blo_104] at e
  replace e : (toR (exists_derivation_over_algebraic_extension γ.1))ᵀ * J (Fin g) ℝ * toR (exists_derivation_over_algebraic_extension γ.1) = J (Fin g) ℝ := e
  have u := SymplecticGroup.symplectic_det (SymplecticGroup.mem_iff'.2 e)
  refine ⟨fun v => ⟨(toR (exists_derivation_over_algebraic_extension γ.1))⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩, fun τ h v => ?_⟩
  rw [← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, h1,
    ((h4 _ (h2 γ).1).2 τ h).2.1]
  conv_rhs => rw [← e]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one]

def period_differentiability_condition (g : ℕ) : Prop := ∀ γ : GermExpressionBound g, ∀ τ ∈ exi_130 g,
  ‖(den γ.1 τ).det‖ ^ 2 * ((arithmeticAction_1 γ.1 τ).map im).det = (τ.map im).det
theorem local_bound_matrix_image (hP : period_differentiability_condition g) (Δ : Subgroup (GermExpressionBound g)) :
    AutomorphyMetricCompatibility (fun x y : exi_130 g => exists_congruent_factor x.1 y.1) (fun (δ : Δ) x => (den δ.1.1 x.1).det) fun x => o153732 x.1 := by
  have pos : ∀ (x : exi_130 g) v, 0 ≤ v ⬝ᵥ finite_type_of_open_fiber_point x.1 *ᵥ v := fun x v =>
    ((coefficient_norm_estimate g).1 _ x.2).2.2.1.posSemidef.dotProduct_mulVec_nonneg v
  have cmp : ∀ (x y : exi_130 g) v, v ⬝ᵥ finite_type_of_open_fiber_point y.1 *ᵥ v ≤ 4 * exists_residue_hom x y ^ 4 * (v ⬝ᵥ finite_type_of_open_fiber_point x.1 *ᵥ v) ∧
      v ⬝ᵥ finite_type_of_open_fiber_point x.1 *ᵥ v ≤ 4 * exists_residue_hom x y ^ 4 * (v ⬝ᵥ finite_type_of_open_fiber_point y.1 *ᵥ v) := fun x y v => by
    rw [show exists_residue_hom x y ^ 4 = (exists_residue_hom x y ^ 2) ^ 2 by ring, (residue_distance_lower_bound x y).1]
    exact ⟨(block_quadratic_form_bound x.2 y.2).2.2.1 v, block_sum_comm (finite_type_of_open_fiber_point y.1) (finite_type_of_open_fiber_point x.1) ▸ (block_quadratic_form_bound y.2 x.2).2.2.1 v⟩
  refine ⟨fun x => (positive_and_sq_eq_scaled_det x.2).1, fun γ δ x => ?_, fun γ x => ?_, fun x => congruent_factor_self x.2, fun x y h => ?_,
    ⟨16 ^ Fintype.card (power_series_order_ideal g), 4 * Fintype.card (power_series_order_ideal g), fun γ x y => ?_⟩, fun y => ?_⟩
  · exact (congrArg det ((((nondegenerate_matrix_conditions_hold g).2.1 δ.1).2 x.1 x.2).2 γ.1)).trans (det_mul _ _)
  · refine (mul_self_inj (mul_nonneg (positive_and_sq_eq_scaled_det (γ • x).2).1.le (norm_nonneg _)) (positive_and_sq_eq_scaled_det x.2).1.le).1 ?_
    rw [mul_mul_mul_comm, (positive_and_sq_eq_scaled_det (γ • x).2).2, (positive_and_sq_eq_scaled_det x.2).2, ← hP γ.1 x.1 x.2]
    show 2 ^ g * ((arithmeticAction_1 γ.1.1 x.1).map im).det * _ = _
    ring
  · refine (residue_distance_lower_bound x y).2.lt_of_ne fun e => h (Subtype.ext ((coefficient_norm_estimate g).2.1 x.2 y.2 ?_))
    have := congrArg (J (Fin g) ℝ * ·) ((block_quadratic_form_bound x.2 y.2).2.1 (by rw [← (residue_distance_lower_bound x y).1, ← e, one_pow]))
    simpa only [finite_type_of_open_fiber_point, mul_neg, ← Matrix.mul_assoc, J_squared, neg_mul, one_mul, neg_neg] using this
  · have a1 := (residue_distance_lower_bound x y).2
    have a2 := (residue_distance_lower_bound (γ • x) y).2
    have a3 := one_le_pow₀ (n := 4) (one_le_mul_of_one_le_of_one_le a1 a2)
    have le_one_sub_inv_mul := (block_quadratic_form_bound (γ • y).2 y.2).2.2.2 (16 * (exists_residue_hom x y * exists_residue_hom (γ • x) y) ^ 4) (by linarith) fun v => by
      obtain ⟨w, rfl⟩ := (quadratic_form_invariant_under_action γ.1).1 v
      have evr_100 := (cmp (γ • x) y (toR (exists_derivation_over_algebraic_extension γ.1.1) *ᵥ w)).1
      rw [show _ ⬝ᵥ finite_type_of_open_fiber_point (γ • x).1 *ᵥ _ = _ from (quadratic_form_invariant_under_action γ.1).2 x.1 x.2 w] at evr_100
      rw [show _ ⬝ᵥ finite_type_of_open_fiber_point (γ • y).1 *ᵥ _ = _ from (quadratic_form_invariant_under_action γ.1).2 y.1 y.2 w]
      exact evr_100.trans ((mul_le_mul_of_nonneg_left (cmp x y w).2 (by positivity)).trans_eq (by ring))
    rw [← (residue_distance_lower_bound _ _).1, mul_pow 16, ← pow_mul] at le_one_sub_inv_mul
    exact (le_self_pow₀ (residue_distance_lower_bound _ _).2 two_ne_zero).trans le_one_sub_inv_mul
  · have hp := ((coefficient_norm_estimate g).1 _ y.2).2.2.1
    obtain ⟨C, hC⟩ := (Set.finite_range fun p : power_series_order_ideal g × power_series_order_ideal g => (finite_type_of_open_fiber_point y.1)⁻¹ p.1 p.1 + 4 * finite_type_of_open_fiber_point y.1 p.2 p.2).bddAbove
    refine exists_summable_inverse_power (fun (δ : Δ) (p : power_series_order_ideal g × power_series_order_ideal g) => δ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Subtype.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ C 4 (fun γ => (residue_distance_lower_bound _ _).2)
      fun γ p => ?_
    have evr_100 := (cmp (γ • y) y (toR (exists_derivation_over_algebraic_extension γ.1.1) *ᵥ Pi.single p.2 1)).1
    rw [show _ ⬝ᵥ finite_type_of_open_fiber_point (γ • y).1 *ᵥ _ = _ from (quadratic_form_invariant_under_action γ.1).2 y.1 y.2 _, single_dotProduct, one_mul,
      mulVec_single_one (finite_type_of_open_fiber_point y.1), col_apply] at evr_100
    have blm_100 := coeff_le_valuation_sum hp (toR (exists_derivation_over_algebraic_extension γ.1.1) *ᵥ Pi.single p.2 1) p.1
    have def_100 : (toR (exists_derivation_over_algebraic_extension γ.1.1) *ᵥ Pi.single p.2 1) p.1 = γ.1.1 p.1 p.2 := by simp [toR, exists_derivation_over_algebraic_extension]
    have par_102 := one_le_pow₀ (n := 4) (residue_distance_lower_bound (γ • y) y).2
    have auxiliary_height_bound := mul_le_mul_of_nonneg_right (hC ⟨p, rfl⟩) (zero_le_one.trans par_102)
    have polynomial_matrix_data_1 := le_mul_of_one_le_right (hp.inv.diag_pos (i := p.1)).le par_102
    rw [def_100] at blm_100
    show _ ≤ C * exists_residue_hom (γ • y) y ^ 4
    linarith

theorem differentiable_at_tsum_of_local_bound {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ι → E → ℂ) {u : ι → ℝ} (hu : Summable u) {c : E}
    (h : ∀ᶠ x in 𝓝 c, ∀ i, DifferentiableAt ℂ (f i) x ∧ ‖f i x‖ ≤ u i) : DifferentiableAt ℂ (fun x => ∑' i, f i x) c := by
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.eventually_nhds_iff_ball.1 h
  have r1 := half_pos tendsto_inv_pow_at_top_zero
  have b := fun x hx => hr x (ball_subset_ball (half_le_self tendsto_inv_pow_at_top_zero.le) hx)
  refine (hasFDerivAt_tsum_of_isPreconnected ((hu.add hu).div_const (r / 2)) isOpen_ball
    (convex_ball c (r / 2)).isPreconnected (fun i x hx => (b x hx i).1.hasFDerivAt) (fun i x hx => ?_)
    (mem_ball_self r1) (hu.of_norm_bounded fun i => (b c (mem_ball_self r1) i).2) (mem_ball_self r1)).differentiableAt
  have s := ball_half_subset x hx
  exact norm_fderiv_le_div_of_mapsTo_ball (fun y hy => (hr y (s hy) i).1.differentiableWithinAt)
    (fun y hy => (dist_le_norm_add_norm _ _).trans (add_le_add (hr y (s hy) i).2 (b x hx i).2)) r1
def auxiliary_polynomial_substitution_1 (x : Fin g → Fin g → ℂ) : WittCoordinateLift g := of fun i j => 2⁻¹ * (x i j + x j i)
theorem auxiliary_substitution_eq_2 {x : Fin g → Fin g → ℂ} (h : of x ∈ exi_130 g) : auxiliary_polynomial_substitution_1 x = of x := Matrix.ext fun i j => by
  have : x j i = x i j := h.1.apply i j
  simp only [auxiliary_polynomial_substitution_1, of_apply, this]
  ring
theorem continuous_auxiliary_substitution : Continuous (auxiliary_polynomial_substitution_1 (g := g)) := continuous_matrix fun i j => by
  simp only [auxiliary_polynomial_substitution_1, of_apply]
  fun_prop
theorem aeval_orthogonal_splitting {c : Fin g → Fin g → ℂ} (h : auxiliary_polynomial_substitution_1 c ∈ exi_130 g) : ∀ᶠ x in 𝓝 c, auxiliary_polynomial_substitution_1 x ∈ exi_130 g := by
  have hc : Continuous fun z : (Fin g → Fin g → ℂ) × (Fin g → ℝ) => z.2 ⬝ᵥ (auxiliary_polynomial_substitution_1 z.1).map im *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuous_auxiliary_substitution.comp continuous_fst).matrix_map continuous_im).matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (auxiliary_polynomial_substitution_1 x).map im *ᵥ v) fun v wed_100 => (hc.tendsto (c, v)).eventually_const_lt
      (h.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, wed_100⟩))] with x hx
  have s : (auxiliary_polynomial_substitution_1 x).IsSymm := Matrix.ext fun i j => by simp only [auxiliary_polynomial_substitution_1, transpose_apply, of_apply, add_comm]
  refine ⟨s, PosDef.of_dotProduct_mulVec_pos (s.map im) fun v wed_100 => ?_⟩
  have n := norm_pos_iff.2 wed_100
  have := hx (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
def pm (γ : upper_half_plane_relation g ℤ) (σ τ : WittCoordinateLift g) : ℂ := (-I • ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ +
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ - disjoint_average_norm_dist_bounds σ * den γ τ)).det
theorem period_multiplier_eq_factor_mul_det (γ : GermExpressionBound g) (σ : WittCoordinateLift g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : pm γ.1 σ τ = exists_congruent_factor (arithmeticAction_1 γ.1 τ) σ * (den γ.1 τ).det := by
  rw [exists_congruent_factor, ← det_mul, Matrix.smul_mul, Matrix.sub_mul, arithmeticAction_1,
    nonsing_inv_mul_cancel_right _ _ (((nondegenerate_matrix_conditions_hold g).2.1 γ).2 τ h).1.isUnit, pm]
theorem differentiable_period_factor (γ : upper_half_plane_relation g ℤ) (σ : WittCoordinateLift g) : Differentiable ℂ fun x => pm γ σ (auxiliary_polynomial_substitution_1 x) := by
  simp only [pm, den, det_apply', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, auxiliary_polynomial_substitution_1, of_apply,
    smul_eq_mul]
  fun_prop

structure BoundedSiegelForm (Δ : Subgroup (GermExpressionBound g)) (k : ℕ) (f : WittCoordinateLift g → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : witt_function_condition f
  inv : ∀ γ ∈ Δ, ∀ τ ∈ exi_130 g, f (arithmeticAction_1 γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∃ C : ℝ, ∀ τ ∈ exi_130 g, ‖f τ‖ * o153732 τ ^ k ≤ C
variable {Δ : Subgroup (GermExpressionBound g)} {k l : ℕ} {f f' : WittCoordinateLift g → ℂ}
theorem BoundedSiegelForm.const (c : ℂ) : BoundedSiegelForm Δ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖, fun _ _ => by simp⟩
theorem BoundedSiegelForm.mul (h : BoundedSiegelForm Δ k f) (h' : BoundedSiegelForm Δ l f') : BoundedSiegelForm Δ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.integral_of_derivation_valuation_bounds.mul h'.integral_of_derivation_valuation_bounds, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', fun τ t => ?_⟩
  have := (positive_and_sq_eq_scaled_det t).1
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hC τ t) (hC' τ t) (by positivity) (le_trans (by positivity) (hC τ t))
theorem BoundedSiegelForm.fg_adjoin_and_is_transcendence_basis (h : BoundedSiegelForm Δ k f) (h' : BoundedSiegelForm Δ k f') : BoundedSiegelForm Δ k fun τ => f τ - f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.integral_of_derivation_valuation_bounds.sub h'.integral_of_derivation_valuation_bounds, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C + C', fun τ t => ?_⟩
  have := mul_le_mul_of_nonneg_right (norm_sub_le (f τ) (f' τ)) (pow_pos (positive_and_sq_eq_scaled_det t).1 k).le
  linarith [hC τ t, hC' τ t]
theorem BoundedSiegelForm.pow (h : BoundedSiegelForm Δ k f) (n : ℕ) : BoundedSiegelForm Δ (k * n) fun τ => f τ ^ n := by
  induction n with
  | zero => simpa only [pow_zero, mul_zero] using BoundedSiegelForm.const 1
  | succ n ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

def witt_pair_kernel (Δ : Subgroup (GermExpressionBound g)) (k : ℕ) (σ τ : WittCoordinateLift g) : ℂ := ∑' δ : Δ, (exists_congruent_factor (arithmeticAction_1 δ.1.1 τ) σ * (den δ.1.1 τ).det)⁻¹ ^ k
theorem continuous_period_height : Continuous (o153732 (g := g)) :=
  Real.continuous_sqrt.comp (continuous_const.fun_mul (continuous_id.matrix_map continuous_im).matrix_det)
theorem continuous_period_pairing (σ : WittCoordinateLift g) : Continuous fun τ => exists_congruent_factor τ σ :=
  Continuous.matrix_det (A := fun τ : WittCoordinateLift g => -I • (τ - disjoint_average_norm_dist_bounds σ)) (by fun_prop)
theorem exists_summable_period_majorant {σ : WittCoordinateLift g} (hσ : σ ∈ exi_130 g) (h0 : ∀ δ : Δ, ∀ τ ∈ exi_130 g, pm δ.1.1 σ τ ≠ 0)
    (h : ∀ R : ℝ, ∃ u : Δ → ℝ, Summable u ∧ ∀ τ ∈ exi_130 g, ‖exists_congruent_factor τ σ‖ / (o153732 τ * o153732 σ) ≤ R → ∀ δ : Δ,
      ‖(pm δ.1.1 σ τ)⁻¹ ^ k‖ * (o153732 τ * o153732 σ) ^ k ≤ u δ) : witt_function_condition (witt_pair_kernel Δ k σ) := fun c hc => by
  have c1 : auxiliary_polynomial_substitution_1 c ∈ exi_130 g := by
    rw [auxiliary_substitution_eq_2 hc]
    exact hc
  have n1 : Continuous fun x : Fin g → Fin g → ℂ => o153732 (auxiliary_polynomial_substitution_1 x) * o153732 σ := (continuous_period_height.comp' continuous_auxiliary_substitution).fun_mul continuous_const
  have power_growth_estimate_of_le_pow := mul_pos (positive_and_sq_eq_scaled_det c1).1 (positive_and_sq_eq_scaled_det hσ).1
  have polynomial_bound_by_sixth_power : Tendsto (fun x => ‖exists_congruent_factor (auxiliary_polynomial_substitution_1 x) σ‖ / (o153732 (auxiliary_polynomial_substitution_1 x) * o153732 σ)) (𝓝 c) (𝓝 (‖exists_congruent_factor (auxiliary_polynomial_substitution_1 c) σ‖ / (o153732 (auxiliary_polynomial_substitution_1 c) * o153732 σ))) :=
    (((continuous_period_pairing σ).comp' continuous_auxiliary_substitution).norm.tendsto c).div (n1.tendsto c) power_growth_estimate_of_le_pow.ne'
  obtain ⟨u, hu, h1⟩ := h (‖exists_congruent_factor (auxiliary_polynomial_substitution_1 c) σ‖ / (o153732 (auxiliary_polynomial_substitution_1 c) * o153732 σ) + 1)
  have d := differentiable_at_tsum_of_local_bound (fun (δ : Δ) x => (pm δ.1.1 σ (auxiliary_polynomial_substitution_1 x))⁻¹ ^ k) (hu.div_const ((o153732 (auxiliary_polynomial_substitution_1 c) * o153732 σ / 2) ^ k)) (c := c) (by
    filter_upwards [aeval_orthogonal_splitting c1, polynomial_bound_by_sixth_power.eventually_le_const (lt_add_one _),
      (n1.tendsto c).eventually_const_le (half_lt_self power_growth_estimate_of_le_pow)] with x x1 deformed_anticommutator cubic_parameter_bound δ
    refine ⟨((differentiable_period_factor δ.1.1 σ x).fun_inv (h0 δ _ x1)).fun_pow k, (le_div_iff₀ (pow_pos (half_pos power_growth_estimate_of_le_pow) k)).2 ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos power_growth_estimate_of_le_pow).le cubic_parameter_bound k) (norm_nonneg _)).trans (h1 _ x1 deformed_anticommutator δ))
  have e : ∀ x, of x ∈ exi_130 g → witt_pair_kernel Δ k σ (of x) = ∑' δ : Δ, (pm δ.1.1 σ (auxiliary_polynomial_substitution_1 x))⁻¹ ^ k := fun x hx =>
    tsum_congr fun δ => by rw [auxiliary_substitution_eq_2 hx, period_multiplier_eq_factor_mul_det δ.1 σ hx]
  exact d.differentiableWithinAt.congr e (e c hc)
theorem eventually_bounded_siegel_form (hP : period_differentiability_condition g) (Δ : Subgroup (GermExpressionBound g)) (y : exi_130 g) : ∀ᶠ k in atTop, BoundedSiegelForm Δ k (witt_pair_kernel Δ k y.1) := by
  have K := local_bound_matrix_image hP Δ
  obtain ⟨m, hm⟩ := K.exists_exponential_summability y
  obtain ⟨m', hm'⟩ := K.derivation_coordinate_valuation y
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop m'] with k shifted_commutator_sandwich_eq_zero mul_106
  refine ⟨exists_summable_period_majorant y.2 (fun δ τ t => ?_) fun R => (hm R).imp fun u h => ⟨h.1, fun τ t b δ => ?_⟩,
    fun γ u τ t => K.exists_computable_theta_level k y ⟨τ, t⟩ ⟨γ, u⟩, (hm' k mul_106).imp fun C h τ t => h ⟨τ, t⟩⟩
  · rw [period_multiplier_eq_factor_mul_det δ.1 y.1 t]
    exact mul_ne_zero (K.eva_108 ⟨_, matrix_action_mem_of_maps_le δ.1 t⟩ y) (K.derivation_criterion_of_generators δ ⟨τ, t⟩)
  · rw [period_multiplier_eq_factor_mul_det δ.1 y.1 t]
    exact h.2 k shifted_commutator_sandwich_eq_zero ⟨τ, t⟩ b δ

theorem coefficient_property_of_finite_expansion (hP : period_differentiability_condition g) (Δ : Subgroup (GermExpressionBound g)) {y : WittCoordinateLift g} (hy : y ∈ exi_130 g) {T : Set (WittCoordinateLift g)} (hT : T.Finite) :
    (∀ t ∈ T, t ∈ exi_130 g ∧ ∀ δ ∈ Δ, arithmeticAction_1 δ.1 y ≠ t) → ∃ k f, BoundedSiegelForm Δ k f ∧ f y ≠ 0 ∧ ∀ t ∈ T, f t = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0, _, .const 1, one_ne_zero, nofun⟩
  | @insert t T _ _ ih =>
    intro h
    obtain ⟨⟨t1, t2⟩, h⟩ := Set.forall_mem_insert.1 h
    obtain ⟨k, f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := ih h
    obtain ⟨e, e0, he⟩ := (local_bound_matrix_image hP Δ).coefficient_property_of_finite_expansion ⟨y, hy⟩ ⟨t, t1⟩ fun δ x => t2 δ.1 δ.2 (congrArg Subtype.val x)
    obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := (he.and ((tendsto_id.const_mul_atTop' e0).eventually
      ((eventually_bounded_siegel_form hP Δ ⟨y, hy⟩).and (eventually_bounded_siegel_form hP Δ ⟨t, t1⟩)))).exists
    exact ⟨_, _, (((BoundedSiegelForm.const (witt_pair_kernel Δ (e * m) t t)).mul dot_product_singleton_words).fg_adjoin_and_is_transcendence_basis ((BoundedSiegelForm.const (witt_pair_kernel Δ (e * m) y t)).mul ad_cube_apply_eq_ad_apply)).mul f1,
      mul_ne_zero m1 f2, Set.forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_eq_zero.2 (mul_comm _ _)) _,
        fun x hx => mul_eq_zero_of_right _ (map_ring_bifiltration_exp_mul_exp x hx)⟩⟩

end differential_continuity_condition.ClosedProjectiveEmbedding
