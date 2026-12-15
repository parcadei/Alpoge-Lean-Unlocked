import P.AevalPreservesCongruence_M08948
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.G
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section ring
variable {R : Type} [CommRing R]
def valuation_nat_eq_one_of_comap_eq (A : upper_half_plane_relation g R) : power_series_order_ideal g × power_series_order_ideal g → R := fun p => A p.1 p.2
def bounded_doubled_coordinates (x : power_series_order_ideal g × power_series_order_ideal g → R) : upper_half_plane_relation g R := Matrix.of fun i j => x (i, j)
theorem eventually_valuation_eq_one (v : HomogeneousDerivationPolynomial g R) (A : upper_half_plane_relation g R) : valuation_nat_eq_one_of_comap_eq (cont_diff_at_complex_linear_apply v A) = v *ᵥ valuation_nat_eq_one_of_comap_eq A := rfl
theorem mul_mem_of_gap_induction (v w : HomogeneousDerivationPolynomial g R) (Y : upper_half_plane_relation g R) : cont_diff_at_complex_linear_apply (v * w) Y = cont_diff_at_complex_linear_apply v (cont_diff_at_complex_linear_apply w Y) :=
  congrArg bounded_doubled_coordinates (Matrix.mulVec_mulVec (valuation_nat_eq_one_of_comap_eq Y) v w).symm
theorem one_action_eq_self (Y : upper_half_plane_relation g R) : cont_diff_at_complex_linear_apply (1 : HomogeneousDerivationPolynomial g R) Y = Y := congrArg bounded_doubled_coordinates (Matrix.one_mulVec (valuation_nat_eq_one_of_comap_eq Y))
theorem linear_apply_sub (v w : HomogeneousDerivationPolynomial g R) (Y : upper_half_plane_relation g R) : cont_diff_at_complex_linear_apply (v - w) Y = cont_diff_at_complex_linear_apply v Y - cont_diff_at_complex_linear_apply w Y :=
  congrArg bounded_doubled_coordinates (Matrix.sub_mulVec v w (valuation_nat_eq_one_of_comap_eq Y))
theorem iterated_transform_add (v w : HomogeneousDerivationPolynomial g R) (Y : upper_half_plane_relation g R) : cont_diff_at_complex_linear_apply (v + w) Y = cont_diff_at_complex_linear_apply v Y + cont_diff_at_complex_linear_apply w Y :=
  congrArg bounded_doubled_coordinates (Matrix.add_mulVec v w (valuation_nat_eq_one_of_comap_eq Y))
theorem eval_homogeneous_smul (a : R) (v : HomogeneousDerivationPolynomial g R) (Y : upper_half_plane_relation g R) : cont_diff_at_complex_linear_apply (a • v) Y = a • cont_diff_at_complex_linear_apply v Y :=
  congrArg bounded_doubled_coordinates (Matrix.smul_mulVec a v (valuation_nat_eq_one_of_comap_eq Y))
theorem linear_apply_zero (Y : upper_half_plane_relation g R) : cont_diff_at_complex_linear_apply (0 : HomogeneousDerivationPolynomial g R) Y = 0 := congrArg bounded_doubled_coordinates (Matrix.zero_mulVec (valuation_nat_eq_one_of_comap_eq Y))
theorem ext_of_apply_eq_1 {v w : HomogeneousDerivationPolynomial g R} (h : ∀ Y, cont_diff_at_complex_linear_apply v Y = cont_diff_at_complex_linear_apply w Y) : v = w := by
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  exact congrArg valuation_nat_eq_one_of_comap_eq (h (bounded_doubled_coordinates x))
theorem kronecker_apply_1 (a b Y : upper_half_plane_relation g R) : cont_diff_at_complex_linear_apply (a ⊗ₖ b) Y = a * Y * bᵀ := by
  ext i j
  simp only [cont_diff_at_complex_linear_apply, of_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem ad_apply_eq_commutator (x A : upper_half_plane_relation g R) : cont_diff_at_complex_linear_apply (is_term_add x) A = x * A - A * x := by
  rw [is_term_add, linear_apply_sub, kronecker_apply_1, kronecker_apply_1]; simp
theorem map_polynomial_action {S : Type} [CommRing S] (f : R →+* S) (v : HomogeneousDerivationPolynomial g R) (Y : upper_half_plane_relation g R) :
    (cont_diff_at_complex_linear_apply v Y).map f = cont_diff_at_complex_linear_apply (v.map f) (Y.map f) := by
  ext i j; simp [cont_diff_at_complex_linear_apply]
theorem map_relation_transform {S : Type} [CommRing S] (f : R →+* S) (x : upper_half_plane_relation g R) : (is_term_add x).map f = is_term_add (x.map f) := by
  ext p q
  simp [is_term_add, kroneckerMap_apply, one_apply, apply_ite f]
def matrix_to_derivation_polynomial (R : Type) [CommRing R] : upper_half_plane_relation g R →ₗ[R] HomogeneousDerivationPolynomial g R where
  toFun := is_term_add
  map_add' x y := ext_of_apply_eq_1 fun A => by simp only [iterated_transform_add, ad_apply_eq_commutator]; noncomm_ring
  map_smul' a x := ext_of_apply_eq_1 fun A => by simp [eval_homogeneous_smul, ad_apply_eq_commutator, smul_sub]
theorem term_map_sub (x y : upper_half_plane_relation g R) : is_term_add (x - y) = is_term_add x - is_term_add y := (matrix_to_derivation_polynomial R).map_sub x y
theorem term_map_add (x y : upper_half_plane_relation g R) : is_term_add (x + y) = is_term_add x + is_term_add y := (matrix_to_derivation_polynomial R).map_add x y
theorem terminal_map_smul (a : R) (x : upper_half_plane_relation g R) : is_term_add (a • x) = a • is_term_add x := (matrix_to_derivation_polynomial R).map_smul a x
theorem matrix_bracket_eq_commutator (x y : upper_half_plane_relation g R) : is_term_add (x * y - y * x) = is_term_add x * is_term_add y - is_term_add y * is_term_add x :=
  ext_of_apply_eq_1 fun A => by simp only [linear_apply_sub, mul_mem_of_gap_induction, ad_apply_eq_commutator]; noncomm_ring
theorem domain_scale_eq_ad_sub (a b : upper_half_plane_relation g R) (y : HomogeneousDerivationPolynomial g R) : DomainScaleBound a b y = is_term_add a * y - y * is_term_add b := rfl
theorem domain_scale_sub_add (a b a' b' : upper_half_plane_relation g R) : DomainScaleBound (a - a') (b - b') = DomainScaleBound a b - DomainScaleBound a' b' := by
  ext1 y; simp only [LinearMap.sub_apply, domain_scale_eq_ad_sub, term_map_sub]; noncomm_ring
theorem cubic_relation_of_square_neg_one (a : upper_half_plane_relation g R) (h : a * a = -1) : is_term_add a * is_term_add a * is_term_add a + 4 • is_term_add a = 0 :=
  ext_of_apply_eq_1 fun A => by
    have : (4 • is_term_add a : HomogeneousDerivationPolynomial g R) = is_term_add a + is_term_add a + is_term_add a + is_term_add a := by abel
    simp only [this, iterated_transform_add, mul_mem_of_gap_induction, ad_apply_eq_commutator, linear_apply_zero]
    linear_combination (norm := noncomm_ring) h * a * A - 3 * h * A * a + 3 * a * A * h - A * a * h
theorem domain_scale_annihilating_identity (a : upper_half_plane_relation g R) (h : a * a = -1) : DomainScaleBound a a * (DomainScaleBound a a ^ 2 + 4) * (DomainScaleBound a a ^ 2 + 16) = 0 := by
  have k := cubic_relation_of_square_neg_one a h
  ext1 y
  simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, domain_scale_eq_ad_sub, Module.End.ofNat_apply,
    LinearMap.zero_apply]
  generalize is_term_add a = E at k
  linear_combination (norm := noncomm_ring) (E * E + 16) * k * y - 5 * E * k * y * E + 10 * k * y * E * E
    - y * (E * E + 16) * k + 5 * E * y * E * k - 10 * E * E * y * k
theorem integral_matrix_mul (γ δ : GermExpressionBound g) : integral_matrix_over_ring R (γ * δ) = integral_matrix_over_ring R γ * integral_matrix_over_ring R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem integral_matrix_one : integral_matrix_over_ring R (1 : GermExpressionBound g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem integral_matrix_mul_inv (γ : GermExpressionBound g) : integral_matrix_over_ring R γ * integral_matrix_over_ring R γ⁻¹ = 1 := by rw [← integral_matrix_mul, mul_inv_cancel, integral_matrix_one]
theorem integral_matrix_inv_mul (γ : GermExpressionBound g) : integral_matrix_over_ring R γ⁻¹ * integral_matrix_over_ring R γ = 1 := by rw [← integral_matrix_mul, inv_mul_cancel, integral_matrix_one]
theorem integral_matrix_inv (γ : GermExpressionBound g) : (integral_matrix_over_ring R γ)⁻¹ = integral_matrix_over_ring R γ⁻¹ := Matrix.inv_eq_right_inv (integral_matrix_mul_inv γ)
theorem period_action_map_mul (γ δ : GermExpressionBound g) (x : upper_half_plane_relation g R) : period_relation_action R (γ * δ) x = period_relation_action R γ (period_relation_action R δ x) := by
  simp only [period_relation_action, _root_.mul_inv_rev, integral_matrix_mul, mul_assoc]
theorem one_action_apply_2 (x : upper_half_plane_relation g R) : period_relation_action R (1 : GermExpressionBound g) x = x := by simp [period_relation_action, integral_matrix_one]
theorem period_relation_action_mul_1 (γ : GermExpressionBound g) (x y : upper_half_plane_relation g R) : period_relation_action R γ (x * y) = period_relation_action R γ x * period_relation_action R γ y := by
  have := integral_matrix_inv_mul (R := R) γ
  simp only [period_relation_action]
  linear_combination (norm := noncomm_ring) -(integral_matrix_over_ring R γ * x * this * y * integral_matrix_over_ring R γ⁻¹)
theorem period_action_sub (γ : GermExpressionBound g) (x y : upper_half_plane_relation g R) : period_relation_action R γ (x - y) = period_relation_action R γ x - period_relation_action R γ y := by
  simp only [period_relation_action]; noncomm_ring
theorem period_action_inv_cancel (γ : GermExpressionBound g) (x : upper_half_plane_relation g R) : period_relation_action R γ (period_relation_action R γ⁻¹ x) = x := by rw [← period_action_map_mul, mul_inv_cancel, one_action_apply_2]
theorem period_action_inv (γ : GermExpressionBound g) (x : upper_half_plane_relation g R) : period_relation_action R γ⁻¹ (period_relation_action R γ x) = x := by rw [← period_action_map_mul, inv_mul_cancel, one_action_apply_2]
theorem eval_period_action_polynomial (γ : GermExpressionBound g) (A : upper_half_plane_relation g R) : cont_diff_at_complex_linear_apply ((germ_derivation_polynomial γ).map (Int.cast : ℤ → R)) A = period_relation_action R γ A := by
  have : (germ_derivation_polynomial γ).map (Int.cast : ℤ → R) = integral_matrix_over_ring R γ ⊗ₖ (integral_matrix_over_ring R γ⁻¹)ᵀ := by
    ext p q; simp [germ_derivation_polynomial, integral_matrix_over_ring, kroneckerMap_apply]
  rw [this, kronecker_apply_1, transpose_transpose]; rfl
theorem period_action_polynomial_identity (γ : GermExpressionBound g) (A : upper_half_plane_relation g R) :
    (germ_derivation_polynomial γ).map (Int.cast : ℤ → R) * is_term_add A = is_term_add (period_relation_action R γ A) * (germ_derivation_polynomial γ).map (Int.cast : ℤ → R) :=
  ext_of_apply_eq_1 fun Y => by simp only [mul_mem_of_gap_induction, ad_apply_eq_commutator, eval_period_action_polynomial, period_action_sub, period_relation_action_mul_1]
theorem integral_matrix_preserves_symplectic_form_1 (γ : GermExpressionBound g) : (integral_matrix_over_ring R γ)ᵀ * J (Fin g) R * integral_matrix_over_ring R γ = J (Fin g) R := by
  have h := congrArg (fun M : upper_half_plane_relation g ℤ => M.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have blo_104 : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [blo_104] at h; exact h
theorem place_specialization_action (γ : GermExpressionBound g) (x : upper_half_plane_relation g R) (h : PlaceSpecialization x) : PlaceSpecialization (period_relation_action R γ x) := by
  have h1 := integral_matrix_preserves_symplectic_form_1 (R := R) γ
  have h2 := integral_matrix_mul_inv (R := R) γ
  have h3 := congrArg transpose h2
  rw [transpose_mul, transpose_one] at h3
  simp only [PlaceSpecialization, period_relation_action, transpose_mul] at h ⊢
  generalize integral_matrix_over_ring R γ⁻¹ = b at *
  generalize integral_matrix_over_ring R γ = a at *
  linear_combination (norm := noncomm_ring) bᵀ * h * b + bᵀ * xᵀ * h1 * b + bᵀ * h1 * x * b
    - bᵀ * xᵀ * aᵀ * J (Fin g) R * h2 - h3 * J (Fin g) R * a * x * b
theorem place_specialization_sub {x y : upper_half_plane_relation g R} (h : PlaceSpecialization x) (k : PlaceSpecialization y) : PlaceSpecialization (x - y) := by
  simp only [PlaceSpecialization, transpose_sub] at h k ⊢
  linear_combination (norm := noncomm_ring) h - k
end ring

theorem germ_map_mul (γ δ : GermExpressionBound g) : germ_derivation_polynomial (γ * δ) = germ_derivation_polynomial γ * germ_derivation_polynomial δ := by
  simp only [germ_derivation_polynomial, ← mul_kronecker_mul, _root_.mul_inv_rev, Submonoid.coe_mul, transpose_mul]
theorem germ_derivation_polynomial_one : germ_derivation_polynomial (1 : GermExpressionBound g) = 1 := by simp [germ_derivation_polynomial]
theorem germ_matrix_mul_inv (γ : GermExpressionBound g) : germ_derivation_polynomial γ * germ_derivation_polynomial γ⁻¹ = 1 := by rw [← germ_map_mul, mul_inv_cancel, germ_derivation_polynomial_one]
theorem germ_polynomial_inv_mul (γ : GermExpressionBound g) : germ_derivation_polynomial γ⁻¹ * germ_derivation_polynomial γ = 1 := by rw [← germ_map_mul, inv_mul_cancel, germ_derivation_polynomial_one]
theorem derivation_action_eq_conjugation (γ : GermExpressionBound g) (A : upper_half_plane_relation g ℤ) : cont_diff_at_complex_linear_apply (germ_derivation_polynomial γ) A = γ.1 * A * (γ⁻¹).1 := by
  rw [germ_derivation_polynomial, kronecker_apply_1, transpose_transpose]
theorem coe_mul_inv (γ : GermExpressionBound g) : γ.1 * (γ⁻¹).1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
theorem inv_val_mul_val_1 (γ : GermExpressionBound g) : (γ⁻¹).1 * γ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
theorem conjugate_term (γ : GermExpressionBound g) (x : upper_half_plane_relation g ℤ) : germ_derivation_polynomial γ * is_term_add x * germ_derivation_polynomial γ⁻¹ = is_term_add (γ.1 * x * (γ⁻¹).1) :=
  ext_of_apply_eq_1 fun A => by
    have h := coe_mul_inv γ
    simp only [mul_mem_of_gap_induction, ad_apply_eq_commutator, derivation_action_eq_conjugation, inv_inv]
    linear_combination (norm := noncomm_ring) γ.1 * x * (γ⁻¹).1 * A * h - h * A * γ.1 * x * (γ⁻¹).1
section exists_monic_division_degree_bound
variable {m n k : Type} {l : ℕ}
theorem relative_derivation_mul_left [Fintype n] (x : Matrix m n ℤ) {y : Matrix n k ℤ} (h : Isr_100 l y) : Isr_100 l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h c b).mul_left _
theorem relative_derivation_mul_right [Fintype n] {x : Matrix m n ℤ} (h : Isr_100 l x) (y : Matrix n k ℤ) : Isr_100 l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h a c).mul_right _
theorem eventually_transform_add_1 {x y : Matrix m n ℤ} (h : Isr_100 l x) (h' : Isr_100 l y) : Isr_100 l (x + y) := fun a b => (h a b).add (h' a b)
theorem homogeneous_derivative_sub_smul {x y : Matrix m n ℤ} (h : Isr_100 l x) (h' : Isr_100 l y) : Isr_100 l (x - y) := fun a b => (h a b).sub (h' a b)
theorem relative_derivation_neg {x : Matrix m n ℤ} (h : Isr_100 l x) : Isr_100 l (-x) := fun a b => (h a b).neg_right
end exists_monic_division_degree_bound
theorem congruent_one_inv {N : ℕ} (γ : GermExpressionBound g) (h : congruent_at_prime N γ.1 1) : congruent_at_prime N (γ⁻¹).1 1 := by
  have : (γ⁻¹).1 - 1 = -((γ⁻¹).1 * (γ.1 - 1)) := by rw [mul_sub, inv_val_mul_val_1]; simp
  have h2 : Isr_100 N ((γ⁻¹).1 - 1) := this ▸ relative_derivation_neg (relative_derivation_mul_left _ h)
  exact h2
theorem relative_derivation_of_congruent (γ : GermExpressionBound g) (h : congruent_at_prime 4 γ.1 1) : Isr_100 4 (germ_derivation_polynomial γ - 1) := by
  intro p q
  have e : (germ_derivation_polynomial γ - 1) p q = (γ.1 - 1) p.1 q.1 * (γ⁻¹).1 q.2 p.2 + (1 : upper_half_plane_relation g ℤ) p.1 q.1 * ((γ⁻¹).1 - 1) q.2 p.2 := by
    rw [← one_kronecker_one]
    simp only [germ_derivation_polynomial, Matrix.sub_apply, kroneckerMap_apply, transpose_apply, one_apply, eq_comm (a := q.2)]
    ring
  rw [e]
  exact ((h _ _).mul_right _).add ((congruent_one_inv γ h _ _).mul_left _)
theorem homogeneous_eval_mul (x y : HomogeneousDerivationPolynomial g ℤ) : etale_solution_span_pow (x * y) = etale_solution_span_pow x * etale_solution_span_pow y := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem etale_solution_span_sub (x y : HomogeneousDerivationPolynomial g ℤ) : etale_solution_span_pow (x - y) = etale_solution_span_pow x - etale_solution_span_pow y := by ext; simp [etale_solution_span_pow]
theorem solution_span_one : etale_solution_span_pow (1 : HomogeneousDerivationPolynomial g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem to_real_of_int (x : upper_half_plane_relation g ℤ) : toR (exists_derivation_over_algebraic_extension x) = x.map (Int.cast : ℤ → ℝ) := by ext; simp [toR, exists_derivation_over_algebraic_extension]
theorem real_cast_term_sum (x : upper_half_plane_relation g ℤ) : etale_solution_span_pow (is_term_add x) = is_term_add (x.map (Int.cast : ℤ → ℝ)) := map_relation_transform (Int.castRingHom ℝ) x
theorem germ_action_intertwines (γ : GermExpressionBound g) (A : upper_half_plane_relation g ℝ) : etale_solution_span_pow (germ_derivation_polynomial γ) * is_term_add A = is_term_add (period_relation_action ℝ γ A) * etale_solution_span_pow (germ_derivation_polynomial γ) := period_action_polynomial_identity γ A
theorem germ_mul_inverse_eq_one (γ : GermExpressionBound g) : etale_solution_span_pow (germ_derivation_polynomial γ) * etale_solution_span_pow (germ_derivation_polynomial γ⁻¹) = 1 := by rw [← homogeneous_eval_mul, germ_matrix_mul_inv, solution_span_one]
theorem inverse_germ_factor_mul_self (γ : GermExpressionBound g) : etale_solution_span_pow (germ_derivation_polynomial γ⁻¹) * etale_solution_span_pow (germ_derivation_polynomial γ) = 1 := by rw [← homogeneous_eval_mul, germ_polynomial_inv_mul, solution_span_one]
theorem domain_scale_bound_transform (γ δ : GermExpressionBound g) (a b : upper_half_plane_relation g ℝ) (y : HomogeneousDerivationPolynomial g ℝ) : DomainScaleBound (period_relation_action ℝ γ a) (period_relation_action ℝ δ b) (etale_solution_span_pow (germ_derivation_polynomial γ) * y * etale_solution_span_pow (germ_derivation_polynomial δ⁻¹)) =
    etale_solution_span_pow (germ_derivation_polynomial γ) * DomainScaleBound a b y * etale_solution_span_pow (germ_derivation_polynomial δ⁻¹) := by
  have h1 := germ_action_intertwines γ a
  have h2 := germ_action_intertwines δ⁻¹ (period_relation_action ℝ δ b)
  rw [period_action_inv] at h2
  simp only [domain_scale_eq_ad_sub]
  linear_combination (norm := noncomm_ring) -(h1 * y * etale_solution_span_pow (germ_derivation_polynomial δ⁻¹)) - etale_solution_span_pow (germ_derivation_polynomial γ) * y * h2
theorem symplectic_action_mem_and_intertwine (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 τ ∈ exi_130 g ∧ complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ) = period_relation_action ℝ γ (complex_of_rooted_direction_system τ) := by
  obtain ⟨a1, a2, -, le_one_sub_inv_mul⟩ := exists_square_decomposition_of_quartic g
  obtain ⟨evr_100, blm_100, -⟩ := (le_one_sub_inv_mul _ (a2 γ).1).2 τ h
  rw [a1, blm_100, to_real_of_int]
  exact ⟨evr_100, congrArg (fun z => integral_matrix_over_ring ℝ γ * complex_of_rooted_direction_system τ * z) (integral_matrix_inv γ)⟩

theorem germ_polynomial_compatibility_laws : polynomial_family_property_1 := fun _ => ⟨germ_map_mul, germ_derivation_polynomial_one, relative_derivation_of_congruent, fun x => by rw [real_cast_term_sum, to_real_of_int],
  fun x => map_relation_transform ofRealHom x, fun R _ => ⟨mul_mem_of_gap_induction, fun _ _ => ext_of_apply_eq_1, ad_apply_eq_commutator,
    fun γ A => ⟨eval_period_action_polynomial γ A, period_action_polynomial_identity γ A⟩, ⟨matrix_to_derivation_polynomial R, fun _ => rfl⟩, matrix_bracket_eq_commutator, domain_scale_annihilating_identity⟩⟩

section norm_sq_mul_pow_le_sum_of_squares
variable {m n k R : Type} [SeminormedRing R] {a b : ℝ}
theorem normalized_inverse_mono {x : Matrix m n R} (h : has_normalized_inverse_data a x) (hab : a ≤ b) : has_normalized_inverse_data b x := fun i j => (h i j).trans hab
theorem normalized_inverse_data_mul_2 [Fintype n] {x : Matrix m n R} {y : Matrix n k R} (h : has_normalized_inverse_data a x) (h' : has_normalized_inverse_data b y) :
    has_normalized_inverse_data (Fintype.card n * (a * b)) (x * y) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun c _ => ?_).trans (by simp))
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i c)))
theorem normalized_inverse_add {x y : Matrix m n R} (h : has_normalized_inverse_data a x) (h' : has_normalized_inverse_data b y) : has_normalized_inverse_data (a + b) (x + y) :=
  fun i j => (norm_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem normalized_inverse_sub {x y : Matrix m n R} (h : has_normalized_inverse_data a x) (h' : has_normalized_inverse_data b y) : has_normalized_inverse_data (a + b) (x - y) :=
  fun i j => (norm_sub_le _ _).trans (add_le_add (h i j) (h' i j))
theorem normalized_inverse_neg {x : Matrix m n R} (h : has_normalized_inverse_data a x) : has_normalized_inverse_data a (-x) := fun i j => by simpa using h i j
theorem normalized_inverse_transpose {x : Matrix m n R} (h : has_normalized_inverse_data a x) : has_normalized_inverse_data a xᵀ := fun i j => h j i
theorem bounded_one [DecidableEq n] [NormOneClass R] : has_normalized_inverse_data 1 (1 : Matrix n n R) := fun i j => by
  rw [one_apply]; split_ifs <;> simp
theorem normalized_inverse_data_kronecker {x : Matrix m m R} {y : Matrix n n R} (h : has_normalized_inverse_data a x) (h' : has_normalized_inverse_data b y) : has_normalized_inverse_data (a * b) (x ⊗ₖ y) :=
  fun p q => (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h p.1 q.1)))
theorem normalized_inverse_cast_iff {x : Matrix m n ℤ} : has_normalized_inverse_data a (x.map (Int.cast : ℤ → ℝ)) ↔ has_normalized_inverse_data a x := by
  simp only [has_normalized_inverse_data, map_apply, Int.norm_cast_real]
theorem normalized_inverse_data_of_real_iff {x : Matrix m n ℝ} : has_normalized_inverse_data a (x.map ofReal) ↔ has_normalized_inverse_data a x := by
  simp only [has_normalized_inverse_data, map_apply, Complex.norm_real]
end norm_sq_mul_pow_le_sum_of_squares
theorem normalized_inverse_double {R : Type} [SeminormedCommRing R] [NormOneClass R] {a : ℝ} {x : upper_half_plane_relation g R} (h : has_normalized_inverse_data a x) :
    has_normalized_inverse_data (2 * a) (is_term_add x) := normalized_inverse_mono (normalized_inverse_sub (normalized_inverse_data_kronecker h bounded_one) (normalized_inverse_data_kronecker bounded_one (normalized_inverse_transpose h))) (by linarith)
theorem exists_pow_bound (C : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + k, fun B hB => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hB n)) (by positivity)

end SiegelGeometry.weighted_degree_sequence_condition.G
