import P.MRingComplexityFiltration_M47911
import P.ExistsIntegralCommutatorExpansion_M92669
import P.ExistsChartForParameterFiber_M88500

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N.AnalyticDerivatives
open Matrix Complex Filter Topology finite_scale_index.IsHypersurfacePresentation Sym_100.B

section
variable {X κ ι : Type} (𝓡 : Subalgebra ℂ (X → ℂ))
def theta_conjugation_relation (A : X → Matrix κ κ ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡
def local_section_family_1 (v : X → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
variable {𝓡} {A B : X → Matrix κ κ ℂ} {v w : X → κ → ℂ}
theorem theta_conjugation_relation.const (C : Matrix κ κ ℂ) : theta_conjugation_relation 𝓡 fun _ => C := fun i j => 𝓡.algebraMap_mem (C i j)
theorem local_section_family_1.const (C : κ → ℂ) : local_section_family_1 𝓡 fun _ => C := fun i => 𝓡.algebraMap_mem (C i)
theorem theta_conjugation_relation.add (h : theta_conjugation_relation 𝓡 A) (k : theta_conjugation_relation 𝓡 B) : theta_conjugation_relation 𝓡 fun x => A x + B x := fun i j => add_mem (h i j) (k i j)
theorem theta_conjugation_relation.smul {c : X → ℂ} (k : c ∈ 𝓡) (h : theta_conjugation_relation 𝓡 A) : theta_conjugation_relation 𝓡 fun x => c x • A x := fun i j => mul_mem k (h i j)
theorem local_section_family_1.smul (c : ℂ) (h : local_section_family_1 𝓡 v) : local_section_family_1 𝓡 fun x => c • v x := fun i => 𝓡.smul_mem (h i) c
theorem local_section_family_1.exi_106 (h : local_section_family_1 𝓡 v) : local_section_family_1 𝓡 fun x => -v x := fun i => neg_mem (h i)
theorem theta_conjugation_relation.trdeg_of_independent_coordinate_polynomials (h : theta_conjugation_relation 𝓡 A) : theta_conjugation_relation 𝓡 fun x => (A x)ᵀ := fun i j => h j i
theorem sum_root_multiplicity_eq_degree [Fintype ι] {f g : ι → X → ℂ} (h : ∀ i, f i ∈ 𝓡) (k : ∀ i, g i ∈ 𝓡) : (fun x => ∑ i, f i x * g i x) ∈ 𝓡 := by
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun i _ => mul_mem (h i) (k i)
  convert this using 1
  ext
  simp
theorem theta_conjugation_relation.mul [Fintype κ] (h : theta_conjugation_relation 𝓡 A) (k : theta_conjugation_relation 𝓡 B) : theta_conjugation_relation 𝓡 fun x => A x * B x := fun i j => sum_root_multiplicity_eq_degree (h i) fun l => k l j
theorem theta_conjugation_relation.aeval_preserves_congruence [Fintype κ] (h : theta_conjugation_relation 𝓡 A) (k : local_section_family_1 𝓡 v) : local_section_family_1 𝓡 fun x => A x *ᵥ v x := fun i => sum_root_multiplicity_eq_degree (h i) k
theorem local_section_family_1.exists_equivariant_coordinate_algebra [Fintype ι] {c : X → ι → ℂ} (h : local_section_family_1 𝓡 c) (ξ : ι → κ → ℂ) : local_section_family_1 𝓡 fun x => ∑ j, c x j • ξ j := fun i => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_root_multiplicity_eq_degree h fun j => 𝓡.algebraMap_mem (ξ j i)
theorem local_section_family_1.ad {D : IsHypersurfacePresentation} {v : X → complex_coordinate_condition D.n ℂ} (h : local_section_family_1 𝓡 v) : theta_conjugation_relation 𝓡 fun x => ad D.L ℂ (v x) := fun i j => by
  simp only [finite_scale_index.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum_root_multiplicity_eq_degree h fun k => 𝓡.algebraMap_mem ((D.L.c k).map (Int.cast : ℤ → ℂ) i j)
theorem local_section_family_1.e2 {D : IsHypersurfacePresentation} {v : X → complex_coordinate_condition D.n ℂ} (h : local_section_family_1 𝓡 v) : theta_conjugation_relation 𝓡 fun x => D.e2 (v x) := by
  simp only [IsHypersurfacePresentation.e2, pow_two]
  exact ((theta_conjugation_relation.const 1).add h.ad).add (theta_conjugation_relation.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) (h.ad.mul h.ad))
end

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype κ]
def analytic_at_subalgebra (x : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' a b := AnalyticAt.mul a b
  add_mem' a b := AnalyticAt.add a b
  algebraMap_mem' _ := analyticAt_const
theorem analytic_germ_iff_analytic_at {x : E} {v : E → κ → ℂ} : local_section_family_1 (analytic_at_subalgebra x) v ↔ AnalyticAt ℂ v x := (analyticAt_pi_iff (f := fun i w => v w i)).symm
theorem theta_conjugation_relation.ana_103 {x : E} {A : E → κ → κ → ℂ} (h : theta_conjugation_relation (analytic_at_subalgebra x) A) : AnalyticAt ℂ A x :=
  (analyticAt_pi_iff (f := fun i w => A w i)).2 fun i => analytic_germ_iff_analytic_at.1 (h i)
theorem fderiv_block_component {Φ : E → F} {ψ : ℂ → F} {x V : E} {c : F} (a : DifferentiableAt ℂ Φ x) (b : DifferentiableAt ℂ ψ 0)
    (e : ∀ t : ℂ, Φ (x + t • V) = c + t • ψ t) : fderiv ℂ Φ x V = ψ 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • V) V 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add x
  have h2 : HasDerivAt (fun t : ℂ => c + t • ψ t) (ψ 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).fun_smul b.hasDerivAt).const_add c
  rw [← funext e] at h2
  exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h2
end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {A E X : Matrix κ κ ℂ} {c : ℂ} {v : κ → ℂ}
def map_mod_principal (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (I • A - A ^ 2)
def matrix_condition_quadratic_update (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := -((2 : ℂ)⁻¹ • (I • A + A ^ 2))
theorem negative_imaginary_eigenprojection (h : X * A = -I • X) : X * map_mod_principal A = X ∧ X * matrix_condition_quadratic_update A = 0 := by
  have := I_mul_I
  simp only [map_mod_principal, matrix_condition_quadratic_update, mul_neg, mul_smul_comm, mul_sub, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  constructor <;> match_scalars <;> grind
theorem positive_imaginary_eigenprojection (h : X * A = I • X) : X * matrix_condition_quadratic_update A = X := by
  have := I_mul_I
  simp only [matrix_condition_quadratic_update, mul_neg, mul_smul_comm, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  match_scalars
  grind
theorem projection_fixes_eigenvector (h : A *ᵥ v = I • v) : matrix_condition_quadratic_update A *ᵥ v = v := by
  have := I_mul_I
  simp only [matrix_condition_quadratic_update, neg_mulVec, smul_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul]
  match_scalars
  grind
theorem transformed_matrix_kills_kernel (h : A *ᵥ v = 0) : map_mod_principal A *ᵥ v = 0 := by
  simp only [map_mod_principal, smul_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_self]
theorem map_mod_intertwine (h : A * X = X * E) : map_mod_principal A * X = X * map_mod_principal E := by
  simp only [map_mod_principal, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, pow_two, mul_assoc, h]
  rw [← mul_assoc A, h, mul_assoc]
theorem quadratic_sub_le (A : Matrix κ κ ℂ) : I • (matrix_condition_quadratic_update A - map_mod_principal A) = A := by
  have := I_mul_I
  rw [matrix_condition_quadratic_update, map_mod_principal]
  match_scalars <;> grind
variable (h : A ^ 3 = -A)
include h
theorem map_mod_principal_mul : map_mod_principal A * A = -I • map_mod_principal A := by
  have := I_mul_I
  rw [map_mod_principal, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem padic_matrix_map_mul : matrix_condition_quadratic_update A * A = I • matrix_condition_quadratic_update A := by
  have := I_mul_I
  rw [matrix_condition_quadratic_update, neg_mul, smul_mul_assoc, add_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem principal_map_idempotent : map_mod_principal A * map_mod_principal A = map_mod_principal A := (negative_imaginary_eigenprojection (map_mod_principal_mul h)).1
theorem map_coefficients_of_algebra_compatibility (e : X * A = c • X) (hc : c * c = -4) : X = 0 := by
  have := congrArg (X * ·) h
  simp only [pow_three', ← mul_assoc, e, smul_mul_assoc, smul_smul, mul_neg] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem forbidden_eigenvalue_forces_zero (e : A *ᵥ v = c • v) (hc : c * c = -4) : v = 0 := by
  have := congrArg (· *ᵥ v) h
  simp only [pow_three', ← mulVec_mulVec, e, mulVec_smul, smul_smul, neg_mulVec] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem eigenvalue_neg_i_of_fixed_vector (e : map_mod_principal A *ᵥ v = v) : A *ᵥ v = -I • v := by
  rw [← e, mulVec_mulVec, ← map_mod_intertwine rfl, map_mod_principal_mul h, smul_mulVec]
omit h
theorem finite_bound_of_embedding_weights {place_specialization_with_period_witness h_loc_11109 LieRepresentationData ThetaAdditionLaw C : Matrix κ κ ℂ} (h1 : h_loc_11109 * ThetaAdditionLaw = h_loc_11109) (h2 : ThetaAdditionLaw * h_loc_11109 = ThetaAdditionLaw) (h3 : LieRepresentationData * place_specialization_with_period_witness = place_specialization_with_period_witness) (h4 : place_specialization_with_period_witness * LieRepresentationData = LieRepresentationData)
    (a : ThetaAdditionLaw * LieRepresentationData = 0) (b : LieRepresentationData * LieRepresentationData = LieRepresentationData) (c : ThetaAdditionLaw * ThetaAdditionLaw = ThetaAdditionLaw)
    (e : C = (LieRepresentationData - ThetaAdditionLaw) * (place_specialization_with_period_witness - h_loc_11109) - (place_specialization_with_period_witness - h_loc_11109) * (LieRepresentationData - ThetaAdditionLaw) - (place_specialization_with_period_witness - h_loc_11109) + (LieRepresentationData - ThetaAdditionLaw)) :
    (LieRepresentationData - ThetaAdditionLaw) * C - C * (LieRepresentationData - ThetaAdditionLaw) = C + C := by
  have e1 : ThetaAdditionLaw * place_specialization_with_period_witness = 0 := by rw [← h3, ← mul_assoc, a, zero_mul]
  have e2 : h_loc_11109 * LieRepresentationData = 0 := by rw [← h1, mul_assoc, a, mul_zero]
  obtain rfl : C = place_specialization_with_period_witness * ThetaAdditionLaw - LieRepresentationData * h_loc_11109 := by
    simp only [e, mul_sub, sub_mul, h1, h2, h3, h4, e1, e2]
    abel
  linear_combination (norm := noncomm_ring) h3 * ThetaAdditionLaw - b * h_loc_11109 - e1 * ThetaAdditionLaw + a * h_loc_11109 - place_specialization_with_period_witness * a + LieRepresentationData * e2 + place_specialization_with_period_witness * c - LieRepresentationData * h1
theorem matrix_mul_left_cancel_of_det_ne_zero (u : A.det ≠ 0) (e : A * X = A * E) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_left_cancel e
theorem mul_right_cancel_of_regular (u : A.det ≠ 0) (e : X * A = E * A) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_right_cancel e
end

variable {D : IsHypersurfacePresentation} {a b : complex_coordinate_condition D.n ℂ}
theorem eq_zero_of_imaginary_smul_neg : 2 * I * (2 * I) = -4 ∧ -2 * I * (-2 * I) = -4 := by have := I_mul_I; grind
theorem ad_injective_1 {R : Type} [Field R] [CharZero R] : Function.Injective (ad D.L R) :=
  (injective_iff_map_eq_zero (matrix_to_derivation_polynomial D.L R)).2 fun _ => eq_zero_of_ad_eq_zero D.mem
theorem ad_mul_vec_self_1 {R : Type} [Field R] [CharZero R] (x : complex_coordinate_condition D.n R) : ad D.L R x *ᵥ x = 0 :=
  eq_zero_of_ad_eq_zero D.mem (by rw [ad_mul_vec_eq_commutator, sub_self])
theorem quadratic_projection_adjoint (a : complex_coordinate_condition D.n ℂ) : (map_mod_principal (ad D.L ℂ a))ᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * matrix_condition_quadratic_update (ad D.L ℂ a) := by
  have t : (ad D.L ℂ a)ᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * -ad D.L ℂ a := by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left (ad_skew_adjoint_1 a)
  rw [show (map_mod_principal (ad D.L ℂ a))ᵀ = map_mod_principal (ad D.L ℂ a)ᵀ by simp only [map_mod_principal, transpose_smul, transpose_sub, transpose_pow], map_mod_intertwine t,
    map_mod_principal, matrix_condition_quadratic_update, neg_sq]
  congr 1
  module

theorem adjoint_sub_eq_smul_imaginary_unit (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h1 : map_mod_principal (ad D.L ℂ a) * map_mod_principal (ad D.L ℂ b) = map_mod_principal (ad D.L ℂ a))
    (h2 : map_mod_principal (ad D.L ℂ b) * map_mod_principal (ad D.L ℂ a) = map_mod_principal (ad D.L ℂ b)) : ad D.L ℂ b *ᵥ (b - a) = I • (b - a) := by
  have t : ∀ {a b}, map_mod_principal (ad D.L ℂ a) * map_mod_principal (ad D.L ℂ b) = map_mod_principal (ad D.L ℂ a) → matrix_condition_quadratic_update (ad D.L ℂ b) * matrix_condition_quadratic_update (ad D.L ℂ a) = matrix_condition_quadratic_update (ad D.L ℂ a) :=
    fun h => matrix_mul_left_cancel_of_det_ne_zero (killing_det_ne_zero D.mem) (by rw [← mul_assoc, ← quadratic_projection_adjoint, mul_assoc, ← quadratic_projection_adjoint, ← mul_assoc, ← transpose_mul, h])
  have := I_mul_I
  refine sub_eq_zero.1 (forbidden_eigenvalue_forces_zero hb (ad_injective_1 ?_) eq_zero_of_imaginary_smul_neg.1)
  have e := finite_bound_of_embedding_weights h1 h2 (t h1) (t h2) (negative_imaginary_eigenprojection (map_mod_principal_mul hb)).2 (positive_imaginary_eigenprojection (padic_matrix_map_mul hb)) (principal_map_idempotent hb)
    (C := ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a))) (by
      rw [ad_eq_structure_matrix (_ - _), map_sub, map_smul, ← ad_eq_structure_matrix (_ *ᵥ _), ad_mul_vec_eq_commutator, ad_eq_structure_matrix (_ - _), map_sub, ← ad_eq_structure_matrix, ← ad_eq_structure_matrix]
      have complex_linear_part_basis := quadratic_sub_le (ad D.L ℂ a)
      have antilinear_part_eq := quadratic_sub_le (ad D.L ℂ b)
      generalize matrix_condition_quadratic_update (ad D.L ℂ a) - map_mod_principal (ad D.L ℂ a) = S at *
      generalize matrix_condition_quadratic_update (ad D.L ℂ b) - map_mod_principal (ad D.L ℂ b) = T at *
      rw [← complex_linear_part_basis, ← antilinear_part_eq]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul]
      match_scalars <;> grind)
  rw [ad_mul_vec_eq_commutator, ad_eq_structure_matrix (_ • _), map_smul, ← ad_eq_structure_matrix]
  generalize ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a)) = C at *
  rw [← quadratic_sub_le (ad D.L ℂ b), smul_mul_assoc, mul_smul_comm, ← smul_sub, e]
  module

theorem ad_commutes_reduction (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : map_mod_principal (ad D.L ℂ b) *ᵥ a = 0) :
    map_mod_principal (ad D.L ℂ b) * ad D.L ℂ a * map_mod_principal (ad D.L ℂ b) = map_mod_principal (ad D.L ℂ b) * ad D.L ℂ a := by
  rw [map_mod_principal, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec] at h
  have e := congrArg (matrix_to_derivation_polynomial D.L ℂ) h
  rw [map_smul, ← ad_eq_structure_matrix, ← ad_eq_structure_matrix, ad_mul_vec_eq_commutator b (_ *ᵥ _)] at e
  have k := map_coefficients_of_algebra_compatibility hb (X := map_mod_principal (ad D.L ℂ b) * ad D.L ℂ (ad D.L ℂ b *ᵥ a)) (by
    rw [mul_assoc, eq_sub_of_add_eq' (add_eq_of_eq_sub e), mul_sub, ← mul_assoc, map_mod_principal_mul hb, smul_mul_assoc, mul_smul_comm]
    module) eq_zero_of_imaginary_smul_neg.2
  rw [ad_mul_vec_eq_commutator, mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, map_mod_principal_mul hb, smul_mul_assoc] at k
  exact (negative_imaginary_eigenprojection k.symm).1

theorem ad_mul_projection_eq_zero (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : map_mod_principal (ad D.L ℂ b) *ᵥ a = a) : ad D.L ℂ a * map_mod_principal (ad D.L ℂ b) = 0 := by
  have e := congrArg (matrix_to_derivation_polynomial D.L ℂ) (eigenvalue_neg_i_of_fixed_vector hb h)
  rw [map_smul, ← ad_eq_structure_matrix, ← ad_eq_structure_matrix, ad_mul_vec_eq_commutator] at e
  refine exists_endomorphism_of_transcendence_basis fun _ v => congrArg _ ((forbidden_eigenvalue_forces_zero hb ?_ eq_zero_of_imaginary_smul_neg.2).trans (zero_mulVec v).symm)
  rw [mulVec_mulVec, ← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, ← map_mod_intertwine rfl, map_mod_principal_mul hb, smul_mul_assoc,
    mul_smul_comm, add_mulVec, smul_mulVec]
  module

theorem ad_of_real (y : complex_coordinate_condition D.n ℝ) : D.complex_structure_intertwine y = (ad D.L ℝ y).map ofReal := by
  ext p q
  simp only [complex_structure_intertwine, block_mem_lie_algebra_iff, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast]
theorem mem_homogeneous_system_iff {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h
theorem mem_of_coordinate_extension {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) : ad D.L ℂ (block_mem_lie_algebra_iff y) ^ 3 = -ad D.L ℂ (block_mem_lie_algebra_iff y) := by
  have := congrArg ofRealHom.mapMatrix (mem_homogeneous_system_iff h).1
  rw [map_pow, map_neg] at this
  exact (congrArg (fun A => A ^ 3 = -A) (ad_of_real y)).mpr this

section
variable {R : Type} [CommRing R] {g g' : transform_compatible D.n R}
theorem identity_product_field_automorphism : ProductFieldAutomorphism D (1 : transform_compatible D.n R) := ⟨by simp, fun x => by simp⟩
theorem matrix_condition_mul_1 (h : ProductFieldAutomorphism D g) (k : ProductFieldAutomorphism D g') : ProductFieldAutomorphism D (g * g') := ⟨by rw [det_mul]; exact h.1.mul k.1, fun x => by
  rw [mul_assoc, k.2, ← mul_assoc, h.2, mulVec_mulVec, mul_assoc]⟩
theorem product_automorphism_inv (h : ProductFieldAutomorphism D g) (i : g * g' = 1) : ProductFieldAutomorphism D g' := ⟨isUnit_det_of_left_inverse i, fun x => by
  have := h.2 (g' *ᵥ x)
  rw [mulVec_mulVec, i, one_mulVec] at this
  rw [← mul_one (g' * _), ← i, ← mul_assoc, mul_assoc g', ← this, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]⟩
theorem automorphism_preserves_form (h : ProductFieldAutomorphism D g) : gᵀ * scaled_mul_mem_filtration D.L R * g = scaled_mul_mem_filtration D.L R := exists_endomorphism_of_transcendence_basis fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, ← mul_one (_ * ad _ _ (g *ᵥ v)),
    ← mul_nonsing_inv g h.1, ← mul_assoc, mul_assoc _ _ g, ← h.2, ← mul_assoc, ← h.2, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, nonsing_inv_mul g h.1, one_mul]
end

theorem real_pair_one {x : complex_coordinate_condition D.n ℝ} (h : x ∈ D.X) : real_pair_transform_condition D 1 x x := ⟨h, by simp⟩

theorem real_pair_transform_of_vanishing {y₀ y₁ : complex_coordinate_condition D.n ℝ} (h₀ : y₀ ∈ D.X) (h₁ : y₁ ∈ D.X) {k : transform_compatible D.n ℂ} (u : ProductFieldAutomorphism D k)
    (d : (D.pm y₁ * k * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)).det ≠ 0) (e : D.pm y₁ *ᵥ k *ᵥ block_mem_lie_algebra_iff y₀ = 0) :
    real_pair_transform_condition D k y₀ y₁ := by
  have f : D.pm y₁ * _ * D.pm y₁ = D.pm y₁ * _ := ad_commutes_reduction (mem_of_coordinate_extension h₁) e
  have q : _ = k * D.pm y₀ := map_mod_intertwine (u.2 (block_mem_lie_algebra_iff y₀)).symm
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := principal_map_idempotent (mem_of_coordinate_extension h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := principal_map_idempotent (mem_of_coordinate_extension h₁)
  have g1 : D.pm y₁ * map_mod_principal (ad D.L ℂ (k *ᵥ block_mem_lie_algebra_iff y₀)) * D.pm y₁ = D.pm y₁ * map_mod_principal (ad D.L ℂ (k *ᵥ block_mem_lie_algebra_iff y₀)) := by
    generalize ad D.L ℂ (k *ᵥ block_mem_lie_algebra_iff y₀) = A at *
    have : D.pm y₁ * (A * A) * D.pm y₁ = D.pm y₁ * (A * A) := by
      linear_combination (norm := noncomm_ring) D.pm y₁ * A * f + f * A - f * A * D.pm y₁
    simp only [map_mod_principal, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, pow_two, f, this]
  have i := mul_nonsing_inv k u.1
  suffices map_mod_principal (ad D.L ℂ (k *ᵥ block_mem_lie_algebra_iff y₀)) * D.pm y₁ = map_mod_principal (ad D.L ℂ (k *ᵥ block_mem_lie_algebra_iff y₀)) ∧
      D.pm y₁ * map_mod_principal (ad D.L ℂ (k *ᵥ block_mem_lie_algebra_iff y₀)) = D.pm y₁ from ⟨h₁, projection_fixes_eigenvector (adjoint_sub_eq_smul_imaginary_unit (mem_of_coordinate_extension h₁) this.1 this.2)⟩
  generalize map_mod_principal (ad D.L ℂ (k *ᵥ block_mem_lie_algebra_iff y₀)) = Q at *
  generalize D.pm y₀ = P₀ at *
  generalize D.pm y₁ = P₁ at *
  generalize k⁻¹ = k' at *
  have q' : Q = k * P₀ * k' := by rw [← q, mul_assoc, i, mul_one]
  have r : P₀ * k' * P₁ = P₀ * k' := matrix_mul_left_cancel_of_det_ne_zero d (by
    linear_combination (norm := noncomm_ring) g1 - P₁ * q' * (P₁ - 1) + (P₁ * k - (1 - P₁)) * s₀ * k' * (P₁ - 1))
  have r' : Q * P₁ = Q := by rw [q', mul_assoc k, mul_assoc k, r]
  refine ⟨r', mul_right_cancel_of_regular d ?_⟩
  linear_combination (norm := noncomm_ring) P₁ * r' * (k * P₀ - (1 - P₀)) + P₁ * q * P₀ + P₁ * k * s₀
    - s₁ * (k * P₀ - (1 - P₀))

end finite_scale_index.N.AnalyticDerivatives
