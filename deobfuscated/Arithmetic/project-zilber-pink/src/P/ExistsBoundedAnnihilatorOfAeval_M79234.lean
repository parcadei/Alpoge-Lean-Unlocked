import P.ZeroFreePolydiscIffRingBifiltration_M62294
import P.MatrixBoundsOfEntrywiseApprox_M70457

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A Filter Topology
open NormedSpace (exp)
open W (BoundedCentralizerWitness)
open analytic_on_complex_ball (differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators smooth_continuity_condition_2)
open analytic_on_complex_ball.P (exists_computable_bound E exists_bounded_polynomial_coefficients)
open N (ProductFieldAutomorphism real_pair_transform_condition)

section
variable {R : Type} [Field R] {a b : ℕ} {φ : Matrix (Fin a) (Fin b) R} {A : transform_compatible a R} {B : transform_compatible b R}
def intertwiner_subalgebra (φ : Matrix (Fin a) (Fin b) R) : Subalgebra R (transform_compatible a R × transform_compatible b R) where
  carrier := {p | p.1 * φ = φ * p.2}
  mul_mem' {p q} h k := show p.1 * q.1 * φ = φ * (p.2 * q.2) by
    rw [Matrix.mul_assoc, show q.1 * φ = _ from k, ← Matrix.mul_assoc, show p.1 * φ = _ from h, Matrix.mul_assoc]
  add_mem' {p q} h k := show (p.1 + q.1) * φ = φ * (p.2 + q.2) by
    rw [Matrix.add_mul, Matrix.mul_add, show q.1 * φ = _ from k, show p.1 * φ = _ from h]
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]
theorem inverse_intertwines_1 (h : A * φ = φ * B) (p : IsUnit A.det) (q : IsUnit B.det) : A⁻¹ * φ = φ * B⁻¹ := by
  rw [← nonsing_inv_mul_cancel_left A (φ * B⁻¹) p, ← Matrix.mul_assoc A, h, mul_nonsing_inv_cancel_right _ _ q]
theorem intertwines_one : (1 : transform_compatible a R) * φ = φ * (1 : transform_compatible b R) := (intertwiner_subalgebra φ).one_mem
theorem intertwine_smul (c : R) (h : A * φ = φ * B) : (c • A) * φ = φ * (c • B) := by rw [Matrix.smul_mul, h, Matrix.mul_smul]
theorem intertwine_mul {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A * A') * φ = φ * (B * B') :=
  (intertwiner_subalgebra φ).mul_mem (x := (A, B)) (y := (A', B')) h k
theorem intertwines_add {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A + A') * φ = φ * (B + B') := by
  rw [Matrix.add_mul, h, k, Matrix.mul_add]
theorem intertwining_sub {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A - A') * φ = φ * (B - B') := by
  rw [Matrix.sub_mul, h, k, Matrix.mul_sub]
theorem intertwine_sq (h : A * φ = φ * B) : A ^ 2 * φ = φ * B ^ 2 := by rw [sq, sq]; exact intertwine_mul h h
theorem intertwine_mul_vec (h : A * φ = φ * B) (v : complex_coordinate_condition b R) : A *ᵥ φ *ᵥ v = φ *ᵥ B *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem eq_zero_of_orthogonal_brackets [CharZero R] {D : IsHypersurfacePresentation} (l : complex_coordinate_condition D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : complex_coordinate_condition D.n R) : l x = 0 := by
  obtain ⟨w, hw⟩ := (vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := R) D.mem).isUnit))
    fun i => l (Pi.single i 1)
  have e : ∀ v, l v = w ⬝ᵥ scaled_mul_mem_filtration D.L R *ᵥ v := fun v => by
    rw [dotProduct_mulVec, show w ᵥ* _ = _ from hw, pi_eq_sum_univ' v, map_sum, ← pi_eq_sum_univ' v]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [e, eq_zero_of_ad_eq_zero D.mem (x := w) (mulVec_injective (funext fun u => ?_)), zero_dotProduct]
  rw [ad_mul_vec_eq_neg_swap, zero_mulVec, neg_eq_zero]
  refine eq_zero_of_vecMul_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun v => ?_)
  rw [← dotProduct_mulVec, ad_skew_adjoint, ← e, h, neg_zero]
end
open scoped Matrix.Norms.Operator in
theorem exp_pair_mem {a b : ℕ} {A : transform_compatible a ℝ} {B : transform_compatible b ℝ} (S : Subalgebra ℝ (transform_compatible a ℝ × transform_compatible b ℝ)) (h : (A, B) ∈ S) : (exp A, exp B) ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).prodMk
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)).tendsto_sum_nat (.of_forall fun _ => sum_mem fun k _ =>
      S.smul_mem (pow_mem h k) _)
theorem weighted_monomial_mem {n : ℕ} (Z : complex_coordinate_condition n ℂ) : ∃ u v, Z = block_mem_lie_algebra_iff u + I • block_mem_lie_algebra_iff v :=
  ⟨fun j => (Z j).re, fun j => (Z j).im, funext fun j => (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _))⟩
def Isr_100 {n : ℕ} (G : ℝ → transform_compatible n ℂ) (A : transform_compatible n ℂ) : Prop := G 0 = 1 ∧ (∀ s t, G (s + t) = G s * G t) ∧
  ∀ l : transform_compatible n ℂ →ₗ[ℝ] ℂ, HasDerivAt (fun t => l (G t)) (l A) 0
theorem has_deriv_at_det_one {n : ℕ} {M : ℝ → transform_compatible n ℂ} {A : transform_compatible n ℂ} (z : M 0 = 1) (h : ∀ i j, HasDerivAt (M · i j) (A i j) 0) :
    HasDerivAt (fun t => (M t).det) A.trace 0 := by
  simp only [det_apply']
  convert HasDerivAt.fun_sum fun (σ : Equiv.Perm (Fin n)) _ => (HasDerivAt.fun_finsetProd (u := Finset.univ)
    fun i _ => h (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  rw [Finset.sum_eq_single 1 (fun σ _ s => ?_) (by simp)]
  · simp [z, trace]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ?_ _)
  obtain ⟨j, m, k⟩ := Finset.exists_mem_ne (Equiv.Perm.one_lt_card_support_of_ne_one s) i
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨k, Finset.mem_univ j⟩) (by rw [z, one_apply_ne (Equiv.Perm.mem_support.1 m)])
theorem has_deriv_at_compressed_det {n : ℕ} {G : ℝ → transform_compatible n ℂ} {A P M : transform_compatible n ℂ} (d : Isr_100 G A) (e : P * M * P = P) :
    HasDerivAt (fun t => (exists_computable_bound P (G t * M)).det) (P * (A * M) * P).trace 0 :=
  has_deriv_at_det_one (by rw [d.1, one_mul, analytic_on_complex_ball.P.compression_eq_one e]) fun i j => (d.2.2 ((entryLinearMap ℝ ℂ i j).comp
    ((LinearMap.mulRight ℝ P).comp ((LinearMap.mulLeft ℝ P).comp (LinearMap.mulRight ℝ M))))).add_const _
theorem algebraic_relation_of_cofinite_specializations {ψ : ℝ → ℂ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ χ : ℝ → ℂ, HasDerivAt χ 0 0 ∧ ∀ s, ψ (s + t) = χ s * ψ t) : ψ 1 = ψ 0 := by
  have d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 t := fun t m => by
    obtain ⟨χ, p, q⟩ := h t m
    rw [← sub_self t] at p
    convert (p.comp_sub_const t t).mul_const (ψ t) using 1
    exacts [funext fun s => by rw [← q, sub_add_cancel], (zero_mul _).symm]
  exact constant_of_has_deriv_right_zero (fun t m => (d t m).continuousAt.continuousWithinAt)
    (fun t m => (d t (Set.Ico_subset_Icc_self m)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
open scoped Matrix.Norms.Operator in
theorem relative_derivation_exp_real_matrix {n : ℕ} (A : transform_compatible n ℝ) : Isr_100 (fun t => (exp (t • A)).map ofReal) (A.map ofReal) :=
  ⟨by simp, fun s t => by
    dsimp only
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)]
    exact Matrix.map_mul (f := ofRealHom), fun l => analytic_matrix_data.MatrixNorms.derivation_eq_on_transcendence_basis A (l.comp ofRealAm.toLinearMap.mapMatrix)⟩

variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : complex_coordinate_condition D.n ℝ} {q : ℝ} {x y : complex_coordinate_condition H.n ℝ}
theorem inverse_pairing_derivative {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) {G : ℝ → transform_compatible D.n ℂ} {Z : complex_coordinate_condition D.n ℂ} (d : Isr_100 G (ad D.L ℂ Z)) :
    HasDerivAt (fun t => D.automorphy_factor_pow_ne_zero_and_continuous (G t) y) (-(I / 2) * (block_mem_lie_algebra_iff D.y₀ ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ (E D y)⁻¹ *ᵥ Z)) 0 := by
  obtain ⟨a, -, e⟩ := analytic_on_complex_ball.P.exists_chart_for_parameter_fiber hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 hy
  simp only [analytic_on_complex_ball.P.automorphy_factor_eq_det]
  convert has_deriv_at_compressed_det d (by rw [e, analytic_on_complex_ball.P.projection_projection_eq_inter exists_bounded_polynomial_coefficients]) using 1
  have k := a.2 ((E D y)⁻¹ *ᵥ Z)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at k
  rw [← k, trace_mul_comm, ← mul_assoc, ← mul_assoc, analytic_on_complex_ball.P.projection_projection_eq_inter exists_bounded_polynomial_coefficients, e, dot_killing_mul_vec_eq_trace_2]
  generalize (E D y)⁻¹ *ᵥ Z = W
  have t : (D.complex_structure_intertwine D.y₀ ^ 2 * ad D.L ℂ W).trace = 0 := by
    have := congrArg (fun M => ((scaled_mul_mem_filtration D.L ℂ)⁻¹ * M).trace) (show (D.complex_structure_intertwine D.y₀ ^ 2 * ad D.L ℂ W)ᵀ * scaled_mul_mem_filtration D.L ℂ =
      -(scaled_mul_mem_filtration D.L ℂ * (ad D.L ℂ W * D.complex_structure_intertwine D.y₀ ^ 2)) by
        simp only [IsHypersurfacePresentation.complex_structure_intertwine, sq, transpose_mul, mul_assoc, transpose_ad_mul_eq_neg_mul_ad, analytic_on_complex_ball.P.mul_assoc_of_mul_eq (transpose_ad_mul_eq_neg_mul_ad _), mul_neg, neg_mul, neg_neg])
    simp only [mul_neg, trace_neg, nonsing_inv_mul_cancel_left _ _ analytic_on_complex_ball.P.det_is_unit_1] at this
    rw [trace_mul_comm, mul_nonsing_inv_cancel_right _ _ analytic_on_complex_ball.P.det_is_unit_1, trace_transpose, trace_mul_comm (ad _ _ _)] at this
    linear_combination this / 2
  simp only [IsHypersurfacePresentation.exi_101, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, t, smul_eq_mul]
  rw [IsHypersurfacePresentation.complex_structure_intertwine]; ring

structure AffineLieEmbedding (H D : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : complex_coordinate_condition D.n ℝ) (q : ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
  inj : Function.Injective φ.mulVec
  scaled_mul_mem_filtration : φᵀ * scaled_mul_mem_filtration D.L ℝ * φ = q • scaled_mul_mem_filtration H.L ℝ
theorem of_real_matrix_mul_1 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
namespace AffineLieEmbedding
variable (h : AffineLieEmbedding H D φ z q)
include h
theorem local_parameter (x : complex_coordinate_condition H.n ℝ) : ad D.L ℝ (φ *ᵥ x) *ᵥ z = 0 := by rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, zero_mulVec, neg_zero]
theorem affine_ad_intertwines (y : complex_coordinate_condition H.n ℝ) : ad D.L ℝ (φ *ᵥ y + z) * φ = φ * ad H.L ℝ y := by rw [ad_add_3, Matrix.add_mul, h.hom, h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, add_zero]
theorem adjoint_embedding_intertwines (Z : complex_coordinate_condition H.n ℂ) : ad D.L ℂ (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * ad H.L ℂ Z ∧
    ad D.L ℂ (φ.map ofReal *ᵥ Z) *ᵥ block_mem_lie_algebra_iff z = 0 := by
  obtain ⟨u, v, rfl⟩ := weighted_monomial_mem Z
  have r : ∀ x, ad D.L ℂ (block_mem_lie_algebra_iff (φ *ᵥ x)) * φ.map ofReal = φ.map ofReal * ad H.L ℂ (block_mem_lie_algebra_iff x) ∧ ad D.L ℂ (block_mem_lie_algebra_iff (φ *ᵥ x)) *ᵥ block_mem_lie_algebra_iff z = 0 :=
    fun x => ⟨by rw [ad_complexification, ad_complexification, ← of_real_matrix_mul_1, ← of_real_matrix_mul_1, h.hom], by rw [ad_complexification, ← complexify_mul_vec_1, h.local_parameter, block_coordinates_eq_real, map_zero]⟩
  rw [mulVec_add, mulVec_smul, ad_add_3, ad_add_3, ad_smul_of_comm_ring, ad_smul_of_comm_ring, ← complexify_mul_vec_1, ← complexify_mul_vec_1, add_mulVec, smul_mulVec, (r _).2, (r _).2]
  exact ⟨intertwines_add (r u).1 (intertwine_smul I (r v).1), by simp⟩
theorem complex_structure_intertwine (y : complex_coordinate_condition H.n ℝ) : D.complex_structure_intertwine (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.complex_structure_intertwine y := by
  rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ad_complexification, ← of_real_matrix_mul_1, ← of_real_matrix_mul_1, h.affine_ad_intertwines]
theorem translated_matrix_annihilates_vector (y : complex_coordinate_condition H.n ℝ) : D.complex_structure_intertwine (φ *ᵥ y + z) *ᵥ block_mem_lie_algebra_iff z = (0 : ℂ) • block_mem_lie_algebra_iff z := by
  rw [complex_structure_intertwines_adjoint, ad_add_3, add_mulVec, h.local_parameter, ad_mul_vec_self_1, add_zero, block_coordinates_eq_real, map_zero, zero_smul]
theorem pm (y : complex_coordinate_condition H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  intertwine_smul _ (intertwining_sub (intertwine_smul I (h.complex_structure_intertwine y)) (intertwine_sq (h.complex_structure_intertwine y)))
theorem exi_101 (y : complex_coordinate_condition H.n ℝ) : D.exi_101 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.exi_101 y := by
  rw [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.exi_101, ← neg_smul, ← neg_smul]
  exact intertwine_smul _ (intertwines_add (intertwine_smul I (h.complex_structure_intertwine y)) (intertwine_sq (h.complex_structure_intertwine y)))
theorem e2 (Z : complex_coordinate_condition H.n ℂ) : D.e2 (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * H.e2 Z :=
  intertwines_add (intertwines_add intertwines_one (h.adjoint_embedding_intertwines Z).1) (intertwine_smul _ (intertwine_sq (h.adjoint_embedding_intertwines Z).1))
omit h in
theorem complexify_affine_map (y : complex_coordinate_condition H.n ℝ) : block_mem_lie_algebra_iff (φ *ᵥ y + z) = φ.map ofReal *ᵥ block_mem_lie_algebra_iff y + block_mem_lie_algebra_iff z := by rw [← complexify_mul_vec_1, block_coordinates_eq_real, map_add]; rfl
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := inverse_intertwines_1 (intertwines_add (intertwine_mul (h.pm x) (h.pm y)) (intertwine_mul (intertwining_sub intertwines_one (h.pm x)) (intertwining_sub intertwines_one (h.pm y))))
    (((hypersurface_analytic_matrix_condition D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((hypersurface_analytic_matrix_condition H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [IsHypersurfacePresentation.co, IsHypersurfacePresentation.co, complexify_affine_map, mulVec_add, (matrix_eigenvector_identity (h.translated_matrix_annihilates_vector x)).1, intertwine_mul_vec (h.pm x), mulVec_smul, ← intertwine_mul_vec k]
  simp
theorem injective_of_comp_etale : Function.Injective (φ.map ofReal).mulVec := (injective_iff_map_eq_zero (φ.map ofReal).mulVecLin).2 fun Z e => by
  have p : ∀ f : ℂ →ₗ[ℝ] ℝ, (fun i => f (Z i)) = 0 := fun f => h.inj (funext fun i => by
    simpa [mulVec, dotProduct, ← real_smul] using congrArg f (congrFun e i))
  exact funext fun i => Complex.ext (congrFun (p reLm) i) (congrFun (p imLm) i)
theorem trdeg_of_independent_coordinate_polynomials {g : transform_compatible D.n ℂ} {g' : transform_compatible H.n ℂ} (e : g * φ.map ofReal = φ.map ofReal * g') (f : g *ᵥ block_mem_lie_algebra_iff z = block_mem_lie_algebra_iff z) (hy : y ∈ H.X) :
    real_pair_transform_condition D g (φ *ᵥ x + z) (φ *ᵥ y + z) ↔ real_pair_transform_condition H g' x y := by
  rw [real_pair_transform_condition, real_pair_transform_condition, complexify_affine_map, complexify_affine_map, mulVec_add, f, add_sub_add_right_eq_sub, intertwine_mul_vec e, ← mulVec_sub, intertwine_mul_vec (h.exi_101 y), h.injective_of_comp_etale.eq_iff,
    and_iff_right hy, and_iff_right (h.mem y hy)]
theorem complex_killing_pairing_formula (y : complex_coordinate_condition H.n ℝ) (Z : complex_coordinate_condition H.n ℂ) : block_mem_lie_algebra_iff (φ *ᵥ y + z) ⬝ᵥ finite_scale_index.scaled_mul_mem_filtration D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = q * (block_mem_lie_algebra_iff y ⬝ᵥ finite_scale_index.scaled_mul_mem_filtration H.L ℂ *ᵥ Z) := by
  have k : block_mem_lie_algebra_iff z ⬝ᵥ finite_scale_index.scaled_mul_mem_filtration D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = 0 :=
    eq_zero_of_orthogonal_brackets ((dotProductBilin ℂ ℂ (block_mem_lie_algebra_iff z)).comp ((finite_scale_index.scaled_mul_mem_filtration D.L ℂ).mulVecLin.comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change block_mem_lie_algebra_iff z ⬝ᵥ _ *ᵥ _ *ᵥ _ = 0
      rw [← intertwine_mul_vec (h.adjoint_embedding_intertwines u).1, ← neg_eq_zero, ← ad_skew_adjoint, (h.adjoint_embedding_intertwines u).2, zero_dotProduct]) Z
  rw [complexify_affine_map, add_dotProduct, k, add_zero, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, complex_filtration_equals_real_image, complex_filtration_equals_real_image,
    ← transpose_map, ← of_real_matrix_mul_1, ← of_real_matrix_mul_1, h.scaled_mul_mem_filtration, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
  congr 2
  exact Matrix.ext fun _ _ => ofReal_mul _ _
theorem integral_of_derivation_valuation_bounds (k : zilber_pink_height_conjecture) {f : complex_coordinate_condition D.n ℝ → ℂ} (a : D.DifferentiablePointGerm f) : H.DifferentiablePointGerm fun y => f (φ *ᵥ y + z) := by
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ exists_bounded_polynomial_coefficients)).1 f).1 a
  exact ⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co exists_bounded_polynomial_coefficients hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co exists_bounded_polynomial_coefficients hx))⟩
theorem affine_pullback_mem (k : zilber_pink_height_conjecture) {f : complex_coordinate_condition D.n ℝ → ℂ} (a : f ∈ D.affine_pullback_mem) : (fun y => f (φ *ᵥ y + z)) ∈ H.affine_pullback_mem := by
  obtain ⟨a, C, c, b⟩ := a
  refine ⟨h.integral_of_derivation_valuation_bounds k a, |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem norm_leading_coeff_mul_le : AffineLieEmbedding H (analytic_on_complex_ball.P.norm_leading_coeff_mul_le (h.mem _ exists_bounded_polynomial_coefficients)) φ z q := ⟨h.hom, h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, fun y hy => (analytic_on_complex_ball.P.rebase_carrier _).ge (h.mem y hy), h.inj, h.scaled_mul_mem_filtration⟩

variable (cn : smooth_continuity_condition_2) (bs : D.y₀ = φ *ᵥ H.y₀ + z) {a b : ℕ} (norm_bound_operator_action : b * q = a)
include cn bs norm_bound_operator_action
theorem exists_integral_curve_on_compact {G : ℝ → transform_compatible D.n ℂ} {G' : ℝ → transform_compatible H.n ℂ} {Z : complex_coordinate_condition H.n ℂ} (d : Isr_100 G (ad D.L ℂ (φ.map ofReal *ᵥ Z))) (d' : Isr_100 G' (ad H.L ℂ Z))
    (hx : x ∈ H.X) (t : ∀ t ∈ Set.Icc (0 : ℝ) 1, ProductFieldAutomorphism D (G t) ∧ ProductFieldAutomorphism H (G' t) ∧ ∃ y, real_pair_transform_condition H (G' t) x y ∧
      real_pair_transform_condition D (G t) (φ *ᵥ x + z) (φ *ᵥ y + z)) : D.automorphy_factor_pow_ne_zero_and_continuous (G 1) (φ *ᵥ x + z) ^ b = H.automorphy_factor_pow_ne_zero_and_continuous (G' 1) x ^ a := by
  have := algebraic_relation_of_cofinite_specializations (ψ := fun t => D.automorphy_factor_pow_ne_zero_and_continuous (G t) (φ *ᵥ x + z) ^ b / H.automorphy_factor_pow_ne_zero_and_continuous (G' t) x ^ a) fun s m => by
    obtain ⟨p, p', y, r', r⟩ := t s m
    refine ⟨fun t => D.automorphy_factor_pow_ne_zero_and_continuous (G t) (φ *ᵥ y + z) ^ b / H.automorphy_factor_pow_ne_zero_and_continuous (G' t) y ^ a, ?_, fun u => by
      rw [d.2.1, d'.2.1, ((cn D).1 _ p _ (h.mem x hx) _ r).2.1, ((cn H).1 _ p' _ hx _ r').2.1, mul_pow, mul_pow, mul_div_mul_comm]⟩
    have e := analytic_on_complex_ball.P.automorphy_factor_one cn r'.1
    convert ((inverse_pairing_derivative r.1 d).fun_pow b).fun_div ((inverse_pairing_derivative r'.1 d').fun_pow a) (by simp [d'.1, e]) using 1
    have k : E D (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * E H y := by rw [E, bs, h.co exists_bounded_polynomial_coefficients r'.1]; exact h.e2 _
    rw [intertwine_mul_vec (inverse_intertwines_1 k (analytic_on_complex_ball.P.exists_chart_for_parameter_fiber hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 r.1).1.1 (analytic_on_complex_ball.P.exists_chart_for_parameter_fiber hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 r'.1).1.1), bs, h.complex_killing_pairing_formula, d.1, d'.1, e,
      analytic_on_complex_ball.P.automorphy_factor_one cn r.1, show (a : ℂ) = b * q by exact_mod_cast norm_bound_operator_action.symm]
    ring
  obtain ⟨-, p', y, r', -⟩ := t 1 ⟨zero_le_one, le_rfl⟩
  simp only [d.1, d'.1, analytic_on_complex_ball.P.automorphy_factor_one cn hx, analytic_on_complex_ball.P.automorphy_factor_one cn (h.mem x hx), one_pow, div_one] at this
  exact (div_eq_one_iff_eq (pow_ne_zero _ ((cn H).1 _ p' _ hx _ r').1)).1 this
end AffineLieEmbedding
end finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
