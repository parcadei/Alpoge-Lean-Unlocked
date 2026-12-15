import P.CompatibleLevelOperators_M07053
import P.ExistsOrthonormalBasisOfPosDef_M56236
import P.TangentMinorCrossIdentity_M02029
import P.IsTranscendenceBasisSumElim_M13032

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.LT.A.is_polynomial_map
open Matrix finite_scale_index.L Module Real
open finite_scale_index.W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation matrix_sequence_congruence)
open NormedSpace (exp)
variable {n m : ℕ} {L : IntegralLieBracket n} {y : complex_coordinate_condition n ℝ} {r : complex_coordinate_condition n ℝ →ₗ[ℝ] transform_compatible m ℝ} {j E P Q T : transform_compatible m ℝ} {a f : transform_compatible m ℚ}

theorem exp_intertwines_commutator {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (δ : 𝔸) {φ : ℝ → 𝔸}
    (h : ∀ t, HasDerivAt φ (δ * φ t) t) : exp (-δ) * φ 1 = φ 0 := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • -δ) * φ t) 0 t := fun t =>
    ((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).congr_deriv (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
section
open scoped Matrix.Norms.Operator
theorem exp_neg_quarter_turn (h : j * (j * E) = -E) : exp (-((π / 2) • j)) * (j * E) = E := by
  have := exp_intertwines_commutator ((π / 2) • j) (φ := fun t => cos (π / 2 * t) • E + sin (π / 2 * t) • (j * E)) fun t =>
    ((((hasDerivAt_id' t).const_mul (π / 2)).cos.smul_const E).fun_add
      (((hasDerivAt_id' t).const_mul (π / 2)).sin.smul_const (j * E))).congr_deriv (by
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, h]; module)
  simp only [mul_one, mul_zero, cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, zero_smul, one_smul, zero_add, add_zero] at this
  exact this
theorem exp_conjugation_intertwines (h : y ∈ homogeneous_system_of_integral_extension L) (e : ∀ x, j * r x - r x * j = (2 : ℝ) • r (ad L ℝ y *ᵥ x)) (x : complex_coordinate_condition n ℝ) :
    exp (-((π / 2) • j)) * r (affine_map_intertwines L y *ᵥ x) * exp ((π / 2) • j) = r x := by
  have c : ad L ℝ y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ x = -(ad L ℝ y *ᵥ x) := adjoint_condition_iff.1 (adjoint_mul_vec_condition h x)
  have := has_deriv_at_deformation ((π / 2) • j) (φ := fun t => r x + r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) - cos (π * t) • r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) +
    sin (π * t) • r (ad L ℝ y *ᵥ x)) fun t => (((((hasDerivAt_id' t).const_mul π).cos.smul_const _).const_sub _).fun_add
      (((hasDerivAt_id' t).const_mul π).sin.smul_const _)).congr_deriv (by
      have e2 := e (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x)
      rw [c, map_neg] at e2
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
      linear_combination (norm := module) -((π / 2) • e x) - (π / 2 * (1 - cos (π * t))) • e2 -
        (π / 2 * sin (π * t)) • e (ad L ℝ y *ᵥ x))
  simp only [mul_one, mul_zero, cos_pi, sin_pi, cos_zero, sin_zero, zero_smul, one_smul, add_zero, add_sub_cancel_right, neg_smul,
    sub_neg_eq_add] at this
  rw [affine_map_intertwines, add_mulVec, one_mulVec, two_smul, add_mulVec, sq, ← mulVec_mulVec, map_add, map_add, ← add_assoc]
  exact this
end

theorem adjoin_action_surjective (w : BinaryPolynomial_1.polynomial_valuation_condition_2) (h : y ∈ homogeneous_system_of_integral_extension L) (real_imag_entry_realizations : Function.Injective r) (norm_leading_coeff_mul_le : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {v₀ : complex_coordinate_condition m ℂ} (exists_injective_matrix_extension : ∀ v, ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => ClosedProjectiveEmbedding.complexify_matrix_1 (r x)), A *ᵥ v₀ = v)
    (sp : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => ClosedProjectiveEmbedding.complexify_matrix_1 (r x)), A *ᵥ v₀ = 0 → A = 0) :
    ∃ H : transform_compatible m ℝ, H.PosDef ∧ ∀ x, (r x)ᵀ * H = -(H * r (affine_map_intertwines L y *ᵥ x)) :=
  ClosedProjectiveEmbedding.residue_polynomial_specialization w (K.matrix_reindex_condition L) (affine_map_intertwines L y).mulVecLin (K.coordinate_bilinear_form L) r ad_mul_vec_eq_neg_swap (hom_200 h) (parabolic_lie_automorphism_affine h.1).exists_integral_commutator_expansion scaled_pairing_comm (fun x z u =>
      (ad_skew_adjoint x z u).trans (by rw [ad_mul_vec_eq_neg_swap x, mulVec_neg, dotProduct_neg, neg_neg, scaled_pairing_comm]; rfl)) (fun x z =>
    show x ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ affine_map_intertwines L y *ᵥ z = (affine_map_intertwines L y *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ z by
      rw [mulVec_mulVec, ← transpose_intertwining_identity h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]) (fun x d => by
      have := (fiber_matrix_pos_def h).dotProduct_mulVec_pos d
      rwa [star_trivial, finite_scale_index.L.finite_type_of_open_fiber_point, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec] at this)
    (fun u e => eq_zero_of_ad_eq_zero h (ext_iff_mulVec.2 fun x => (K.ad_mul_vec_eq_zero_symm (K.eq_zero_of_all_row_pairings_zero h fun z => by
      rw [K.weighted_pullback_transpose, K.coordinate_bilinear_form_comm, neg_eq_zero]; exact e x z)).trans (zero_mulVec x).symm)) real_imag_entry_realizations norm_leading_coeff_mul_le exists_injective_matrix_extension sp
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℝ 𝒜] {k : ℕ} (b : Basis (Fin k) ℝ 𝒜) (s : complex_coordinate_condition n ℝ →ₗ[ℝ] 𝒜)
theorem smooth_mollifier_commutator_deriv_bound (M : transform_compatible k ℝ) (v : complex_coordinate_condition k ℝ) : ClosedProjectiveEmbedding.complexify_matrix_1 M *ᵥ block_mem_lie_algebra_iff v = block_mem_lie_algebra_iff (M *ᵥ v) := (complexify_mul_vec_1 M v).symm
theorem map_bilinear_expression (l : Fin k) : block_mem_lie_algebra_iff (b.repr (b l)) = Pi.single l 1 := funext fun i => by
  by_cases e : l = i <;> simp [block_mem_lie_algebra_iff, e, eq_comm]
theorem matrix_ext_mul_vec_basis {M N : Matrix (Fin m) (Fin k) ℝ} (e : ∀ B, M *ᵥ b.repr B = N *ᵥ b.repr B) : M = N :=
  ext_iff_mulVec.2 fun v => (b.equivFun.surjective v).elim fun B g => g ▸ e B
theorem exists_left_mul_matrix_at_one (g : Algebra.adjoin ℝ (Set.range s) = ⊤) (v : complex_coordinate_condition k ℂ) :
    ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => ClosedProjectiveEmbedding.complexify_matrix_1 (Algebra.leftMulMatrix b (s x))), A *ᵥ block_mem_lie_algebra_iff (b.repr 1) = v :=
  ⟨∑ l, v l • ClosedProjectiveEmbedding.complexify_matrix_1 (Algebra.leftMulMatrix b (b l)), sum_mem fun l _ => Subalgebra.smul_mem _ (by
    exact Algebra.adjoin_le (S := ((Algebra.adjoin ℂ (Set.range fun x => ClosedProjectiveEmbedding.complexify_matrix_1 (Algebra.leftMulMatrix b (s x)))).restrictScalars ℝ).comap
      (ClosedProjectiveEmbedding.complexify_matrix_1.comp (Algebra.leftMulMatrix b))) (by rintro _ ⟨x, rfl⟩; exact Algebra.subset_adjoin (R := ℂ) ⟨x, rfl⟩)
      (g.ge (Algebra.mem_top (x := b l)))) _, by
    simp only [sum_mulVec, smul_mulVec, smooth_mollifier_commutator_deriv_bound, Algebra.leftMulMatrix_mulVec_repr, mul_one, map_bilinear_expression]
    exact (pi_eq_sum_univ' v).symm⟩
theorem left_regular_matrix_eq_zero_of_apply_one : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => ClosedProjectiveEmbedding.complexify_matrix_1 (Algebra.leftMulMatrix b (s x))), A *ᵥ block_mem_lie_algebra_iff (b.repr 1) = 0 → A = 0 :=
  fun A g z => ext_of_mulVec_single fun l => by
  obtain ⟨M, u⟩ : ∃ M : transform_compatible k ℝ, ∀ B, M *ᵥ b.repr B = b.repr (B * b l) :=
    ⟨_, LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulRight ℝ (b l))⟩
  have c : Commute (ClosedProjectiveEmbedding.complexify_matrix_1 M) A := Algebra.commute_of_mem_adjoin_of_forall_mem_commute g (by
    rintro _ ⟨x, rfl⟩
    exact Commute.map (matrix_ext_mul_vec_basis b fun B => by simp only [← mulVec_mulVec, u, Algebra.leftMulMatrix_mulVec_repr, mul_assoc]) ClosedProjectiveEmbedding.complexify_matrix_1)
  rw [← map_bilinear_expression b, ← one_mul (b l), ← u, ← smooth_mollifier_commutator_deriv_bound, mulVec_mulVec, ← c.eq, ← mulVec_mulVec, z, mulVec_zero, zero_mulVec]
theorem push (ι : 𝒜 →ₐ[ℝ] transform_compatible m ℝ) {H : transform_compatible k ℝ} (H1 : H.PosDef) : ∃ G : transform_compatible m ℝ, G.PosDef ∧ ∀ A B,
    (Algebra.leftMulMatrix b A)ᵀ * H = -(H * Algebra.leftMulMatrix b B) → ι B * G = -(G * (ι A)ᵀ) := by
  obtain ⟨p, hp⟩ : ∃ p : Fin m → Matrix (Fin m) (Fin k) ℝ, ∀ i (B : 𝒜), p i *ᵥ b.repr B = ι B *ᵥ Pi.single i 1 :=
    ⟨fun i => of fun u l => ι (b l) u i, fun i B => funext fun u => by
      conv_rhs => rw [← b.sum_repr B, mulVec_single_one, map_sum]
      simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]⟩
  have pl : ∀ i A, ι A * p i = p i * Algebra.leftMulMatrix b A := fun i A => matrix_ext_mul_vec_basis b fun B => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hp, Algebra.leftMulMatrix_mulVec_repr, hp, mulVec_mulVec, map_mul]
  have s0 := fun i => H1.inv.posSemidef.mul_mul_conjTranspose_same (p i)
  have u := (isUnit_iff_isUnit_det H).1 H1.isUnit
  refine ⟨∑ i, p i * H⁻¹ * (p i)ᴴ, .of_dotProduct_mulVec_pos (posSemidef_sum _ fun i _ => s0 i).1 fun v v0 => ?_, fun A B e => ?_⟩
  · obtain ⟨i, d⟩ := Function.ne_iff.1 v0
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨i, Finset.mem_univ i, ?_⟩
    have := H1.inv.dotProduct_mulVec_pos (x := (p i)ᴴ *ᵥ v) fun z => d (by
      have := dotProduct_mulVec v (p i) (b.repr 1)
      rwa [hp, map_one, one_mulVec, dotProduct_single, mul_one, ← mulVec_transpose, show (p i)ᵀ *ᵥ v = 0 from z, zero_dotProduct] at this)
    rwa [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  · have : Algebra.leftMulMatrix b B * H⁻¹ = -(H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ) := by
      linear_combination (norm := noncomm_ring) H⁻¹ * e * H⁻¹ - nonsing_inv_mul H u * Algebra.leftMulMatrix b B * H⁻¹ -
        H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ * mul_nonsing_inv H u
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pl, Matrix.mul_assoc (p i), this,
      Matrix.mul_assoc _ (p i)ᵀ, ← transpose_mul, pl, transpose_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
end
theorem valuation_bound_of_canonical_data (w : BinaryPolynomial_1.polynomial_valuation_condition_2) (h : y ∈ homogeneous_system_of_integral_extension L) (real_imag_entry_realizations : Function.Injective r) (norm_leading_coeff_mul_le : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x) :
    ∃ G : transform_compatible m ℝ, G.PosDef ∧ ∀ x, r (affine_map_intertwines L y *ᵥ x) * G = -(G * (r x)ᵀ) := by
  let 𝒜 := Algebra.adjoin ℝ (Set.range r)
  let b := finBasis ℝ 𝒜
  let s : complex_coordinate_condition n ℝ →ₗ[ℝ] 𝒜 := r.codRestrict 𝒜.toSubmodule fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  have exists_subst_hom_preserving_constant : ∀ x z, s (ad L ℝ x *ᵥ z) = s x * s z - s z * s x := fun x z => Subtype.ext (norm_leading_coeff_mul_le x z)
  obtain ⟨H, H1, H2⟩ := adjoin_action_surjective (r := (Algebra.leftMulMatrix b).toLinearMap ∘ₗ s) w h
    (fun x z e => real_imag_entry_realizations (congrArg Subtype.val (Algebra.leftMulMatrix_injective b e))) (fun x z => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, exists_subst_hom_preserving_constant, map_sub, map_mul]) (exists_left_mul_matrix_at_one b s (top_unique
      ((Algebra.adjoin_adjoin_coe_preimage (s := Set.range r)).ge.trans (Algebra.adjoin_mono fun A ⟨x, e⟩ => ⟨x, Subtype.ext e⟩))))
    (left_regular_matrix_eq_zero_of_apply_one b s)
  exact (push b 𝒜.val H1).imp fun G g => ⟨g.1, fun x => g.2 (s x) (s _) (H2 x)⟩

theorem norm_at_i_le (φ : ℝ →ₗ[ℚ] ℚ) (f : transform_compatible m ℚ) (P : transform_compatible m ℝ) : (bifiltration_and_deriv_compatibility_of_over f * P).map φ = f * P.map φ ∧ (P * bifiltration_and_deriv_compatibility_of_over f).map φ = P.map φ * f :=
  ⟨Matrix.ext fun u v => by simp [bifiltration_and_deriv_compatibility_of_over, mul_apply, ← Rat.smul_def], Matrix.ext fun u v => by
    simp only [bifiltration_and_deriv_compatibility_of_over, mul_apply, map_apply, map_sum, mul_comm (P _ _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm (f _ _)]⟩
theorem matrix_ext_rational_linear_forms (e : ∀ φ : ℝ →ₗ[ℚ] ℚ, P.map φ = Q.map φ) : P = Q := Matrix.ext fun u v => sub_eq_zero.1
  ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun₂ (e φ) u v)))
theorem exists_bounded_conjugate_fields (i : Irreducible (minpoly ℚ a)) {c : transform_compatible m ℚ} (k : c ∈ Algebra.adjoin ℚ {a}) (d : f ≠ 0) (e : f * c = 0) : c = 0 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at k
  obtain ⟨g, rfl⟩ := k
  refine minpoly.dvd_iff.1 (by_contra fun z => d ?_)
  obtain ⟨u, v, k⟩ := i.coprime_iff_not_dvd.2 z
  have := congrArg (fun q => f * Polynomial.aeval a q) k
  simp only [mul_comm v, map_add, map_mul, minpoly.aeval, mul_zero, zero_add, map_one, mul_one, ← mul_assoc] at this
  rw [← this, show f * Polynomial.aeval a g = 0 from e, zero_mul]
theorem spectral_component_commutes (c : AuxiliaryHypotheses Q T) (e : T * P = P * T) (μ : ℝ) : c.E μ * P = P * c.E μ :=
  c.exists_ring_maps_with_nilpotent_images c (φ := id) (fun t _ v k => by rw [mulVec_mulVec, e, ← mulVec_mulVec, k, mulVec_smul]; rfl) _

theorem skew_representation_inverse_identity (h : y ∈ homogeneous_system_of_integral_extension L) {A G : transform_compatible m ℝ} (ar : ∀ x, A * r x = r x * A) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) →
    (∀ x, r x * P = 0) → P = 0) (bracket_quadratic_form_le : Q.PosDef) (i : G * Q = 1) (definable_formula_exists_arrays : ∀ x, (r x)ᵀ * Q = -(Q * r (affine_map_intertwines L y *ᵥ x))) (v : complex_coordinate_condition m ℝ)
    (e : ∀ x, r x *ᵥ v = 0) : v = 0 := by
  have eva_104 : Qᵀ = Q := bracket_quadratic_form_le.1
  have o : Q * ∑ l, -(r (affine_map_intertwines L y *ᵥ Pi.single l 1) * r (Pi.single l 1)) = ∑ l, (r (Pi.single l 1))ᵀ * Q * r (Pi.single l 1) := by
    simp only [Finset.mul_sum, definable_formula_exists_arrays, mul_neg, neg_mul, mul_assoc]
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint bracket_quadratic_form_le (T := ∑ l, -(r (affine_map_intertwines L y *ᵥ Pi.single l 1) * r (Pi.single l 1))) (by
    rw [← eva_104, ← transpose_mul, eva_104, o]
    simp only [transpose_sum, transpose_mul, transpose_transpose, eva_104, mul_assoc])
  have z : ∀ x, r x * c.E 0 = 0 := fun x => ext_iff_mulVec.2 fun u => by
    have t := congrArg (fun s => (c.E 0 *ᵥ u) ⬝ᵥ Q *ᵥ s) (c.mul_vec_projection_eq_smul 0 u)
    rw [← mulVec_mulVec, zero_mulVec]
    generalize c.E 0 *ᵥ u = u at *
    simp only [zero_smul, mulVec_zero, dotProduct_zero] at t
    rw [mulVec_mulVec, o, sum_mulVec, dotProduct_sum] at t
    simp only [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose] at t
    rw [pi_eq_sum_univ' x, map_sum, sum_mulVec]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul, smul_mulVec, show r (Pi.single l 1) *ᵥ u = 0 from by_contra fun d => (bracket_quadratic_form_le.dotProduct_mulVec_pos d).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      bracket_quadratic_form_le.posSemidef.dotProduct_mulVec_nonneg _).1 t l (Finset.mem_univ l)), smul_zero]
  rw [← c.spectral_projection_fixes_eigenvector (a := 0) (v := v) (by simp [sum_mulVec, neg_mulVec, ← mulVec_mulVec, e]), k _ (spectral_component_commutes c (by
    exact (Commute.sum_right _ _ _ fun l _ => (Commute.mul_right (ar _) (ar _)).neg_right).symm.eq) 0) (fun x => ?_) z,
    zero_mulVec]
  have t := congrArg transpose (z (affine_map_intertwines L y *ᵥ x))
  have t' := definable_formula_exists_arrays (affine_map_intertwines L y *ᵥ x)
  have t'' : (c.E 0)ᵀ * Q = Q * c.E 0 := c.sym _
  rw [hom_200 h] at t'
  rw [transpose_mul, transpose_zero] at t
  linear_combination (norm := noncomm_ring) G * (c.E 0)ᵀ * t' - G * t * Q - G * t'' * r x - i * c.E 0 * r x - z x
theorem exists_quartic_duplication_matrix (w : BinaryPolynomial_1.polynomial_valuation_condition_2) (h : y ∈ homogeneous_system_of_integral_extension L) (real_imag_entry_realizations : Function.Injective r) (norm_leading_coeff_mul_le : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {A S : transform_compatible m ℝ} {ω : transform_compatible n ℝ} (ar : ∀ x, A * r x = r x * A) (omega_inl : ∀ x, r (ω *ᵥ x) = A * A * r x) (weight_middle_variable : ω * affine_map_intertwines L y = affine_map_intertwines L y * ω)
    (ae : A * E = E * A) (eval_product_coeff_relation : E * E = E) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) → P * E = E * P ∧
      (E * P = 0 → P = 0) ∧ ((∀ x, r x * P = 0) → P = 0)) (a0 : ∀ v, A *ᵥ v = 0 → v = 0) (s1 : Sᵀ = S)
    (s2 : ∀ x, (r x)ᵀ * S = -(S * r (affine_map_intertwines L y *ᵥ x))) (mul_vec_eq_zero_of_det_ne_zero : Aᵀ * S = -(S * A)) (determinant_product_equations_of_pos : ∀ v, E *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ S *ᵥ v) :
    S.PosDef := by
  have sg : ∀ Q T : transform_compatible m ℝ, Q.PosDef → Tᵀ * Q = Q * T → T * A = A * T → (∀ x, T * r x = r x * T) →
      (∀ (μ : ℝ) v, E *ᵥ v = v → v ≠ 0 → T *ᵥ v = μ • v → 0 < μ) → (Q * T).PosDef := fun Q T q t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level => by
    obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint q t1
    have := c.pos id fun μ e => by
      obtain ⟨u, u0, g⟩ := c.isolate_weight_component μ e
      obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := k _ (spectral_component_commutes c t2 μ) fun x => spectral_component_commutes c (matrix_submodule_bound_combined x) μ
      obtain ⟨v, d⟩ := not_forall.1 fun z => u0 (by rw [← c.spectral_projection_fixes_eigenvector g, mul_106 (ext_iff_mulVec.2 z), zero_mulVec])
      refine integral_base_of_positive_level μ _ (by rw [mulVec_mulVec, ← mul_assoc, eval_product_coeff_relation]) (zero_mulVec v ▸ d) ?_
      rw [← shifted_commutator_sandwich_eq_zero, ← mulVec_mulVec]; exact c.mul_vec_projection_eq_smul μ _
    rwa [c.id] at this
  obtain ⟨G, g1, g2⟩ := valuation_bound_of_canonical_data w h real_imag_entry_realizations norm_leading_coeff_mul_le
  obtain ⟨Q, bracket_quadratic_form_le, i, i'⟩ : ∃ Q : transform_compatible m ℝ, Q.PosDef ∧ G * Q = 1 ∧ Q * G = 1 := ⟨G⁻¹, g1.inv,
    mul_nonsing_inv G ((isUnit_iff_isUnit_det G).1 g1.isUnit), nonsing_inv_mul G ((isUnit_iff_isUnit_det G).1 g1.isUnit)⟩
  have definable_formula_exists_arrays : ∀ x, (r x)ᵀ * Q = -(Q * r (affine_map_intertwines L y *ᵥ x)) := fun x => by
    linear_combination (norm := noncomm_ring) Q * g2 x * Q - i' * (r x)ᵀ * Q - Q * r (affine_map_intertwines L y *ᵥ x) * i
  have inv := skew_representation_inverse_identity h ar (fun P u v => (k P u v).2.2) bracket_quadratic_form_le i definable_formula_exists_arrays
  have a2 : A * A * G = G * (Aᵀ * Aᵀ) := sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (inv _ fun x => by
    have t := g2 (ω *ᵥ affine_map_intertwines L y *ᵥ x)
    have t' := g2 (affine_map_intertwines L y *ᵥ x)
    rw [mulVec_mulVec _ _ ω, ← weight_middle_variable, ← mulVec_mulVec, hom_200 h, omega_inl, omega_inl, transpose_mul, transpose_mul] at t
    rw [hom_200 h] at t'
    rw [mulVec_mulVec, show r x * (A * A * G - G * (Aᵀ * Aᵀ)) = 0 by
      linear_combination (norm := noncomm_ring) t - t' * (Aᵀ * Aᵀ) - ar x * A * G - A * ar x * G, zero_mulVec]).trans (zero_mulVec v).symm)
  have a3 : Aᵀ * Aᵀ * Q = Q * (A * A) := by
    linear_combination (norm := noncomm_ring) -(Q * a2 * Q) - i' * Aᵀ * Aᵀ * Q + Q * A * A * i
  have p1 := (sg Q (-(A * A)) bracket_quadratic_form_le (by rw [transpose_neg, transpose_mul, neg_mul, a3, mul_neg]) (by noncomm_ring) (fun x => by
    linear_combination (norm := noncomm_ring) -(A * ar x) - ar x * A) fun μ v e d g => by
      have := determinant_product_equations_of_pos (A *ᵥ v) (by rw [mulVec_mulVec, ← ae, ← mulVec_mulVec, e]) (mt (a0 v) d)
      rw [← vecMul_transpose A v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, mul_vec_eq_zero_of_det_ne_zero, neg_mul, mul_assoc,
        ← mul_neg, ← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
      exact (mul_pos_iff_of_pos_right (determinant_product_equations_of_pos v e d)).1 this).add_posSemidef (bracket_quadratic_form_le.posSemidef.conjTranspose_mul_mul_same A)
  rw [conjTranspose_eq_transpose_of_trivial] at p1
  have p2 : ∀ x, (r x)ᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * r (affine_map_intertwines L y *ᵥ x)) := fun x => by
    have t := congrArg transpose (ar x)
    have t' := ar (affine_map_intertwines L y *ᵥ x)
    rw [transpose_mul, transpose_mul] at t
    linear_combination (norm := noncomm_ring) -(definable_formula_exists_arrays x * A * A) + t * Q * A + Aᵀ * definable_formula_exists_arrays x * A - Q * A * t' - Q * t' * A + Aᵀ * Q * t'
  have projection_eq_of_bracket_eq_zero : Aᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * A) := by
    linear_combination (norm := noncomm_ring) a3 * A
  generalize Q * -(A * A) + Aᵀ * Q * A = R at *
  obtain ⟨T, rfl⟩ : ∃ T, S = R * T := ⟨R⁻¹ * S, (mul_nonsing_inv_cancel_left R S ((isUnit_iff_isUnit_det R).1 p1.isUnit)).symm⟩
  have transpose_mul_form_eq_form_mul : Rᵀ = R := p1.1
  refine sg R T p1 (by rw [← s1, transpose_mul, transpose_mul_form_eq_form_mul]) (p1.isUnit.mul_left_cancel (by
    linear_combination (norm := noncomm_ring) mul_vec_eq_zero_of_det_ne_zero - projection_eq_of_bracket_eq_zero * T)) (fun x => p1.isUnit.mul_left_cancel (by
    rw [← hom_200 h x]; linear_combination (norm := noncomm_ring) s2 (affine_map_intertwines L y *ᵥ x) - p2 (affine_map_intertwines L y *ᵥ x) * T)) fun μ v e d g => ?_
  have := determinant_product_equations_of_pos v e d
  rw [← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_right (p1.dotProduct_mulVec_pos d)).1 this

theorem localized_indicator_weight_sub_eq (w : BinaryPolynomial_1.polynomial_valuation_condition_2) : is_adjoint_weight_basis.signed_level_modular_matrix_condition := by
  rintro D m ρ ψ a y z t e ⟨cut, ⟨pr, a0⟩, congruent_up_to_unit_transfer, -, -, sub⟩
  have h := mem_homogeneous_system_1 cut.exists_limit_polynomial_system.2.2.2
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, ω, polynomial_reduction_of_finite_count, polynomial_criterion_of_valuation_bounds, -⟩ := pr.cm
  obtain ⟨-, -, -, ist_101, -, ite_101, ite_102⟩ := pr.inv 0
  have ty := (cut.inv 0).2.2.2
  obtain ⟨t1, t2⟩ := pr.two 0 y cut.exists_limit_polynomial_system.2.2.2 ty
  obtain ⟨⟨k, family_projection_1⟩, e0⟩ : (∃ k, ρ k ≠ 0) ∧ e 0 ≠ 0 := by
    obtain ⟨H, φ, c, y', t', -, -, s⟩ := sub 0
    obtain ⟨H', φ', c', e', s1, s2, -, mul_vec_eq_zero_of_det_ne_zero⟩ := s 0
    have := mt (mul_vec_eq_zero_of_det_ne_zero.clear_denominators_of_polynomial_relation.2.2.2 (block_mem_lie_algebra_iff H'.y₀)) fun z => s1.hom.1.1 (block_map_injective z)
    exact ⟨not_forall.1 fun z => this (by simp [polynomial_differentiation_condition_1.eval_comp_const, polynomial_differentiation_condition_1.com_124, z]), fun z => this (by rw [← s2, z]; simp [polynomial_differentiation_condition_1.com_124])⟩
  let F := (Rat.castHom ℝ).mapMatrix (m := Fin m)
  have rep_top_eq_smul : ∀ M : transform_compatible m ℚ, F Mᵀ = (F M)ᵀ := fun _ => rfl
  obtain ⟨r, hr⟩ : ∃ r : complex_coordinate_condition D.n ℝ →ₗ[ℝ] transform_compatible m ℝ, ∀ x, r x = ∑ k, x k • bifiltration_and_deriv_compatibility_of_over (ρ k) :=
    ⟨Fintype.linearCombination ℝ fun k => bifiltration_and_deriv_compatibility_of_over (ρ k), fun _ => rfl⟩
  have r1 : ∀ k, r (Pi.single k 1) = F (ρ k) := fun k => by simp [hr, Pi.single_apply]; rfl
  have ex : ∀ f g : complex_coordinate_condition D.n ℝ →ₗ[ℝ] transform_compatible m ℝ, (∀ k, f (Pi.single k 1) = g (Pi.single k 1)) → ∀ x, f x = g x := fun f g e =>
    LinearMap.congr_fun ((Pi.basisFun ℝ _).ext fun k => by rw [Pi.basisFun_apply, e])
  have h_loc_12043 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, (r x).map φ = ∑ k, (φ ∘ x) k • ρ k := fun φ x => Matrix.ext fun u v => by
    simp only [hr, bifiltration_and_deriv_compatibility_of_over, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm (x _), ← Rat.smul_def, map_smul,
      Function.comp, mul_comm (ρ _ _ _)]
  have norm_leading_coeff_mul_le : ∀ x z, r (ad D.L ℝ x *ᵥ z) = r x * r z - r z * r x := fun x z => by
    rw [hr, hr, hr]
    refine ad_sum_eq_commutator _ (fun i j => ?_) x z
    change F _ * F _ - F _ * F _ = _
    rw [← map_mul, ← map_mul, ← map_sub, (pr.lie i j).1]
    ext; simp [F, bifiltration_and_deriv_compatibility_of_over, Matrix.sum_apply]
  have real_imag_entry_realizations : Function.Injective r := (injective_iff_map_eq_zero r).2 fun x z => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1
    fun φ => congrFun (((cut.exists_limit_polynomial_system.1.2 (LinearMap.ker (Fintype.linearCombination ℚ ρ)) fun u v (g : ∑ k, v k • ρ k = 0) =>
      (ad_sum_eq_commutator ρ (fun i j => (pr.lie i j).1) u v).trans (by simp [g])).resolve_right fun g => family_projection_1 (by
        simpa using g.ge (Submodule.mem_top (x := Pi.single k 1)))).le (x := φ ∘ x) ((h_loc_12043 φ x).symm.trans (by simp [z]))) i
  have ar : ∀ x, F a * r x = r x * F a := ex (LinearMap.mulLeft ℝ _ ∘ₗ r) (LinearMap.mulRight ℝ _ ∘ₗ r) fun k =>
    show F a * r _ = r _ * F a by rw [r1, ← map_mul, ← map_mul, (pr.lie k k).2.2]
  have h_loc_7953 : ∀ x, (r x)ᵀ * F ψ = -(F ψ * r x) := ex (LinearMap.mulRight ℝ _ ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap ∘ₗ r)
    (-(LinearMap.mulLeft ℝ _ ∘ₗ r)) fun k => show (r _)ᵀ * F ψ = -(F ψ * r _) by
      rw [r1, ← rep_top_eq_smul, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left (pr.lie k k).2.1]
  have h_mem_699 : (F a)ᵀ * F ψ = -(F ψ * F a) := by rw [← rep_top_eq_smul, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left curve_point_vanishing_of_fiber_hypotheses]
  have h_loc_19210 : (F ψ)ᵀ = -F ψ := by rw [← rep_top_eq_smul, c1, map_neg]
  have ae : F a * F (e 0) = F (e 0) * F a := by rw [← map_mul, ← map_mul, ite_101]
  have key : ∀ P, P * F a = F a * P → (∀ x, P * r x = r x * P) → P * F (e 0) = F (e 0) * P ∧ (F (e 0) * P = 0 → P = 0) ∧
      ((∀ x, r x * P = 0) → P = 0) := fun P p1 p2 => by
    have s := fun φ : ℝ →ₗ[ℚ] ℚ => congruent_up_to_unit_transfer (P.map φ) ((norm_at_i_le φ a P).2.symm.trans ((congrArg (·.map φ) p1).trans (norm_at_i_le φ a P).1)) fun i =>
      (norm_at_i_le φ _ P).2.symm.trans ((congrArg (·.map φ) (r1 i ▸ p2 _ : P * F (ρ i) = F (ρ i) * P)).trans (norm_at_i_le φ _ P).1)
    have u : ∀ f, f ≠ 0 → F f * P = 0 → P = 0 := fun f d g => matrix_ext_rational_linear_forms fun φ => (exists_bounded_conjugate_fields integer_ring_criterion_of_saturation (s φ) d ((norm_at_i_le φ f P).1.symm.trans
      ((congrArg (·.map φ) g).trans (Matrix.map_zero _ φ.map_zero)))).trans (Matrix.map_zero _ φ.map_zero).symm
    exact ⟨matrix_ext_rational_linear_forms fun φ => (norm_at_i_le φ _ P).2.trans ((Algebra.commute_of_mem_adjoin_singleton_of_commute (s φ) ite_101.symm).symm.eq.trans
      (norm_at_i_le φ _ P).1.symm), u _ e0, fun g => u _ family_projection_1 (r1 k ▸ g _)⟩
  have zc : ∀ M, M * F a = F a * M → M * z = z * M := fun M => Algebra.commute_of_mem_adjoin_singleton_of_commute valuation_extension_of_approximation
  have ye : r y * F (e 0) = F (e 0) * r y := matrix_ext_rational_linear_forms fun φ => (norm_at_i_le φ _ _).2.trans (Eq.trans (by
    rw [h_loc_12043]; exact (ite_102 _).1 ((linear_map_comp_rat_mul_vec φ _ y).symm.trans (congrArg _ ty))) (norm_at_i_le φ _ _).1.symm)
  rw [is_adjoint_weight_basis.AlgebraicCoordinateData, ← hr] 
  rw [← hr] at t1 t2
  change _ * F _ = -F _ at t1
  change ∀ v, F _ *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (F ψ * _) *ᵥ v at t2
  change zᵀ * F ψ + F ψ * z = 0 at curve_point_bound_of_auxiliary_bounds
  change (F ψ * _).PosDef
  have derivation_coordinate_eq_sum : ∀ M, M * r y = r y * M → M * F a = F a * M → M * ((2 : ℝ) • r y + z) = ((2 : ℝ) • r y + z) * M := fun M u v => by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u, zc M v]
  have deriv_eq_sub_base_value := exp_conjugation_intertwines (r := r) (j := (2 : ℝ) • r y + z) h fun x => by
    rw [norm_leading_coeff_mul_le, add_mul, mul_add, zc _ (ar x).symm, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  have tensor_valuation_bound : F ψ * -((π / 2) • ((2 : ℝ) • r y + z)) = ((π / 2) • ((2 : ℝ) • r y + z))ᵀ * F ψ := by
    rw [transpose_smul, transpose_add, transpose_smul, smul_mul_assoc, add_mul, smul_mul_assoc, h_loc_7953, eq_neg_of_add_eq_zero_left curve_point_bound_of_auxiliary_bounds,
      mul_neg, mul_smul_comm, mul_add, mul_smul_comm]; module
  have map_mul_epsilon_eq := derivation_coordinate_eq_sum _ ye.symm ae.symm
  have ja := derivation_coordinate_eq_sum _ (ar y) rfl
  generalize (2 : ℝ) • r y + z = j at *
  have x1 := exp_neg_quarter_turn (j := j) (E := F (e 0)) (by rw [← mul_assoc, ← sq, t1])
  have deformed_anticommutator := intertwine_exp tensor_valuation_bound
  have cubic_parameter_bound := intertwine_exp (φ := F a) (M := (π / 2) • j) (N := (π / 2) • j) (by rw [mul_smul_comm, smul_mul_assoc, ja])
  have delta_le_initial_mul_pow_two := exp_mul_exp_neg ((π / 2) • j)
  rw [exp_transpose] at deformed_anticommutator
  generalize exp ((π / 2) • j) = C, exp (-((π / 2) • j)) = C' at *
  have differential_criterion_of_chordal_bounds : ∀ x, C * r x = r (affine_map_intertwines D.L y *ᵥ x) * C := fun x => by rw [← deriv_eq_sub_base_value x, ← mul_assoc, ← mul_assoc, delta_le_initial_mul_pow_two, one_mul]
  have index_le_threshold : C * F (e 0) = j * F (e 0) := by linear_combination (norm := noncomm_ring) delta_le_initial_mul_pow_two * j * F (e 0) - C * x1
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := key (C * C + 1) (by linear_combination (norm := noncomm_ring) -(C * cubic_parameter_bound) - cubic_parameter_bound * C) fun x => by
    rw [add_mul, mul_add, mul_assoc, differential_criterion_of_chordal_bounds, ← mul_assoc, differential_criterion_of_chordal_bounds, hom_200 h, mul_assoc, mul_one, one_mul]
  have scaled_height_le_dyadic_bound := mul_106 (shifted_commutator_sandwich_eq_zero.symm.trans (by linear_combination (norm := noncomm_ring) C * index_le_threshold - C * map_mul_epsilon_eq + index_le_threshold * j + j * map_mul_epsilon_eq + t1))
  refine exists_quartic_duplication_matrix w h real_imag_entry_realizations norm_leading_coeff_mul_le (ω := exists_positive_trace_ratio ω) ar (ex (r ∘ₗ (exists_positive_trace_ratio ω).mulVecLin) (LinearMap.mulLeft ℝ _ ∘ₗ r) fun k =>
    show r (exists_positive_trace_ratio ω *ᵥ _) = F a * F a * r _ from ?_) ?_ ae (by rw [← map_mul, ist_101]) key (fun v g => ?_) ?_ (fun x => ?_) ?_ fun v g d => ?_
  · rw [r1, ← map_mul, ← map_mul, ← polynomial_criterion_of_valuation_bounds, mulVec_single_one, hr]
    ext; simp [F, bifiltration_and_deriv_compatibility_of_over, exists_positive_trace_ratio, Matrix.sum_apply]
  · have : Commute (exists_positive_trace_ratio ω) (ad D.L ℝ y) := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulLeft ℝ (exists_positive_trace_ratio ω) ∘ₗ matrix_to_derivation_polynomial D.L ℝ)
      (f₂ := LinearMap.mulRight ℝ (exists_positive_trace_ratio ω) ∘ₗ matrix_to_derivation_polynomial D.L ℝ) fun k => show exists_positive_trace_ratio ω * ad D.L ℝ _ = ad D.L ℝ _ * exists_positive_trace_ratio ω by
        rw [show Pi.basisFun ℝ _ k = cartier_operator_of_perfect_field (Pi.single k 1) from funext fun i => by by_cases g : i = k <;> simp [cartier_operator_of_perfect_field, g], ad_rat_cast_2, ← matrix_transform_mul_1,
          ← matrix_transform_mul_1, polynomial_reduction_of_finite_count]) y
    exact (Commute.one_right _).add_right ((this.pow_right 2).smul_right 2)
  · refine eq_zero_of_mulVec_eq_zero (fun g => a0 ?_) g
    obtain ⟨u, u0, g⟩ := exists_vecMul_eq_zero_iff.2 (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det a).trans g))
    obtain ⟨i, d⟩ := Function.ne_iff.1 u0
    exact exists_bounded_conjugate_fields integer_ring_criterion_of_saturation (Algebra.self_mem_adjoin_singleton ℚ a) (f := of fun _ => u) (fun z => d (congrFun₂ z i i))
      (Matrix.ext fun _ => congrFun g)
  · rw [transpose_mul, h_loc_19210]
    linear_combination (norm := noncomm_ring) deformed_anticommutator - F ψ * scaled_height_le_dyadic_bound * C' + F ψ * C * delta_le_initial_mul_pow_two
  · rw [mul_assoc, differential_criterion_of_chordal_bounds, hom_200 h, ← mul_assoc, h_loc_7953, neg_mul, mul_assoc]
  · rw [← mul_assoc, h_mem_699, neg_mul, mul_assoc, cubic_parameter_bound, mul_assoc]
  · have := t2 v g d
    rwa [← mulVec_mulVec, ← congrArg (j *ᵥ ·) g, mulVec_mulVec v j, ← index_le_threshold, ← mulVec_mulVec, g, mulVec_mulVec] at this

end finite_scale_index.LT.A.is_polynomial_map
