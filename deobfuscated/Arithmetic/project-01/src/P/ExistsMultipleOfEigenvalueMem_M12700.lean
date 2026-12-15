import P.ExistsBoundedRadicalCertificate_M02337
import P.AevalZeroOfUniversalVanishing_M75847
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace
namespace SmoothHypersurfaces_1.centralizes_rational_vector
namespace adjoint_mem_and_neg_eigenvalue
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {h : ConePolynomialSystem S} {r : ℕ} {b : Fin r → S}

theorem weighted_monomial_mem {u : S} (hu : h.D u = 0) : u = h.H u + h.D (h.D' (h.G u)) := by
  have c : Commute h.D (h.D * h.D' + h.D' * h.D) := by
    show h.D * (h.D * h.D' + h.D' * h.D) = (h.D * h.D' + h.D' * h.D) * h.D
    rw [mul_add, add_mul, ← mul_assoc, h.sq, mul_assoc h.D', h.sq, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have g : h.D (h.G u) = h.G (h.D u) := LinearMap.congr_fun (h.comm _ c).2 u
  have e : h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := LinearMap.congr_fun h.split u
  rw [g, hu, map_zero, map_zero, add_zero] at e
  exact e.symm

theorem exists_base_coordinates_of_galois_stable_line (f : IntegralDifferentialBasis h b) (j : Fin r) : h.H (b j) = b j := by
  simp only [f.2, orthonormal_iff_ite.1 f.1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem exists_multiple_of_eigenvalue_mem (f : IntegralDifferentialBasis h b) (j : Fin r) : h.D (b j) = 0 := by rw [← exists_base_coordinates_of_galois_stable_line f j]; exact LinearMap.congr_fun h.mul_eq_zero_1 _

theorem homogeneous_dehomogenization_bound (f : IntegralDifferentialBasis h b) (i : Fin r) (u : S) : ⟪b i, h.D u⟫_ℂ = 0 := by
  rw [← exists_base_coordinates_of_galois_stable_line f i, h.split_lie_quotient_2, show h.H (h.D u) = 0 from LinearMap.congr_fun h.HD u, inner_zero_right]

theorem split_frame_polynomial_bound (f : IntegralDifferentialBasis h b) {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) (i : Fin r) : ⟪b i, x u⟫_ℂ = ∑ k, exists_invertible_matrix_of_embeddings b x i k * ⟪b k, u⟫_ℂ := by
  have e : ∀ v, x (h.D v) = h.D (x v) := fun v => (LinearMap.congr_fun c v).symm
  rw [congrArg x (weighted_monomial_mem hu), map_add, e, inner_add_right, homogeneous_dehomogenization_bound f, add_zero, f.2, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_smul_right, mul_comm]; rfl

theorem vanishing_of_monomial_relations {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) : h.D (x u) = 0 := by
  have e : h.D (x u) = x (h.D u) := LinearMap.congr_fun c u
  rw [e, hu, map_zero]

theorem hom (f : IntegralDifferentialBasis h b) {A : Type} [CommRing A] [Algebra ℂ A] (m : A →ₐ[ℂ] Module.End ℂ S) (c : ∀ ξ, Commute h.D (m ξ)) :
    ∃ θ : A →+* Matrix (Fin r) (Fin r) ℂ, ∀ ξ, exists_invertible_matrix_of_embeddings b (m ξ) = θ ξ := by
  have ap : ∀ (x : Module.End ℂ S) i j, exists_invertible_matrix_of_embeddings b x i j = ⟪b i, x (b j)⟫_ℂ := fun _ _ _ => rfl
  refine ⟨⟨⟨⟨fun ξ => exists_invertible_matrix_of_embeddings b (m ξ), Matrix.ext fun i j => ?_⟩, fun ξ η => Matrix.ext fun i j => ?_⟩, Matrix.ext fun i j => ?_, fun ξ η => Matrix.ext fun i j => ?_⟩, fun _ => rfl⟩
  · rw [ap, map_one, Module.End.one_apply, orthonormal_iff_ite.1 f.1, Matrix.one_apply]
  · simp only [Matrix.mul_apply, map_mul, ap (m η), ap (m ξ * m η), Module.End.mul_apply]
    exact split_frame_polynomial_bound f (c ξ) (vanishing_of_monomial_relations (c η) (exists_multiple_of_eigenvalue_mem f j)) i
  · simp only [ap, map_zero, LinearMap.zero_apply, inner_zero_right, Matrix.zero_apply]
  · simp only [ap, map_add, LinearMap.add_apply, inner_add_right, Matrix.add_apply]

theorem exists_ring_hom_extension_of_integral_2 (f : IntegralDifferentialBasis h b) (y : Module.End ℂ S) : exists_invertible_matrix_of_embeddings b (h.D * y + y * h.D) = 0 := Matrix.ext fun i j => by
  show ⟪b i, h.D (y (b j)) + y (h.D (b j))⟫_ℂ = 0
  rw [exists_multiple_of_eigenvalue_mem f, map_zero, add_zero, homogeneous_dehomogenization_bound f]

theorem exists_derivative_preimage_of_closed (f : IntegralDifferentialBasis h b) {x : Module.End ℂ S} (c : Commute h.D x) (h0 : exists_invertible_matrix_of_embeddings b x = 0) {u : S} (hu : h.D u = 0) : ∃ v, x u = h.D v := by
  have a : h.H (x u) = 0 := by
    rw [f.2]
    exact Finset.sum_eq_zero fun i _ => by simp only [split_frame_polynomial_bound f c hu i, h0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_smul]
  have := weighted_monomial_mem (vanishing_of_monomial_relations c hu)
  rw [a, zero_add] at this
  exact ⟨_, this⟩
end adjoint_mem_and_neg_eigenvalue

theorem weighted_reindex_of_closed : analytic_measure_condition_3 → intermediate_field_valuation_extension_condition_3 → Closed_1 → reindexed_weighted_element := by
  intro sh cont_diff_at_smul_fderiv_apply cl n S _ _ M d r F h b d1 hF hD f
  have c : ∀ ξ, Commute h.D (M.m ξ) := fun ξ => by rw [hD]; exact (sh n S M F ξ).1.transform_bivariate
  obtain ⟨θ, hθ⟩ := adjoint_mem_and_neg_eigenvalue.hom f M.m c
  obtain ⟨-, -, -, s1, s2⟩ := sh n S M F 0
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := cont_diff_at_smul_fderiv_apply n d F d1 hF.1
  have k : ∀ i, θ (pderiv i F) = 0 := fun i => by rw [← hθ, s1 i, ← hD, adjoint_mem_and_neg_eigenvalue.exists_ring_hom_extension_of_integral_2 f]
  refine ⟨fun ξ η => ?_, fun ξ hξ => ⟨?_, fun h0 => by_contra fun mul_le_small_rpow => ?_, fun ht => ?_⟩⟩
  · rw [hθ, hθ]
    exact (Commute.all ξ η).map θ
  · rw [hθ]
    exact adjoint_mem_and_neg_eigenvalue.aeval_zero_of_universal_vanishing θ k d1 (determinant_product_equations_of_pos (mul_vec_eq_zero_of_det_ne_zero.1 hF.2)) hξ
  · obtain ⟨u, u0, u1⟩ := cl n S M d F ξ d1 hF.1 hξ mul_le_small_rpow
    rw [← hD] at u0 s2
    obtain ⟨v, wed_100⟩ := adjoint_mem_and_neg_eigenvalue.exists_derivative_preimage_of_closed f (c ξ) h0 u0
    rw [wed_100, s2] at u1
    exact zero_ne_one u1
  rw [hθ]
  exact adjoint_mem_and_neg_eigenvalue.sum_eval_partial_derivatives θ k ht
end SmoothHypersurfaces_1.centralizes_rational_vector
