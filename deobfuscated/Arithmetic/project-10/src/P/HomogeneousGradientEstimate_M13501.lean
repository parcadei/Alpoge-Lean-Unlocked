module

public import P.PolynomialAtlasHypotheses_M31764
public import P.ContDiffAtSmulFderivApply_M14023

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.MultivariateSpecialization
open Fin_101 int_102 MvPolynomial

section augmented_atlas_filtration
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type} (G : MonodromySubspaceConditions M ι)

theorem double_support_expansion (t : M.toint_102.admissible_endomorphisms) : t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, mul_one, one_mul]

theorem endomorphism_eq_zero_of_blocks {t : M.toint_102.admissible_endomorphisms} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [double_support_expansion G t]
  simp only [h, Finset.sum_const_zero]

theorem exists_intermediate_nonzero_block {a b : M.toint_102.admissible_endomorphisms} {h' h : ι} (eva_108 : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h = ∑ k ∈ G.π.support, (G.π h' * a * G.π k) * (G.π k * b * G.π h) := by
    have : ∀ k, (G.π h' * a * G.π k) * (G.π k * b * G.π h) = G.π h' * a * (G.π k * G.π k) * (b * G.π h) :=
      fun k => by simp only [mul_assoc]
    simp only [this, G.idem, ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    simp only [mul_assoc]
  rw [e] at eva_108
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem frame_matrix_intertwine {t : M.toint_102.admissible_endomorphisms} {S S' : Set ι} (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.thi_100 S = G.thi_100 S' * t := by
  classical
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e₁ : t * G.thi_100 S = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h ∈ S then G.π h' * t * G.π h else 0 := by
    rw [← one_mul (t * _), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [MonodromySubspaceConditions.thi_100, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have e₂ : G.thi_100 S' * t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h' ∈ S' then G.π h' * t * G.π h else 0 := by
    rw [← mul_one (_ * t), ← h1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [MonodromySubspaceConditions.thi_100, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [e₁, e₂]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : G.π h' * t * G.π h = 0
  · simp only [h0, ite_self]
  · simp only [hS h' h h0]
end augmented_atlas_filtration

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : Fin_101.{0} (preserves_product_and_polynomial p)} {c : ℕ}
  (w : SubobjectIntervalQuotient M j c)

abbrev mat_100 (l r : M.toint_102.admissible_endomorphisms) : M.toint_102.admissible_endomorphisms →ₗ[preserves_product_and_polynomial p] M.toint_102.admissible_endomorphisms :=
  LinearMap.mulRight (preserves_product_and_polynomial p) r ∘ₗ LinearMap.mulLeft (preserves_product_and_polynomial p) l

theorem local_correction_apply (l r a : M.toint_102.admissible_endomorphisms) : mat_100 l r a = l * a * r := rfl

theorem le_of_projection_product_ne_zero {ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)} {h h' : B → ℕ} (eva_108 : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  rw [w.inv_eq] at eva_108
  refine eva_108 (valuation_eigenvalue_image_mem (N := ⊥) (mat_100 (w.G.π h') (w.G.π h)) (x := w.homogeneous_coeff_of_weighted_homogeneous) (fun a => ?_) ε)
  by_contra ha
  have e := w.hom a h h' (Or.inr ha) β
  have := Nat.mul_lt_mul_of_pos_right (not_le.1 hlt) (pow_pos (Fact.out : p.Prime).pos (j β))
  omega

def homogeneous_gradient_estimate (I : PolynomialElimination_2.Mat_100 (relation_term_degree j)) : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ M.toint_102.admissible_endomorphisms :=
  ∑ a ∈ w.homogeneous_coeff_of_weighted_homogeneous.support, ∑ b ∈ w.co.support, shift p a (monomial (b + I) (1 : preserves_product_and_polynomial p)) (w.homogeneous_coeff_of_weighted_homogeneous a * w.co b)

theorem gradient_shift_eq (I : PolynomialElimination_2.Mat_100 (relation_term_degree j)) (ξ ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) :
    eigenvalue_valuation_eq_of_integral_left_mul ξ (eigenvalue_valuation_eq_of_integral_left_mul ε (homogeneous_gradient_estimate w I)) = aeval_preserves_congruence (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [homogeneous_gradient_estimate, map_sum, translate_polynomial_eval_smul, complex_coordinate_components, PolynomialElimination_2.val, Finsupp.sum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (monomial (b + I) 1 : PolynomialElimination_2.Pol_101 (preserves_product_and_polynomial p) (relation_term_degree j)) = monomial b 1 * monomial I 1 := by
    rw [monomial_mul_monomial, one_mul]
  rw [smul_mul_smul_comm, smul_smul, e, map_mul]
  congr 1
  ring

theorem valuation_approximation_add {I J I' : PolynomialElimination_2.Mat_100 (relation_term_degree j)} {h h' : B → ℕ} (eva_108 : w.G.π h' * homogeneous_gradient_estimate w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β = h β * p ^ j β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I' β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p J β := by
  simp only [homogeneous_gradient_estimate, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] at eva_108
  obtain ⟨a, -, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
  obtain ⟨b, -, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
  have e := congrFun (valuation_weight_add fun h0 => eva_108 (by rw [h0, mul_zero, zero_mul])) β
  have hab : w.G.π h' * (w.homogeneous_coeff_of_weighted_homogeneous a * w.co b) * w.G.π h ≠ 0 := fun h0 => eva_108 (by
    rw [twisted_shift_apply, mul_smul_comm, smul_mul_assoc, h0, smul_zero])
  obtain ⟨k, hk', hk⟩ := exists_intermediate_nonzero_block w.G hab
  have e₁ := w.hom a k h' (Or.inr hk') β
  have e₂ := w.hom b h k (Or.inl hk) β
  simp only [refinement_add, Pi.add_apply] at e
  omega

theorem homogeneous_gradient_vanishes {I I' : PolynomialElimination_2.Mat_100 (relation_term_degree j)} {β : B} (hI : PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β + c * p ^ j β < PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I' β)
    (J : PolynomialElimination_2.Mat_100 (relation_term_degree j)) : homogeneous_gradient_estimate w I J I' = 0 := by
  refine local_approximation_of_place_bounds (p := p) (Finsupp.lapply (R := preserves_product_and_polynomial p) I') (fun ε => ?_) J
  suffices hz : (w.U ε)⁻¹.1 * eigenvalue_valuation_eq_of_integral_left_mul ε (homogeneous_gradient_estimate w I) I' = 0 from (Units.mul_right_eq_zero _).1 hz
  refine endomorphism_eq_zero_of_blocks w.G fun h' h => ?_
  rw [← mul_assoc]
  by_cases hc : h β + c < h' β
  ·
    refine local_approximation_of_place_bounds (p := p) (mat_100 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h)) (fun ξ => ?_) I'
    have e := w.automorphy_factor_action ξ ε h h' β hc
    rw [gradient_shift_eq, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simpa only [local_correction_apply, Units.val_mul, mul_assoc] using e
  ·
    refine valuation_eigenvalue_image_mem (N := ⊥) (mat_100 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h) ∘ₗ Finsupp.lapply I') (fun J => ?_) ε
    by_contra eva_108
    have hne' : w.G.π h' * ((w.U ε)⁻¹.1 * homogeneous_gradient_estimate w I J I') * w.G.π h ≠ 0 := by rwa [← mul_assoc]
    obtain ⟨k, hk', hk⟩ := exists_intermediate_nonzero_block w.G hne'
    have e := valuation_approximation_add w hk β
    have hle := Nat.mul_le_mul_right (p ^ j β) ((le_of_projection_product_ne_zero w hk' β).trans (not_lt.1 hc))
    rw [add_mul] at hle
    omega

end Ari_102.Pri_101.prime_power_bound_condition.MultivariateSpecialization
