module

public import P.PolynomialAtlasHypotheses_M31764
public import P.ContDiffAtSmulFderivApply_M14023

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.MultivariateSpecialization
open Fin_101 int_102 MvPolynomial

section augmented_atlas_filtration
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type} (G : MonodromySubspaceConditions M ι)

theorem double_support_expansion (t : M.toint_102.admissible_endomorphisms) :
    t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul, mul_one]

theorem endomorphism_eq_zero_of_blocks {t : M.toint_102.admissible_endomorphisms} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [double_support_expansion G t]
  simp [h]

theorem exists_intermediate_nonzero_block {a b : M.toint_102.admissible_endomorphisms} {h' h : ι} (eva_108 : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h =
      ∑ k ∈ G.π.support, G.π h' * a * G.π k * (G.π k * b * G.π h) := by
    conv_lhs => rw [← mul_one a, ← h1]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← G.idem k]
    simp only [mul_assoc]
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ eva_108)
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem frame_matrix_intertwine {t : M.toint_102.admissible_endomorphisms} {S S' : Set ι}
    (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.thi_100 S = G.thi_100 S' * t := by
  classical
  have key : ∀ (s : Set ι) i, G.thi_100 (s ∩ {i}) = if i ∈ s then G.π i else 0 := by
    intro s i
    split_ifs with hi
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hi), G.frame_matrix_singleton]
    · rw [Set.inter_singleton_eq_empty.2 hi]
      simp [MonodromySubspaceConditions.thi_100, Finsupp.sum]
  refine sub_eq_zero.1 (endomorphism_eq_zero_of_blocks G fun i' i => ?_)
  have e1 : G.thi_100 S * G.π i = if i ∈ S then G.π i else 0 := by
    rw [← G.frame_matrix_singleton i, G.frame_matrix_mul, key, G.frame_matrix_singleton]
  have e2 : G.π i' * G.thi_100 S' = if i' ∈ S' then G.π i' else 0 := by
    rw [← G.frame_matrix_singleton i', G.frame_matrix_mul, Set.inter_comm, key, G.frame_matrix_singleton]
  have e : G.π i' * (t * G.thi_100 S - G.thi_100 S' * t) * G.π i =
      G.π i' * t * (G.thi_100 S * G.π i) - G.π i' * G.thi_100 S' * t * G.π i := by
    simp only [mul_sub, sub_mul, mul_assoc]
  have := hS i' i
  rw [e, e1, e2]
  split_ifs <;> simp_all
end augmented_atlas_filtration

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : Fin_101.{0} (preserves_product_and_polynomial p)} {c : ℕ}
  (w : SubobjectIntervalQuotient M j c)

abbrev mat_100 (l r : M.toint_102.admissible_endomorphisms) : M.toint_102.admissible_endomorphisms →ₗ[preserves_product_and_polynomial p] M.toint_102.admissible_endomorphisms :=
  LinearMap.mulRight (preserves_product_and_polynomial p) r ∘ₗ LinearMap.mulLeft (preserves_product_and_polynomial p) l

theorem local_correction_apply (l r a : M.toint_102.admissible_endomorphisms) : mat_100 l r a = l * a * r := rfl

theorem le_of_projection_product_ne_zero {ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)} {h h' : B → ℕ}
    (eva_108 : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  refine eva_108 ?_
  rw [show (w.U ε)⁻¹.1 = eigenvalue_valuation_eq_of_integral_left_mul ε w.homogeneous_coeff_of_weighted_homogeneous from w.inv_eq ε, ← local_correction_apply, ← Submodule.mem_bot (preserves_product_and_polynomial p)]
  refine valuation_eigenvalue_image_mem _ (fun I => ?_) ε
  rw [Submodule.mem_bot, local_correction_apply]
  by_contra hI
  have := w.hom I h h' (Or.inr hI) β
  have hp : 0 < p ^ j β := pow_pos (Fact.out : p.Prime).pos _
  nlinarith [not_le.1 hlt]

def homogeneous_gradient_estimate (I : PolynomialElimination_2.Mat_100 (relation_term_degree j)) :
    PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ M.toint_102.admissible_endomorphisms :=
  ∑ a ∈ w.homogeneous_coeff_of_weighted_homogeneous.support, ∑ b ∈ w.co.support,
    shift p a (monomial (b + I) (1 : preserves_product_and_polynomial p)) (w.homogeneous_coeff_of_weighted_homogeneous a * w.co b)

theorem gradient_shift_eq (I : PolynomialElimination_2.Mat_100 (relation_term_degree j)) (ξ ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) :
    eigenvalue_valuation_eq_of_integral_left_mul ξ (eigenvalue_valuation_eq_of_integral_left_mul ε (homogeneous_gradient_estimate w I)) = aeval_preserves_congruence (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [homogeneous_gradient_estimate, map_sum, translate_polynomial_eval_smul, aeval_preserves_congruence, complex_coordinate_components, PolynomialElimination_2.val, Finsupp.sum, Finset.sum_mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, smul_smul,
    show monomial (b + I) (1 : preserves_product_and_polynomial p) = monomial b 1 * monomial I 1 by rw [monomial_mul, one_mul],
    map_mul]
  ring_nf

theorem valuation_approximation_add {I J I' : PolynomialElimination_2.Mat_100 (relation_term_degree j)} {h h' : B → ℕ}
    (eva_108 : w.G.π h' * homogeneous_gradient_estimate w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β =
      h β * p ^ j β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I' β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p J β := by
  simp only [homogeneous_gradient_estimate, Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul] at eva_108
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hs : shift p a (monomial (b + I) (1 : preserves_product_and_polynomial p)) (w.homogeneous_coeff_of_weighted_homogeneous a * w.co b) J I' ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hb
    exact hb rfl
  have e := congrFun (valuation_weight_add hs) β
  rw [refinement_add] at e
  simp only [Pi.add_apply] at e
  rw [twisted_shift_apply, mul_smul_comm, smul_mul_assoc] at hb
  obtain ⟨k, h1, h2⟩ := exists_intermediate_nonzero_block w.G (right_ne_zero_of_smul hb)
  have := w.hom a k h' (Or.inr h1) β
  have := w.hom b h k (Or.inl h2) β
  linarith

theorem homogeneous_gradient_vanishes {I I' : PolynomialElimination_2.Mat_100 (relation_term_degree j)} {β : B}
    (hI : PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β + c * p ^ j β < PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I' β)
    (J : PolynomialElimination_2.Mat_100 (relation_term_degree j)) : homogeneous_gradient_estimate w I J I' = 0 := by
  have key : ∀ ε, (eigenvalue_valuation_eq_of_integral_left_mul ε (homogeneous_gradient_estimate w I)) I' = 0 := fun ε => by
    refine (Units.mul_right_eq_zero (w.U ε)⁻¹).1 (endomorphism_eq_zero_of_blocks w.G fun h' h => ?_)
    by_cases hc : h β + c < h' β
    · refine local_approximation_of_place_bounds (p := p)
        (mat_100 (w.G.π h') (w.G.π h) ∘ₗ .mulLeft (preserves_product_and_polynomial p) (w.U ε)⁻¹.1) (fun ξ => ?_) I'
      show w.G.π h' * (_ * eigenvalue_valuation_eq_of_integral_left_mul ξ _) * w.G.π h = 0
      rw [gradient_shift_eq, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← Units.val_mul, ← mul_assoc,
        w.automorphy_factor_action ξ ε h h' β hc, smul_zero]
    · refine (Submodule.mem_bot _).1 (valuation_eigenvalue_image_mem (mat_100 (w.G.π h') (w.G.π h) ∘ₗ
        .mulLeft (preserves_product_and_polynomial p) (w.U ε)⁻¹.1 ∘ₗ Finsupp.lapply I') (fun J' => ?_) ε)
      refine (Submodule.mem_bot _).2 (by_contra fun eva_108 => ?_)
      obtain ⟨k, h1, h2⟩ := exists_intermediate_nonzero_block w.G eva_108
      have e1 := Nat.mul_le_mul_right (p ^ j β) (le_of_projection_product_ne_zero w h1 β)
      have e2 := Nat.mul_le_mul_right (p ^ j β) (not_lt.1 hc)
      have := valuation_approximation_add w h2 β
      rw [add_mul] at e2
      linarith
  exact local_approximation_of_place_bounds (p := p) (Finsupp.lapply (R := preserves_product_and_polynomial p) I') key J

end Ari_102.Pri_101.prime_power_bound_condition.MultivariateSpecialization
