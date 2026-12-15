import P.LiftWittPolynomials_M08444
import P.MapAevalInt_M86298

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff exists_integral_lift_of_integer augmented_witt_coordinate augmented_witt_coordinates exists_nonzero_integer_specialization augmented_witt_vector augmented_variable_hom adjoint_relation_of_comparison augmented_witt_coordinate_formula augmented_witt_coordinates_eq augmented_witt_coordinates_apply truncate_augmented_witt_coordinate
  exists_integer_specialization_of_pos specialization_var_of_ne augmented_witt_vector_identity)

namespace is_polynomial_identity

variable {ι : Type} {s : ℕ}

theorem eval_augmented_variable_sum {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S) (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) (pt : augmented_variable_index ι Unit s → S)
    (b : ℕ → S) (hb : ∀ k, b k * pt aeval_sum_eq_zero_iff ^ k = 1) :
    eval₂ f (fun l => pt (Sum.inl l) * b (w l)) U = b E * eval₂ f pt (weighted_homogenization (s := s) w E U) := by
  classical
  have h1 : pt aeval_sum_eq_zero_iff * b 1 = 1 := by rw [mul_comm, ← pow_one (pt aeval_sum_eq_zero_iff), hb]
  have hu : IsUnit (pt aeval_sum_eq_zero_iff) := ⟨⟨pt aeval_sum_eq_zero_iff, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [weighted_homogenization, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ E := hE a ha
  have hm : ∀ i, b (w i) ^ (a i) * pt aeval_sum_eq_zero_iff ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt aeval_sum_eq_zero_iff ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b E * pt aeval_sum_eq_zero_iff ^ (E - Finsupp.weight w a) * pt aeval_sum_eq_zero_iff ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b E * pt aeval_sum_eq_zero_iff ^ (E - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X, eval₂_monomial,
    eval₂_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem witt_map_polynomial_hom (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    {σ τ : Type} (g : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) :
    (WittVector.map (p := p) g.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map (C : K →+* MvPolynomial τ K) := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  simp only [RingHom.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact g.commutes _

end is_polynomial_identity

open is_polynomial_identity in
theorem witt_eval_coeff_identity : is_polynomial_identity := by
  intro ι κ _ _ n s k hn τ u p _ ρ E hE i j hj
  constructor
  · have trace_bound_of_entry_bounds : ∀ x y : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply trace_bound_of_entry_bounds
    have h_loc_24996 : ∀ l : ι, WittVector.truncate n (WittVector.map (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ).toRingHom
        (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l)) =
        WittVector.truncate n (augmented_witt_coordinates (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl l)) *
          WittVector.truncate n (augmented_witt_coordinate (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (exists_integral_lift_of_integer n k τ l)) := by
      intro l
      rw [← map_mul, augmented_witt_coordinate_formula]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [exists_universal_support_polynomial, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, augmented_variable_hom, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ).toRingHom
          (lift_witt_polynomials p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n (augmented_witt_coordinates (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl l)) *
              WittVector.truncate n (augmented_witt_coordinate (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (exists_integral_lift_of_integer n k τ l))) (ρ i) := by
          rw [lift_witt_polynomials, eval₂_comp_left, eval₂_comp_left, witt_map_polynomial_hom]
          simp only [Function.comp_def, h_loc_24996]
      _ = WittVector.truncate n (augmented_witt_coordinate (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (E i)) *
            eval₂ ((WittVector.truncate n).comp (WittVector.map C))
              (⇑(WittVector.truncate n) ∘ augmented_witt_coordinates (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n)
              (weighted_homogenization (s := s) (exists_integral_lift_of_integer n k τ) (E i) (ρ i)) :=
          eval_augmented_variable_sum _ (exists_integral_lift_of_integer n k τ) (E i) (ρ i) (hE i)
            (⇑(WittVector.truncate n) ∘ augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n)
            (fun transfer_of_algebraic_independent_images => WittVector.truncate n (augmented_witt_coordinate p (PrimeLocalAnalysis.padic_matrix_set_transform p) n transfer_of_algebraic_independent_images))
            (fun transfer_of_algebraic_independent_images => by
              simp only [Function.comp_apply, augmented_witt_coordinates_eq]
              exact truncate_augmented_witt_coordinate p n hn transfer_of_algebraic_independent_images)
      _ = _ := by rw [map_mul, eval₂_comp_left]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n))).coeff m = 0 := by
      intro m h
      exact WittVector.one_coeff_eq_of_pos p _ m h
    have hd : ∀ m, (1 : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n))).coeff m = 0 ∨
        (augmented_witt_vector (ι := ι) (φ := Unit) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (augmented_witt_vector_identity p _ n)
      · exact Or.inl (h1 m h)
    have is_unit_of_matrix_base_change : ∀ l : augmented_variable_index ι Unit s, WittVector.map (exists_nonzero_integer_specialization (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn).toRingHom
        (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι Unit s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) = augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [augmented_witt_coordinate_formula]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact specialization_var_of_ne _ n hn _ (fun h => by
            have := congrArg (fun v : RelationTerm (fun _ : augmented_variable_index ι Unit s => n) => v.1.1) h
            simp [aeval_sum_eq_zero_iff, adjoint_relation_of_comparison] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + augmented_witt_vector p (PrimeLocalAnalysis.padic_matrix_set_transform p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        simp only [exists_universal_support_polynomial, augmented_witt_vector, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact exists_integer_specialization_of_pos _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact specialization_var_of_ne _ n hn _ (fun h => by
              have := congrArg (fun v : RelationTerm (fun _ : augmented_variable_index ι Unit s => n) => v.1.2) h
              simp [adjoint_relation_of_comparison] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [augmented_witt_coordinates_apply]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact specialization_var_of_ne _ n hn _ (fun h => by
            have := congrArg (fun v : RelationTerm (fun _ : augmented_variable_index ι Unit s => n) => v.1.1) h
            simp [aeval_sum_eq_zero_iff, adjoint_relation_of_comparison] at this)
        · rw [dif_neg hm, map_zero]
    have hr : lift_witt_polynomials p n (relativeLogHeight_1 (s := s) n k τ E ρ u) (Sum.inl i) =
        eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι Unit s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
          (weighted_homogenization (s := s) (exists_integral_lift_of_integer n k τ) (E i) (ρ i)) := rfl
    have hc : exists_nonzero_integer_specialization (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn ((lift_witt_polynomials p n (relativeLogHeight_1 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (exists_nonzero_integer_specialization (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn).toRingHom
          (lift_witt_polynomials p n (relativeLogHeight_1 (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, witt_map_polynomial_hom]
    simp only [Function.comp_def, is_unit_of_matrix_base_change]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
