import P.ExplicitBounds_M91209
import P.ExistsUniformValuationBoundOfIsAlgebra_M81777
set_option autoImplicit false

namespace SmoothHypersurfaces_1
open w_arith.Hyperbolic_1

theorem is_adapted_family_of_polynomial_condition : weighted_frame_bombieri_lang_conjecture → is_adapted_family := by
  intro dom k E _ _ _ _ p M m j r x ξ t Δ Z X S commuting_span_involution_bound hX ind hS
  obtain ⟨lie_derivation_defects, ⟨P, component_mul_projection_apply, -, ker⟩, -⟩ := id commuting_span_involution_bound
  choose T hT using fun i => PolynomialSubstitution_17.exists_approx_of_decomposition_invariant (Module.Basis.ofVectorSpace k ℂ) (S i)
  have local_congruence_of_intertwining : (complexify_polynomial P).Monic := component_mul_projection_apply ▸ Z.monic
  have lifting_relation_term : ∀ g : MvPolynomial (Fin p) k, eval_section_at_point ξ t (Polynomial.C g) = MvPolynomial.aeval ξ g := fun g => Polynomial.eval₂_C _ _
  have padic_field_derivation : MvPolynomial.aeval ξ Δ ≠ 0 := fun z => by
    have d : complexify_polynomial P ∣ complexify_polynomial (Polynomial.C Δ) := Polynomial.map_dvd _ ((ker _).1 ((lifting_relation_term Δ).trans z))
    rw [← component_mul_projection_apply, show complexify_polynomial (Polynomial.C Δ) = Polynomial.C Z.scaled_ball_mean_le_integral from (Polynomial.map_C _).trans (congrArg _ lie_derivation_defects.symm)] at d
    have := Polynomial.natDegree_le_of_dvd d (Polynomial.C_ne_zero.2 Z.period_discriminant_ne_zero)
    rw [Polynomial.natDegree_C] at this
    exact Z.degree_pos.not_ge this
  obtain ⟨f, li⟩ := PolynomialSubstitution_17.finrank_add_one_of_cyclic_ker (K := ℂ) local_congruence_of_intertwining ξ t (fun U => (ker U).1) ind (fun i => (hS i).1.trans_eq (congrArg _ component_mul_projection_apply)) (fun a : Σ i, (T i).support => T a.1 a.2) fun i => by
    rw [hT i]
    exact sum_mem fun a m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, a, m⟩, rfl⟩)
  refine ⟨_, li, fun a b O hO => ?_⟩
  show ∃ l, O.valuation (eval_section_at_point ξ t (T (f a).1 (f a).2) * x b ^ m) ≤ O.valuation ((Fin.cons 1 ξ : Fin (p + 1) → E) l ^ j)
  generalize f a = u
  obtain ⟨i, a⟩ := u
  obtain ⟨B, hB⟩ := (hS i).2
  obtain ⟨l, h⟩ := dom k E (Fin (p + 1)) (T i).support p ξ t Δ Z (fun a => Module.Basis.ofVectorSpace k ℂ a) (fun a => T i a * X b ^ m)
    (fun l => Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j)) (|B| * (p + 1 : ℕ) ^ j) commuting_span_involution_bound
    ((Module.Basis.ofVectorSpace k ℂ).linearIndependent.comp _ Subtype.val_injective) (fun q hq => by
      have e1 : ∑ a : (T i).support, Module.Basis.ofVectorSpace k ℂ a * eval_nested_mv_polynomial (complexify_polynomial (T i a * X b ^ m)) q = eval_nested_mv_polynomial (S i) q * eval_nested_mv_polynomial (complexify_polynomial (X b)) q ^ m := by
        conv_rhs => rw [hT i, Finsupp.sum, ← Finset.sum_coe_sort, eval_nested_mv_polynomial, Polynomial.eval₂_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [PolynomialSubstitution_17.cont_diff_at_smul_fderiv_apply]
        simp only [eval_nested_mv_polynomial, complexify_polynomial, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, MvPolynomial.eval_C, mul_assoc]
      have e2 : ∀ g : MvPolynomial (Fin p) k, eval_nested_mv_polynomial (complexify_polynomial (Polynomial.C g : Polynomial (MvPolynomial (Fin p) k))) q = MvPolynomial.aeval q.1 g := fun g => by
        rw [eval_nested_mv_polynomial, complexify_polynomial, Polynomial.map_C, Polynomial.eval₂_C, MvPolynomial.eval_map]; rfl
      have spe_100 : MvPolynomial.aeval q.1 Δ = MvPolynomial.eval q.1 Z.scaled_ball_mean_le_integral := by rw [lie_derivation_defects, MvPolynomial.eval_map]; rfl
      beta_reduce
      rw [e1]
      refine (PolynomialSubstitution_17.norm_sq_mul_pow_le_sum_of_squares (x := fun b => eval_nested_mv_polynomial (complexify_polynomial (X b)) q) hq.2 (hB q hq) b).trans_eq (congrArg _ (Finset.sum_congr rfl fun l _ => ?_))
      beta_reduce
      rw [e2, map_mul, map_pow, map_pow, spe_100, PolynomialSubstitution_17.eventually_span_le_adjoin]) a O hO
  refine ⟨l, le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 padic_field_derivation)) m)⟩
  have e : eval_section_at_point ξ t (T i a * X b ^ m) = MvPolynomial.aeval ξ Δ ^ m * (eval_section_at_point ξ t (T i a) * x b ^ m) := by
    rw [mul_left_comm, ← mul_pow, ← hX b]
    exact (Polynomial.eval₂_mul _ _).trans (congrArg _ (Polynomial.eval₂_pow _ _ _))
  have h2 : O.valuation (eval_section_at_point ξ t (T i a * X b ^ m)) ≤ O.valuation (eval_section_at_point ξ t (Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j))) := h
  rw [e, lifting_relation_term, map_mul (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), PolynomialSubstitution_17.eventually_span_le_adjoin, map_mul O.valuation (_ ^ m), map_mul O.valuation (_ ^ m), map_pow O.valuation _ m] at h2
  exact h2

end SmoothHypersurfaces_1
