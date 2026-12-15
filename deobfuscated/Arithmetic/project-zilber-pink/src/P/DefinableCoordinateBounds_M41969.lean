import P.ArithmeticValuationConditionHolds_M06449
import P.ExistsUniversalSupportPolynomial_M28581
import P.IsDependentOverSetMono_M79974

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K.ValuedSubfields_1
open MvPolynomial PolynomialMethods.AckermannBounds_1

theorem definable_coordinate_bounds (K : Type) [Field K] : power_series_evaluation_condition K fun α β _ _ R => ∀ (a : α) (b : β), dependent_automorphy_entries K R a → ArithmeticProjectorData K R a b → dependent_automorphy_entries K (A 1 R) b := by
  intro α β _ _ R g n _ a b h r j
  obtain ⟨P, s, e, t, e'⟩ := r j
  have l : R + 2 ≤ exists_uniform_valuation_bound_of_is_algebraic R := (Nat.le_mul_self _).trans (reduced_gram_coordinate_bound R)
  have q := zero_free_polydisc_bind_1 (σ := Unit) (τ := WeightedAutomorphyFactor.ι K α ⊕ Unit) (R := exists_uniform_valuation_bound_of_is_algebraic R) (f := Sum.elim (fun i => C (WeightedAutomorphyFactor.e (K := K) a i)) X) (T := P)
    (by simp; omega) (by unfold smooth_transition_chain_rule at n; simp; omega) (by omega)
    (Sum.forall.2 ⟨fun i => zero_free_polydisc_const (is_dependent_over_set_mono_1 (h i) (translated_subobject_le R)), zero_free_polydisc_variable (by omega)⟩) (closed_projective_embedding_mono s (translated_subobject_le R))
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := exists_universal_support_polynomial (bind₁ (Sum.elim (fun i => C (WeightedAutomorphyFactor.e (K := K) a i)) X) (P : MvPolynomial (WeightedAutomorphyFactor.ι K α ⊕ Unit) K))
  have v : ∀ u : K, p.eval u = ev (a, u) P := fun u => (projection_eq_of_bracket_eq_zero u).trans ((eval₂Hom_bind₁ _ _ _ _).trans
    (congrArg (eval₂Hom _ · P) (funext (Sum.forall.2 ⟨fun i => eval₂Hom_C _ _ _, fun i => eval₂Hom_X' _ _ _⟩))))
  have := dependent_of_aeval_eq_zero ((show 2 ≤ exists_uniform_valuation_bound_of_is_algebraic R by omega).trans (le_iterate_bounded_step 28 _)) (fun z => e' (by rw [← v, z, Polynomial.eval_zero])) (p1.trans q.1)
    (fun i => p2 i ▸ q.2 _) ((v _).trans e)
  rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply] at this
  exact is_dependent_over_set_mono_1 this (special_linear_small_rank g)
theorem chain_of_injective_reindexing {R : ℕ} {z : ℂ} (l : 2 ≤ R) (h : is_dependent_over_set R z) : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[4] (exists_uniform_valuation_bound_of_is_algebraic^[4] R)) z.re :=
  dependent_of_injective_map Complex.ofRealHom ((of_real_re_apply_eq_of_star_eq z).symm.subst (motive := is_dependent_over_set _) (dependent_mul (dependent_add_1 h (dependent_map _ h) l)
    (is_dependent_over_set_mono_1 (dependent_inv (exists_int_eq_coordinate (by simpa using Int.ofNat_le.2 l) (by omega))) (le_iterate_bounded_step 4 R)) (l.trans (le_iterate_bounded_step 4 R))))
theorem weighted_vanishing_transfer : local_valuation_condition_9 := ⟨definable_coordinate_bounds ℂ, definable_coordinate_bounds ℝ, fun R z g => by
  have l : 2 ≤ R := by unfold ContainsSpecialLinear_1 at g; omega
  have i : is_dependent_over_set R Complex.I := block_inclusions_transpose_recover l
  refine ⟨fun h => Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun h => ?_⟩
  · have := chain_of_injective_reindexing l h
    rw [← Function.iterate_add_apply] at this
    exact is_dependent_over_set_mono_1 this (special_linear_small_rank g)
  · have := chain_of_injective_reindexing (l.trans (le_iterate_bounded_step 4 R)) (dependent_mul h (dependent_map (starRingEnd ℂ) i) l)
    rw [← normalized_joint_value_eq, ← Function.iterate_add_apply, ← Function.iterate_add_apply] at this
    exact is_dependent_over_set_mono_1 this (special_linear_small_rank g)
  · have := dependent_add_1 (is_dependent_over_set_mono_1 (dependent_map Complex.ofRealHom (h (0 : Fin 2))) (le_iterate_bounded_step 4 R))
      (dependent_mul (dependent_map Complex.ofRealHom (h (1 : Fin 2))) i l) (l.trans (le_iterate_bounded_step 4 R))
    rw [← Function.iterate_add_apply] at this
    exact is_dependent_over_set_mono_1 ((Complex.re_add_im z).subst (motive := is_dependent_over_set _) this) (special_linear_small_rank g)⟩

end PolynomialMethods.K.ValuedSubfields_1
