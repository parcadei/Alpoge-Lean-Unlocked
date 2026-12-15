import P.BihomogeneousAtlasHypotheses_M32477
import P.MapAevalEqZeroOfKerLe_M88632
import P.ExistsNormalizedGenericPoint_M76942

set_option autoImplicit false
open MvPolynomial ProjectiveVarieties_1.D.height_condition_finitely_generated_subfield

namespace ProjectiveVarieties_1.D

theorem atlas_polynomial_transfer : BihomogeneousAtlasHypotheses → finite_rational_specialization_values → absolute_value_field_hypothesis := by
  classical
  intro _ h_loc_1047 μ ι K _ _ _ s a ψ Γ T ac fg Y IntegralFieldRealization R h
  obtain ⟨U, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := SmoothHypersurfaces_1.NoetherianPrimeIdeals.exists_ring_model_of_galois_rat_func (Φ := fun P u => ∃ c : Finset Y, ∀ S, polynomial_specialization_sets_condition a ψ Γ T S → (∀ y ∈ S, IntegralFieldRealization y) → (∀ y ∈ S, ∀ Q ∈ P, aeval y Q = 0) →
    ∀ y ∈ S, aeval y u ≠ 0 → ∃ z ∈ c, R y z) fun E _ _ x t => by
      rcases h E x t with ⟨u, u0, k⟩ | ⟨p, τ, affine_lie_morphism_of_torsion_fixed, k⟩
      · exact ⟨u, u0, ∅, fun S _ pr sl y m n => (k y (sl y m) n (pr y m)).elim⟩
      obtain ⟨u₁, u₀, w, a0, a1, group_action_of_lie_data⟩ := h_loc_1047 μ ι K s a ψ Γ T ac fg E p x τ t affine_lie_morphism_of_torsion_fixed
      obtain ⟨u, u0, k⟩ := k u₀ w a1
      choose c hc using k
      refine ⟨u * (u₁ * u₀), by rw [map_mul]; exact mul_ne_zero u0 a0, group_action_of_lie_data.toFinset.biUnion c, fun S o pr sl y m n => ?_⟩
      rw [map_mul, mul_ne_zero_iff] at n
      obtain ⟨z, b, r⟩ := hc (fun i => aeval y (w i) / aeval y u₀) y (sl y m)
        (by rw [map_mul] at n ⊢; exact mul_ne_zero n.1 (right_ne_zero_of_mul n.2)) (pr y m) fun _ => rfl
      exact ⟨z, Finset.mem_biUnion.2 ⟨_, group_action_of_lie_data.mem_toFinset.2 ⟨S, o, sl, y, m, n.2, fun _ => rfl⟩, b⟩, r⟩
  choose! c hc using s2
  refine ⟨s1.toFinset.biUnion c, fun S o pr => ?_⟩
  obtain ⟨y, m, -⟩ := o.2 ⊤ fun t _ => ValuationSubring.mem_top t
  obtain ⟨L, _, k, integrable_fderiv_smul⟩ : ∃ (L : Type) (_ : Field L) (k : MvPolynomial μ K →+* L), Function.Injective k :=
    ⟨FractionRing (MvPolynomial μ K), inferInstance, algebraMap _ _, IsFractionRing.injective _ _⟩
  have := ((k.comp C).charZero_iff (k.comp C).injective).1 inferInstance
  have e : ∀ Q : MvPolynomial ι ℚ, aeval (fun i => k (G a y (X i))) Q = k (G a y Q) := fun Q => DFunLike.congr_fun
    (ringHom_ext' (f := (aeval fun i => k (G a y (X i)) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom) (g := k.comp (G a y)) (RingHom.ext_rat _ _)
      fun i => aeval_X (R := ℚ) (fun i => k (G a y (X i))) i) Q
  obtain ⟨q, minpoly_eq_of_monic_irreducible, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := mul_vec_eq_zero_of_det_ne_zero L fun i => k (G a y (X i))
  simp only [e, ne_eq, map_eq_zero_iff k integrable_fderiv_smul] at bracket_quadratic_form_le definable_formula_exists_arrays
  obtain ⟨γ, g, n⟩ := not_forall₂.1 (mt (exists_linear_map_of_period_uniformization ac.dense) definable_formula_exists_arrays)
  obtain ⟨z, b, r⟩ := hc q minpoly_eq_of_monic_irreducible S o pr (fun y' m' Q u => ((o.1 y m).2 y' m').elim fun δ d =>
    (congrArg (aeval · Q) d).trans ((ev a y δ Q).symm.trans ((congrArg _ (bracket_quadratic_form_le Q u)).trans (map_zero _)))) _ ((o.1 y m).1 γ g) ((ev a y _ _).symm.trans_ne n)
  exact ⟨_, (o.1 y m).1 γ g, z, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 minpoly_eq_of_monic_irreducible, b⟩, r⟩

end ProjectiveVarieties_1.D
