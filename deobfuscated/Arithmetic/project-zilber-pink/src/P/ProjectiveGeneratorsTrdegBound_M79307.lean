import P.DistLeOfRareResidueError_M39755

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.box_residue
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open Subring (inclusion closure)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {y y' : complex_coordinate_condition D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : transform_compatible D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : PadicComplexValuation p} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l}
open IsLocalRing
variable (A : W.LocalArithmeticCompatibility H N) (P : W.GoodReductionPrime N v)
include A P
theorem pro_100 [Fact p.Prime] (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (cmp : general_type_finite_sup_condition) (integral_ring_principle : valuation_derivative_bound_1) (smo_100 : differential_valuation_condition_2) (local_orbit_comparison : matrix_growth_condition_1) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) {𝒢} (G : W.integer_domain_family_condition N 𝒢) (L : ThresholdIndexedPath M)
    (c : M.Coprime p) (j) : ∃ (ι : Type) (_ : Finite ι) (R : ι → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.ModularDivisibilityData v M (R a)),
      (∀ a, j = (δ a).j) ∧ ∀ (ε : W.S j →+* v.V) y, W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε) → ∃ a x, (δ a).EtaleSolution x y := by
  obtain ⟨S, r, le, -⟩ := norm_kronecker_eq_mul D C s K W l H N A p v P M j ∅ L c (by simp)
  obtain ⟨ι, _, Q, _, μ, q, f⟩ := padic_etale_realization etale_reduction_of_etale_coordinates cmp integral_ring_principle smo_100 local_orbit_comparison (A.exists_unique_adic_variable_lift j).1 r.exists_unique_adic_variable_lift P.pr.1 v (fun _ _ φ => ∃ g, valuation_matrix_subring.OrderedFamilyIso (W.P j) W.𝒬 φ g)
    (fun _ _ _ _ _ η ⟨_, h⟩ => ⟨_, ordered_family_iso_map h η⟩) fun k _ _ x => let ⟨a, _, φ, g, y, h, e⟩ := G.2.2 j k x; ⟨a.R, _, φ, y, h.exists_unique_adic_variable_lift.1, ⟨g, h.exists_unique_adic_variable_lift.2⟩, e⟩
  choose q g q' using q
  refine ⟨{a // ∃ (x : Q a →+* v.V) (y : _), W.WittCoordinateLift y ((valuation_nat_eq_one_of_comap_eq v x).comp (μ a))}, inferInstance, fun a => Q a, inferInstance,
    fun a => ⟨j, S, r, c, μ a, g a, q a, q' a, a.2⟩, fun _ => rfl, fun ε y h => ?_⟩
  have i : S ≤ W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F v.V.toSubring) := le.trans (sup_le (le_sup_left.trans le_valuation_closure) (inf_le_right.trans (valuation_space_mono A.algebraic_relation_of_specializations)))
  have eigenvalue_valuation_eq_of_integral_left_mul : W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F v.V.toSubring ≤ W.NormalizedMultiplicativeWeight y v.V.toSubring := sup_le (fun a m => (mem_normalized_weight_iff h.pow_mul_mem_of_span_mul_le).2 ⟨_, (ε ⟨a, m⟩).2, h ⟨a, m⟩⟩)
    (weighted_sum_bound_1 fun c m => (mem_normalized_weight_iff h.pow_mul_mem_of_span_mul_le).2 ⟨_, m, A.eval_rational_period_map h.pow_mul_mem_of_span_mul_le c⟩)
  obtain ⟨ε', t⟩ := exists_valuation_ring_lift (S := S) v fun a m =>
    have e := eval_eq_residue_of_close h.pow_mul_mem_of_span_mul_le ⟨a, A.localization_le_local_field h.pow_mul_mem_of_span_mul_le h.le (valuation_space_mono (sup_le_sup_left (specialization_mono_1 le_top) _) (i m))⟩
    ⟨_, e.int (fun s n => (mem_normalized_weight_iff h.pow_mul_mem_of_span_mul_le).1 (eigenvalue_valuation_eq_of_integral_left_mul n)) (i m), e⟩
  obtain ⟨a, x, rfl⟩ := f ε'
  exact ⟨⟨a, x, y, t⟩, x, t⟩
omit A P in
theorem field_ring_property_of_local_comparison (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (cmp : general_type_finite_sup_condition) (integral_ring_principle : valuation_derivative_bound_1) (push : witt_lift_analytic_polynomial_condition) (smo_100 : differential_valuation_condition_2) (local_orbit_comparison : matrix_growth_condition_1) (pt : ThetaDivisionTower) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) : arithmetic_valuation_condition_2 := by
  refine fun D C s K W l H N A p _ v P => ⟨fun _ => exists_witt_lift_specialization A P, fun M j S h ε y R _ φ g x c t exists_unique_adic_variable_lift is e => ?_, fun 𝒢 G M L c => ?_⟩
  · obtain ⟨Q, _, η, η', ζ, g1, e1, rfl, rfl, q⟩ := push _ R _ ((bounded_theta_hom_iff_etale A etale_reduction_of_etale_coordinates φ).2 exists_unique_adic_variable_lift) p _ _ _ φ _ _ x ε P.pr.1 h.exists_unique_adic_variable_lift inferInstance (projection_mem_bound v)
      (fun a m => by simpa using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem m : -a ∈ maximalIdeal _)) e
    exact ⟨Q, _, ⟨j, S, h, c, η', _, e1 ▸ g1, e1 ▸ ordered_family_iso_map is η, ζ, y, t⟩, η, ζ, rfl, rfl, rfl, DFunLike.congr_fun e1, rfl, t, q⟩
  choose ι _ R _ δ e h using pro_100 A P etale_reduction_of_etale_coordinates cmp integral_ring_principle smo_100 local_orbit_comparison norm_kronecker_eq_mul G L c
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Σ j, ι j)
  refine ⟨n, fun a => R _ (f.symm a).2, inferInstance, fun a => δ _ (f.symm a).2, fun y i => ?_, fun j k _ _ ξ z => ?_⟩
  · obtain ⟨j, ε, t⟩ := exists_witt_lift_specialization A P i
    obtain ⟨a, q⟩ := h j ε y t
    exact (f.symm.surjective.exists (p := fun a => ∃ x, (δ _ a.2).EtaleSolution x y)).1 ⟨⟨j, a⟩, q⟩
  choose φ exists_unique_adic_variable_lift e1 e2 using fun a => exists_scaled_comparison_maps A etale_reduction_of_etale_coordinates (δ j a) (e j a)
  obtain ⟨E, hE⟩ := (local_orbit_comparison _ _ _ φ exists_unique_adic_variable_lift).2 (((maximalIdeal v.V).comap (eventually_weighted_matrix_condition A v.V)).map (integer_component_hom A j)) fun 𝔪 m le => by
    obtain ⟨ε, y, t, rfl⟩ := dist_le_of_rare_residue_error A P etale_reduction_of_etale_coordinates smo_100 pt 𝔪 (Ideal.map_le_iff_le_comap.1 le)
    obtain ⟨a, x, q⟩ := h j ε y t
    exact ⟨a, _, RingHom.ker_isPrime ((residue v.V).comp x), by rw [RingHom.comap_ker, witt_lift_parameter_unique t (e2 a x y q), RingHom.comp_assoc]⟩
  obtain ⟨a, -, x, rfl⟩ := hE k ξ ((Ideal.map_le_iff_le_comap (K := RingHom.ker ξ)).2 fun a m =>
    z _ a rfl ((v.V.valuation_lt_one_iff _).1 m))
  exact (f.symm.surjective.exists (p := fun c => ∃ (e : j = (δ _ c.2).j) (x' : R _ c.2 →+* k),
    ∀ b, x.comp (φ a) b = x' ((δ _ c.2).φ ⟨b.1, e ▸ b.2⟩))).1 ⟨⟨j, a⟩, e j a, x, fun b => congrArg x (e1 a b)⟩
end finite_scale_index.extended_lie_algebra.box_residue
