import P.RingConditionOfValuation_M54285

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.box_residue
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open Subring (inclusion closure)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {y y' : complex_coordinate_condition D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : transform_compatible D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : PadicComplexValuation p} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l}
variable {R Q : Type} [CommRing R] [CommRing Q] (δ : W.ModularDivisibilityData v M R)
theorem exists_ring_maps_with_nilpotent_images (r : W.EtaleChartExtension v.V M δ.j (δ.S.map Ψ.toRingHom)) (fx : ∀ a ∈ W.S δ.j, Ψ a = a) {x₀ : R →+* v.V}
    (h : ∀ a : δ.S, W.IntegralMatrixHypotheses y (Ψ a) (x₀ (δ.lam a))) : ∃ δ' : W.ModularDivisibilityData v M R, δ.WeightedIrreducibilityBounds δ' (.id R) ∧
      ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.IntegralMatrixHypotheses y (Ψ a) (x (δ.lam a))) → δ'.EtaleSolution x y := by
  have e : (δ.lam.comp (e721402 δ.S Ψ.toRingHom).symm.toRingHom).comp (inclusion r.le) = δ.φ := RingHom.ext fun a =>
    congrArg δ.lam (Subtype.ext (Ψ.injective ((map_symm_apply_1 (f := Ψ.toRingHom) _).trans (fx a a.2).symm)))
  have q : ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.IntegralMatrixHypotheses y (Ψ a) (x (δ.lam a))) →
      W.WittCoordinateLift y ((valuation_nat_eq_one_of_comap_eq v x).comp (δ.lam.comp (e721402 δ.S Ψ.toRingHom).symm.toRingHom)) := fun x y h a => by
    rw [← map_symm_apply_1 a]; exact h _
  exact ⟨⟨δ.j, _, r, δ.eventually_distance_bound_of_rationality, _, δ.g, e.symm ▸ δ.transfer_invariant_valuation_predicate, e.symm ▸ δ.iso, x₀, y, q _ _ h⟩, ⟨rfl, rfl, fun a => DFunLike.congr_fun e a⟩, q⟩
theorem is_algebraic_of_constant_image (μ : S →+* R) {b : S} {c : Alg_100} (e : b.1 = algebraMap _ _ c) : IsAlgebraic ℤ (μ b) :=
  ((isAlgebraic_algHom_iff S.subtype.toIntAlgHom S.subtype_injective).1 (e.symm ▸ ((isAlgebraic_algHom_iff (algebraMap Alg_100 ℂ).toIntAlgHom
    (algebraMap Alg_100 ℂ).injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (algebraic_number_is_algebraic c))).algHom (algebraMap Alg_100 W.F).toIntAlgHom :
      IsAlgebraic ℤ b.1)).algHom μ.toIntAlgHom
theorem padic_norm_le_of_dvd {n : ℕ} {t : Fin n → R} (g : GradedFractionGenerators p t) : ¬ (p : R) ∣ 1 := fun h =>
  ((Ideal.Quotient.isDomain_iff_prime _).1 g.2.2).ne_top (Ideal.span_singleton_eq_top.2 (isUnit_of_dvd_one h))
variable (A : W.LocalArithmeticCompatibility H N)
include A
theorem coordinate_lift_algebra_map {ε : S →+* ℂ} (h : W.WittCoordinateLift y ε) {b : S} {c : Alg_100} (e : b.1 = algebraMap _ _ c) : ε b = c := (h b).lift_unique_of_jacobian (e ▸ A.eval_rational_period_map h.pow_mul_mem_of_span_mul_le c)
variable (P : W.GoodReductionPrime N v) (measure_polynomial_of_prime_valuation : theta_division_tower_for_conjugate_orders)
include P measure_polynomial_of_prime_valuation
theorem sig (tendsto_of_completion_fixed : modular_matrix_condition_9) (x : R →+* v.V) : ∃ σ, DirectSumDecomposition v.V σ ∧ ∀ (b : δ.S) (c : Alg_100), b.1 = algebraMap _ _ c → (x (δ.lam b) : ℂ) = σ c := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨⟨R', _, ι, cp⟩, q⟩ := tendsto_of_completion_fixed p _ R _ P.pr.1 δ.transfer_invariant_valuation_predicate
  obtain ⟨x₁, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x₀ P.pr.2.2.1).exists
  obtain ⟨x₂, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x P.pr.2.2.1).exists
  obtain ⟨σ, c, e⟩ := (measure_polynomial_of_prime_valuation p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.transfer_invariant_valuation_predicate (x₁.comp ι)).2 R' ι x₁ x₂ cp
  exact ⟨σ, c, fun b c f => (e _ (is_algebraic_of_constant_image (ι.comp δ.lam) f)).trans (congrArg σ (coordinate_lift_algebra_map A h f))⟩
variable (pt : ThetaDivisionTower)
include pt
theorem up (η : R →+* Q) (g : GradedFractionGenerators p (η.comp δ.φ ∘ (W.P δ.j).t)) (r : Q) (n : ¬ (p : Q) ∣ r) :
    ∃ (x : Q →+* v.V) (y : _), δ.EtaleSolution (x.comp η) y ∧ IsUnit (x r) ∧ ∀ a, IsAlgebraic ℚ (x a : ℂ) := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨x, a, b, c⟩ := (measure_polynomial_of_prime_valuation p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.transfer_invariant_valuation_predicate x₀).1 Q η r g n
  obtain ⟨y, e⟩ := ((pt D C s K W l H N A δ.j).2.2 _ _ _ ((valuation_nat_eq_one_of_comap_eq v (x.comp η)).comp δ.lam) δ.mul_mem_both).1 fun b c' f =>
    (congrArg Subtype.val (c _ (is_algebraic_of_constant_image δ.lam f))).trans (coordinate_lift_algebra_map A h f)
  exact ⟨x, y, e, a, b⟩
omit A P in
theorem differentiability_of_modular_condition (tendsto_of_completion_fixed : modular_matrix_condition_9) : smooth_continuity_condition_3 := fun D C s K W l H N A p _ v P M R _ δ => by
  obtain ⟨x₀, y₀, h₀⟩ := δ.pt
  have L := δ.mul_mem_both.exists_finite_valuation_neighborhood.1
  have q := pt D C s K W l H N A δ.j
  refine ⟨⟨⟨δ.j, _, exists_etale_chart_extension A P, ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_right N)).symm, δ.φ, δ.g, δ.transfer_invariant_valuation_predicate, δ.iso,
    x₀, y₀, h₀.exists_residue_specialization δ.mul_mem_both.le⟩, ⟨rfl, rfl, fun _ => rfl⟩, rfl, fun _ _ => Iff.rfl⟩, fun x => ?_, fun σ z z' u h k => ?_,
    fun Q _ η g r n => let ⟨x, y, a, b, _⟩ := up δ A P measure_polynomial_of_prime_valuation pt η g r n; ⟨x, y, a, b⟩⟩
  · obtain ⟨σ, h, e⟩ := sig δ A P measure_polynomial_of_prime_valuation tendsto_of_completion_fixed x
    obtain ⟨y', u, k, c⟩ := exists_cone_evaluation_witness A (bounded_parameters_of_good_reduction A P h) h₀.pow_mul_mem_of_span_mul_le
    refine ⟨?_, fun y f => ⟨A.exi_103 (ε := x.comp δ.φ) f, ?_⟩⟩
    · rintro rfl
      exact (q.2.2 _ _ _ _ δ.mul_mem_both).1 fun b c' f => (e b c' f).trans (((δ.mul_mem_both.germ_rigidity_of_local_constancy σ).2 (.inr h) b b.2 _ _ _ _ k c
        (f ▸ A.eval_rational_period_map h₀.pow_mul_mem_of_span_mul_le c')).lift_unique_of_jacobian (f ▸ A.eval_rational_period_map (C.wf _ _ _ _ k).2.1 c'))
    obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (bounded_parameters_of_good_reduction A P h) k
    have r := etale_chart_extension_map A P δ.mul_mem_both h k t
    have fx : ∀ a ∈ W.S δ.j, Ψ a = a := agree_on_generated_set A (bounded_parameters_of_good_reduction A P h) t
    obtain ⟨y₁, g⟩ := (q.2.2 _ _ _ ((valuation_nat_eq_one_of_comap_eq v x).comp (δ.lam.comp (e721402 δ.S Ψ.toRingHom).symm.toRingHom)) r).1 fun b c' f =>
      (e _ (sq_le_sum_norm_pow_sq σ.symm c') (Ψ.injective ((map_symm_apply_1 b).trans (f.trans (t.cs _ c' (σ.apply_symm_apply _).symm).symm)))).trans
        (σ.apply_symm_apply _)
    have g' : ∀ a : δ.S, W.IntegralMatrixHypotheses y₁ (Ψ a) (x (δ.lam a)) := fun a => by
      have : W.IntegralMatrixHypotheses y₁ (Ψ a) (x (δ.lam ((e721402 δ.S Ψ.toRingHom).symm (e721402 δ.S _ a)))) := g (e721402 δ.S Ψ.toRingHom a)
      rwa [RingEquiv.symm_apply_apply] at this
    obtain ⟨γ, m, rfl⟩ := ((q.2.1 _).2 y y₁ f).1 fun a => fx a a.2 ▸ g' (inclusion δ.mul_mem_both.le a)
    have g2 := fun a => (A.integral_hypotheses_action_iff m f.pow_mul_mem_of_span_mul_le).2 (g' a)
    obtain ⟨δ', a, b⟩ := exists_ring_maps_with_nilpotent_images δ (Ψ := Ψ.trans (W.π (pairing_condition_of_abs_det_le γ.1)).toRingEquiv) (by
      have := etale_chart_extension_action A P r m
      rwa [pS, Subring.map_map] at this) (fun a n => (congrArg (W.π _) (fx a n)).trans (A.level_action_eq_self m n)) g2
    exact ⟨δ', a, b x y g2⟩
  · obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (bounded_parameters_of_good_reduction A P h) k
    have c : ∀ (x x' : R →+* v.V) y y' w, δ.EtaleSolution x y → (∀ r, (x' r : ℂ) = σ (x r)) → C.GaloisLevelCompatibility σ y y' w → ConjugatePeriodLattice M (w M) (u M) →
        ∀ a : δ.S, W.IntegralMatrixHypotheses y' (Ψ a) (x' (δ.lam a)) := fun x x' y y' w e f k c a =>
      (f _).symm ▸ (t.lv M L a).2 (δ.mul_mem_both.exists_finite_valuation_neighborhood.2.1 a.2) _ _ _ _ k c (e a)
    obtain ⟨x, y, e, -, f⟩ := up δ A P measure_polynomial_of_prime_valuation pt (.id R) δ.transfer_invariant_valuation_predicate 1 (padic_norm_le_of_dvd δ.transfer_invariant_valuation_predicate)
    obtain ⟨y', w, k', c'⟩ := exists_compatible_conjugate_point k L.1 L.2 e.pow_mul_mem_of_span_mul_le
    obtain ⟨δ', a, b⟩ := exists_ring_maps_with_nilpotent_images δ (etale_chart_extension_map A P δ.mul_mem_both h k t) (agree_on_generated_set A (bounded_parameters_of_good_reduction A P h) t) (c x ((σ.toRingHom.comp (valuation_nat_eq_one_of_comap_eq v x)).codRestrict v.V
      fun r => (h _ (f r)).2 (x r).2) y y' w e (fun _ => rfl) k' c')
    exact ⟨δ', a, fun x x' y y' w e f k c' => b _ _ (c x x' y y' w e f k c')⟩
end finite_scale_index.extended_lie_algebra.box_residue
