import P.ExistsHomogeneousOfBoundedPolynomial_M81382

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.uniformized_torsion_subgroup
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField IsLocalRing
open Subring (inclusion)
open valuation_matrix_subring (OrderedFamilyIso PeriodGrowthBounds)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {p : ℕ} [hp : Fact p.Prime] {v : PadicComplexValuation p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.ModularDivisibilityData v M R} {δ' : W.ModularDivisibilityData v M' R'} {a : AnalyticLocalSection v C s M} {b : AnalyticLocalSection v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : complex_coordinate_condition D.n ℝ} {α : transform_compatible D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem exists_algebraic_specialization_unit (tendsto_of_completion_fixed : modular_matrix_condition_9) (P : W.GoodReductionPrime N v) (h : BaseChangeCompatibility a δ ι) : ∃ x y E, a.power_series_evaluation_condition x y E :=
  let ⟨_, y, t⟩ := δ.pt; let ⟨x, _, E, u⟩ := on tendsto_of_completion_fixed P h t; ⟨x, y, E, u⟩
theorem finrank_adjoin_le_of_correspondence (A : W.LocalArithmeticCompatibility H N) (h : BaseChangeCompatibility a δ ι) {x} (t : a.power_series_evaluation_condition x y E) : ∃ k ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), E = k * W.E₀ := by
  obtain ⟨u, rfl⟩ := (h.on _ _ _).1 t
  exact ((A.fr δ.j y _ (WittCoordinateLift.exists_residue_specialization u δ.mul_mem_both.le)).2.1 _ (valuation_matrix_subring.ordered_family_iso_map_1 δ.iso (valuation_nat_eq_one_of_comap_eq v (x.comp ι)))).2
theorem exists_prime_le_of_derivative_det_not_mem (A : W.LocalArithmeticCompatibility H N) (P : W.GoodReductionPrime N v) (differentiability_of_modular_condition : smooth_continuity_condition_3) (is_adic_complete_of_cauchy_limits : valuation_height_condition_6) (exists_level_compatible_map : valuation_product_condition_3) (h : BaseChangeCompatibility a δ ι) : ∃ c ∈ W.local_section_set v 3, ∃ j : c.R ≃+* a.R,
    ∀ M' (δ' : W.ModularDivisibilityData v M' R) b ι' (e : a.R →+* AnalyticLocalSection.R b), BaseChangeCompatibility b δ' ι' → δ'.WeightedIrreducibilityBounds δ (.id R) → e.comp ι = ι' → SamePowerClasses b c (e.comp j.toRingHom) := by
  obtain ⟨δ₃, ⟨e, g, u⟩, -, k⟩ := (differentiability_of_modular_condition _ _ _ _ W _ H _ A p v P M R δ).1
  obtain ⟨c, j, h₃⟩ := is_adic_complete_of_cauchy_limits _ _ _ _ W _ H _ A p v P 3 R δ₃ _ ι h.cp
  refine ⟨c, pow_mul_mem_of_span_mul_le h₃, j.symm, ?_⟩
  rintro M' δ' b _ η h' ⟨e', g', u'⟩ rfl
  refine sta_101 A P exists_level_compatible_map h' h₃ (h_loc_230 := .id R) ⟨e.trans e', g.trans g', fun r => (u r).trans (u' _)⟩ (fun x y t => (k _ y).2 fun r => ?_)
    (RingHom.ext fun r => congrArg η (j.symm_apply_apply _))
  exact (congrArg (fun z => W.IntegralMatrixHypotheses y r (x z : ℂ)) (u' r)).mpr (t ⟨r.1, _⟩)

theorem box_divisibility_of_separation (tendsto_of_completion_fixed : modular_matrix_condition_9) (measure_polynomial_of_prime_valuation : theta_division_tower_for_conjugate_orders) (pt : ThetaDivisionTower) (commute_conj_iff : finite_place_condition_6) (differentiability_of_modular_condition : smooth_continuity_condition_3) (is_adic_complete_of_cauchy_limits : valuation_height_condition_6) (exists_level_compatible_map : valuation_product_condition_3) : exists_dvd_of_box_dimension := by
  intro D C s K W l H N A p hp v P 𝒢 _
  have T := differentiability_of_modular_condition _ _ _ _ W _ H _ A p v P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨R, _, δ, ι, h⟩ x
    exact (((T 3 R δ).2.1 (x.comp ι)).1 rfl).imp fun _ => exists_evaluation_of_etale_solution h
  · rintro M a ⟨R, _, δ, ι, h⟩
    haveI := δ.transfer_invariant_valuation_predicate.2.2
    exact ⟨(RingEquiv.ofBijective _ ((tendsto_of_completion_fixed p _ R _ hp.out δ.transfer_invariant_valuation_predicate).2 _ ι h.cp).2.2.1).symm.toMulEquiv.isDomain _, exists_algebraic_specialization_unit tendsto_of_completion_fixed P h⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    obtain ⟨c, m, j, k⟩ := exists_prime_le_of_derivative_det_not_mem A P differentiability_of_modular_condition is_adic_complete_of_cauchy_limits exists_level_compatible_map h
    exact ⟨δ.mul_mem_both.exists_finite_valuation_neighborhood.1.2.imp fun M' e => ⟨e, δ.eventually_distance_bound_of_rationality.coprime_dvd_left ⟨3, e.trans (mul_comm _ _)⟩⟩, c, m, j,
      k M δ a ι (.id _) h ⟨rfl, rfl, fun _ => rfl⟩ rfl⟩
  · rintro σ σ' M y₀ h_loc_24971 u₀ f e m₀ a ⟨R, _, δ, ι, h⟩
    obtain ⟨δ', cont_diff_at_smul_fderiv_apply, k'⟩ := (T M R δ).2.2.1 σ _ _ _ (bounded_polynomial_projection f e) m₀
    obtain ⟨b, j', h'⟩ := is_adic_complete_of_cauchy_limits _ _ _ _ W _ H _ A p v P M R δ' _ ι h.cp
    obtain ⟨c, m, j, k⟩ := exists_prime_le_of_derivative_det_not_mem A P differentiability_of_modular_condition is_adic_complete_of_cauchy_limits exists_level_compatible_map h'
    exact ⟨b, pow_mul_mem_of_span_mul_le h', j'.symm, ⟨c, m, j, k M δ' b _ (.id _) h' ⟨rfl, rfl, fun _ => rfl⟩ rfl,
      k M δ a ι j'.symm.toRingHom h cont_diff_at_smul_fderiv_apply (RingHom.ext fun r => j'.symm_apply_apply _)⟩, fun x y E y' u t m c => exists_evaluation_of_etale_solution h'
        (k' _ _ y y' u (etale_solution_of_power_series h t) (fun r => (e _).trans (congrArg (fun z => σ (x z)) (j'.symm_apply_apply _))) m c)⟩
  · rintro M M' a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x y E x' y' E' t t'
    obtain ⟨k, m, rfl⟩ := finrank_adjoin_le_of_correspondence A h t
    obtain ⟨k', m', rfl⟩ := finrank_adjoin_le_of_correspondence A h' t'
    obtain ⟨g, u, e⟩ := inv_mem_and_mul_inv m
    exact ⟨_, mul_mem m' u, by rw [← Matrix.mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]⟩
  · rintro σ σ' f e a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk t t₁ m m₁ transcendence_basis_specialization_step r r₁ w
    have c : ∀ {T : Type} [CommRing T] (g : transform_compatible s.N T) (z : T →+* v.V), g.map (valuation_nat_eq_one_of_comap_eq v (σ'.comp z)) = (g.map (valuation_nat_eq_one_of_comap_eq v z)).map σ :=
      fun g z => Matrix.ext fun _ _ => e _
    rw [((h.on _ _ _).1 t).2, ((h'.on _ _ _).1 t₁).2] at w
    rw [((h.on _ _ _).1 r).2, ((h'.on _ _ _).1 r₁).2, RingHom.comp_assoc ι, RingHom.comp_assoc ι', c, c]
    exact (commute_conj_iff _ _ _ _ W _ H _ A δ.j δ'.j σ d α β y y' u u₁ (exists_base_coordinates_of_galois_stable_line A.fin.1 hp.out.ne_zero P.pr.2.2.1 P.pr.2.2.2 (bounded_polynomial_projection f e)) hk m m₁ transcendence_basis_specialization_step).2.2.2 _ _ k
      (δ.mul_mem_both.le.trans (etale_solution_of_power_series h t).le) (δ'.mul_mem_both.le.trans (etale_solution_of_power_series h' t₁).le) w
  · rintro M a ⟨R, _, δ, ι, h⟩ c ⟨R', _, δ', ι', h'⟩ η g x y E o t
    have exists_invariant_of_bounded_degree : ∀ x y, (∃ E, c.power_series_evaluation_condition x y E) → δ.EtaleSolution ((x.comp η).comp ι) y := fun x y ⟨E, u⟩ => by
      obtain ⟨_, _, -, w, -⟩ := o.2.2.2 x y E u
      exact etale_solution_of_power_series h (trace_one_ne_zero_of_finite_extension y ▸ w)
    obtain ⟨x₀, y₀, E₀, t₀⟩ := exists_algebraic_specialization_unit tendsto_of_completion_fixed P h'
    obtain ⟨σ, bounded_polynomial_projection, e⟩ := (measure_polynomial_of_prime_valuation p v.V _ R' _ hp.out v.lt P.pr.2.2.1 δ'.transfer_invariant_valuation_predicate (x.comp ι')).2 _ ι' x₀ x h'.cp
    have k : ∀ (S : Subring W.F) (μ : S →+* c.R) (b : S) (q : Alg_100), b.1 = algebraMap _ _ q → W.WittCoordinateLift y₀ ((valuation_nat_eq_one_of_comap_eq v x₀).comp μ) →
        (x (μ b) : ℂ) = σ q := fun S μ b q hb u => (e _ (is_algebraic_map_of_rational hb μ)).trans (congrArg σ ((u b).lift_unique_of_jacobian (hb ▸ A.eval_rational_period_map u.pow_mul_mem_of_span_mul_le q)))
    have t := etale_solution_of_power_series h t
    obtain ⟨y₁, h_loc_5272, u, mk, cg⟩ := (δ.mul_mem_both.germ_rigidity_of_local_constancy σ).1 fun q m => (k _ ((η.comp ι).comp δ.lam) ⟨_, m⟩ q rfl (exists_invariant_of_bounded_degree _ _ ⟨_, t₀⟩)).symm.trans
      ((t ⟨_, m⟩).lift_unique_of_jacobian (A.eval_rational_period_map t.pow_mul_mem_of_span_mul_le q))
    have pt := fun j => (pt _ _ _ _ W _ H _ A j).2.2 v.V M
    obtain ⟨y', t'⟩ := (pt _ _ ((valuation_nat_eq_one_of_comap_eq v (x.comp ι')).comp δ'.lam) δ'.mul_mem_both).1 fun b q hb =>
      have := (δ'.mul_mem_both.germ_rigidity_of_local_constancy σ).2 (.inr bounded_polynomial_projection) _ b.2 _ _ _ q mk cg (hb ▸ A.eval_rational_period_map (C.wf _ _ _ _ mk).1 q)
      (k _ (ι'.comp δ'.lam) b q hb (etale_solution_of_power_series h' t₀)).trans (this.lift_unique_of_jacobian (hb ▸ A.eval_rational_period_map this.1 q))
    exact exists_evaluation_of_etale_solution h' (((pt _ _ _ δ'.mul_mem_both).2 _ _ t').2 (((pt _ _ _ δ.mul_mem_both).2 _ _ (exists_invariant_of_bounded_degree x y' (exists_evaluation_of_etale_solution h' t'))).1 t))

end finite_scale_index.extended_lie_algebra.uniformized_torsion_subgroup
