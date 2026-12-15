import P.ProjectiveGeneratorsTrdegBound_M34195
import P.ExistsResidueSpecialization_M35742
import P.ExistsMonicDivisionDegreeBound_M94665

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.uniformized_torsion_subgroup
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField IsLocalRing
open Subring (inclusion)
open valuation_matrix_subring (OrderedFamilyIso PeriodGrowthBounds)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {p : ℕ} [hp : Fact p.Prime] {v : PadicComplexValuation p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.ModularDivisibilityData v M R} {δ' : W.ModularDivisibilityData v M' R'} {a : AnalyticLocalSection v C s M} {b : AnalyticLocalSection v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : complex_coordinate_condition D.n ℝ} {α : transform_compatible D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem pow_mul_mem_of_span_mul_le (h : BaseChangeCompatibility a δ ι) : a ∈ W.local_section_set v M := ⟨R, _, δ, ι, h⟩
theorem etale_solution_of_power_series (h : BaseChangeCompatibility a δ ι) {x} (t : a.power_series_evaluation_condition x y E) : δ.EtaleSolution (x.comp ι) y := ((h.on _ _ _).1 t).1
theorem exists_evaluation_of_etale_solution (h : BaseChangeCompatibility a δ ι) {x : a.R →+* v.V} (t : δ.EtaleSolution (x.comp ι) y) : ∃ E, a.power_series_evaluation_condition x y E := ⟨_, (h.on _ _ _).2 ⟨t, rfl⟩⟩
theorem lift (tendsto_of_completion_fixed : modular_matrix_condition_9) (h : BaseChangeCompatibility a δ ι) {T : Type} [CommRing T] (c : FilteredCoefficientConditions p T) (f : R →+* T) : ∃! f' : a.R →+* T, f'.comp ι = f :=
  ((tendsto_of_completion_fixed p _ R _ hp.out δ.transfer_invariant_valuation_predicate).2 _ ι h.cp).2.2.2.2.1 T f c
theorem paired_splitting_comparison (tendsto_of_completion_fixed : modular_matrix_condition_9) (h : BaseChangeCompatibility a δ ι) {T : Type} [CommRing T] (c : FilteredCoefficientConditions p T) {f f' : a.R →+* T} (e : f.comp ι = f'.comp ι) : f = f' :=
  (lift tendsto_of_completion_fixed h c _).unique e rfl
theorem on (tendsto_of_completion_fixed : modular_matrix_condition_9) (P : W.GoodReductionPrime N v) (h : BaseChangeCompatibility a δ ι) {x₀} (t : δ.EtaleSolution x₀ y) : ∃ x, x.comp ι = x₀ ∧ ∃ E, a.power_series_evaluation_condition x y E := by
  obtain ⟨x, rfl, -⟩ := lift tendsto_of_completion_fixed h P.pr.2.2.1 x₀
  exact ⟨x, rfl, exists_evaluation_of_etale_solution h t⟩
omit hp in
def push (δ : W.ModularDivisibilityData v M R) (η : R →+* R') (transfer_invariant_valuation_predicate : GradedFractionGenerators p (η ∘ δ.φ ∘ (W.P δ.j).t)) (x : R' →+* v.V) (t : δ.EtaleSolution (x.comp η) y) : W.ModularDivisibilityData v M R' :=
  ⟨δ.j, δ.S, δ.mul_mem_both, δ.eventually_distance_bound_of_rationality, η.comp δ.lam, δ.g.map η, transfer_invariant_valuation_predicate, valuation_matrix_subring.ordered_family_iso_map_1 δ.iso η, x, y, t⟩
omit hp in
theorem subgroup_inclusion_of_action {O} {S T : Subring W.F} (o : W.NumberFieldGenerationBounds O M i S) (z : W.action_mem_iff (W.Z O i) ≤ T) (l : S ≤ W.action_mem_iff T) : S ≤ T := by
  obtain ⟨-, -, k, -, com_109, coordinate_evaluation_condition, op⟩ := o
  obtain ⟨n, u⟩ := op 1 (one_mem _)
  have := cartier_operator_inverse (z (IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)))
    (closure_mono_of_le (sup_le l ((le_sup_left.trans (le_valuation_closure.trans z)).trans le_valuation_closure)) coordinate_evaluation_condition)
  exact fun a m => (op a m).elim fun _ u => cancel_invertible_power com_109 this (z u)
omit hp in
theorem subspace_le_valuation_weight {S : Subring W.F} {ε : S →+* v.V} (t : W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε)) : S ≤ W.NormalizedMultiplicativeWeight y v.V.toSubring := fun a m =>
  (mem_normalized_weight_iff t.pow_mul_mem_of_span_mul_le).2 ⟨_, (ε _).2, t ⟨a, m⟩⟩
omit hp in
theorem exists_homogeneous_of_bounded_polynomial (smo_100 : differential_valuation_condition_2) {𝒢} (ok : W.integer_domain_family_condition N 𝒢) (ε : W.S j →+* v.V) : ∃ (R : Type) (_ : CommRing R) (φ : W.S j →+* R) (g : transform_compatible s.N R)
    (x : R →+* v.V), φ.Etale ∧ OrderedFamilyIso (W.P j) W.𝒬 φ g ∧ x.comp φ = ε := by
  haveI := residue_field_is_alg_closed_1 v.V
  obtain ⟨a, -, φ, g, z, h, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
  obtain ⟨x, u, -⟩ := (smo_100 _ _ φ h.exists_unique_adic_variable_lift.1).1 v.V ε z e
  exact ⟨_, _, φ, g, x, h.exists_unique_adic_variable_lift.1, h.exists_unique_adic_variable_lift.2, u.1⟩
theorem eventually_distance_bound_of_rationality (P : W.GoodReductionPrime N v) (c : M.Coprime p) : ThresholdIndexedPath (3 * M) ∧ (3 * M).Coprime p :=
  ⟨⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => hp.out.ne_one (by simpa [e] using c)), dvd_mul_right _ _⟩,
    .mul_left ((hp.out.coprime_iff_not_dvd.2 fun u => P.pr.2.1 (u.mul_right N)).symm) c⟩
variable (A : W.LocalArithmeticCompatibility H N)
include A
omit hp
theorem specialization_le_weight (m : y ∈ D.X) {O} : algebraic_relation_of_cofinite_specializations W.F O ≤ W.NormalizedMultiplicativeWeight y O := weighted_sum_bound_1 fun c u => (mem_normalized_weight_iff m).2 ⟨_, u, A.eval_rational_period_map m c⟩
theorem local_action_le_weight (c : ScaledLaurentMonomialData v C i y) : W.action_mem_iff (W.Z v.V.toSubring i) ≤ W.NormalizedMultiplicativeWeight y v.V.toSubring := fun a m =>
  have e := eval_eq_residue_of_close c.1 ⟨a, ((A.reg y c.1 i).1 c.2.1).2 (valuation_space_mono (coordinate_ring_mono le_top) m)⟩
  (mem_normalized_weight_iff c.1).2 ⟨_, e.int (fun _ u => (mem_normalized_weight_iff c.1).1 (generated_space_le_of_mem (specialization_le_weight A c.1) (fun l => (mem_normalized_weight_iff c.1).2 ⟨_, c.2.2.1 l, A.integral_matrix_of_theta_ratio c.1 c.2.1 l⟩) u)) m, e⟩
theorem modular_phi_etale (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (δ : W.ModularDivisibilityData v M R) : δ.φ.Etale := ((etale_reduction_of_etale_coordinates _ _ _ (A.exists_unique_adic_variable_lift δ.j).1).2.2.2.1 R δ.φ).1.1 δ.transfer_invariant_valuation_predicate.1
theorem modular_lambda_etale (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (δ : W.ModularDivisibilityData v M R) : δ.lam.Etale :=
  ((etale_reduction_of_etale_coordinates _ _ _ (((etale_reduction_of_etale_coordinates _ _ _ (A.exists_unique_adic_variable_lift δ.j).1).2.2.2.1 _ _).1.2 δ.mul_mem_both.exists_unique_adic_variable_lift)).2.2.2.1 R δ.lam).1.1 δ.transfer_invariant_valuation_predicate.1
theorem lift_eq_theta_ratio {ε : W.S j →+* ℂ} (t : W.WittCoordinateLift y ε) {l} {c : W.S j} (e : c.1 = W.f (W.i j) l) : ε c = C.θ 3 y l / C.θ 3 y (W.i j) :=
  (t c).lift_unique_of_jacobian (e ▸ A.integral_matrix_of_theta_ratio t.pow_mul_mem_of_span_mul_le (A.theta_coordinate_ne_zero t.pow_mul_mem_of_span_mul_le t.le) l)
theorem mem_of_generator_closure (T : Subring (W.S j)) (k : ∀ a, ⟨_, A.residue_mem_subring a⟩ ∈ T) (f : ∀ l, ⟨_, A.indexed_value_mem l⟩ ∈ T)
    (u : ∀ a ∈ T, ∀ b, a * b = 1 → a = N ∨ a = ⟨_, A.single_mem_weight_space_1 j⟩ → b ∈ T) (a : W.S j) : a ∈ T := by
  have k' : ∀ a, W.κ a ∈ T.map (W.S j).subtype := fun a => ⟨_, k a, rfl⟩
  have f' : ∀ l, W.f (W.i j) l ∈ T.map (W.S j).subtype := fun l => ⟨_, f l, rfl⟩
  obtain ⟨c, m, e⟩ := eval_mem_of_sup_inf_closed k' f' (W.U j)
  obtain rfl : c = ⟨_, A.single_mem_weight_space_1 j⟩ := Subtype.ext e
  obtain ⟨c, m, e⟩ := A.generated_subring_le_iff.2 ⟨⟨k', f'⟩, ⟨⟨_, (A.generated_subring_le_iff.1 le_rfl).2.1⟩, u N (natCast_mem _ _) _
    (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (.inl rfl), rfl⟩, ⟨_, (A.generated_subring_le_iff.1 le_rfl).2.2⟩,
    u _ m _ (Subtype.ext (mul_inv_cancel₀ (A.gen j).2.1)) (.inr rfl), rfl⟩ a.2
  exact Subtype.ext e ▸ m
variable (P : W.GoodReductionPrime N v)
include P
theorem exists_unimodular_congr_lower_bound_of_diag (c : 𝓞 K) : ∃ z : ℤ, ∀ y (w : v.V), W.IntegralMatrixHypotheses y (W.κ c) w → (p : v.V) ∣ w - z := by
  by_cases m : ((c : K) : ℂ) ∈ v.V
  · obtain ⟨z, u⟩ := P.pr.2.2.2 _ (c : K).2 m
    exact ⟨z, fun y w e => ⟨⟨_, u⟩, Subtype.ext ((congrArg (· - (z : ℂ)) (e.lift_unique_of_jacobian (A.eventually_scale_pow_mul_le e.1 c))).trans
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)⟩⟩
  · exact ⟨0, fun y w e => (m (e.lift_unique_of_jacobian (A.eventually_scale_pow_mul_le e.1 c) ▸ w.2)).elim⟩
include hp
theorem mk (tendsto_of_completion_fixed : modular_matrix_condition_9) (is_adic_complete_of_cauchy_limits : valuation_height_condition_6) (δ : W.ModularDivisibilityData v M R) : ∃ a ι, BaseChangeCompatibility a δ ι := by
  obtain ⟨Q, _, ι, c⟩ := (tendsto_of_completion_fixed p _ R _ hp.out δ.transfer_invariant_valuation_predicate).1
  obtain ⟨a, e, h⟩ := is_adic_complete_of_cauchy_limits _ _ _ _ W _ H _ A p v P M R δ Q ι c
  exact ⟨a, _, h⟩
theorem exists_common_local_extension (tendsto_of_completion_fixed : modular_matrix_condition_9) (exists_level_compatible_map : valuation_product_condition_3) (h : BaseChangeCompatibility a δ ι) (h' : BaseChangeCompatibility b δ' ι') {h_loc_230} (m : δ.DifferentialLieComparison δ' α h_loc_230) {x : a.R →+* v.V} {x' : b.R →+* v.V}
    (e : (x.comp ι).comp h_loc_230 = x'.comp ι') : ∃ η c, x.comp η = x' ∧ Over a b η c α := by
  obtain ⟨⟨η, u, -⟩, k⟩ := exists_level_compatible_map _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' h_loc_230 h'
  obtain ⟨c, o⟩ := (k η u).1 α m
  exact ⟨η, c, paired_splitting_comparison tendsto_of_completion_fixed h' P.pr.2.2.1 (by rw [RingHom.comp_assoc, u]; exact e), o⟩
theorem sta_101 (exists_level_compatible_map : valuation_product_condition_3) (h : BaseChangeCompatibility a δ ι) (h' : BaseChangeCompatibility b δ' ι') {h_loc_230} (m : δ.WeightedIrreducibilityBounds δ' h_loc_230) (k : ∀ x y, δ.EtaleSolution x y → δ'.EtaleSolution (x.comp h_loc_230) y)
    {η : b.R →+* a.R} (e : η.comp ι' = ι.comp h_loc_230) : SamePowerClasses a b η :=
  ((exists_level_compatible_map _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' h_loc_230 h').2 η e).2 m k

end finite_scale_index.extended_lie_algebra.uniformized_torsion_subgroup
