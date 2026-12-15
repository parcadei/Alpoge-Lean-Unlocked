import P.MatrixBoundsOfEntrywiseApprox_M79175

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.observable_filtration_of_binary_height_bound.N
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.RankedValueSpace.A finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open integral_matrix_polynomial_bound (PadicComplexValuation AnalyticLocalSection WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses pairing_condition_of_abs_det_le Over SamePowerClasses SmoothCoordinateFrame)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalBoxApproximation C p} {d : ℕ} {a b : AnalyticLocalSection e.v C e.s 3} {α β : transform_compatible D.n ℚ}
  {x ψ : a.R →+* e.v.V} {k : transform_compatible e.s.N e.v.V} {y y' : complex_coordinate_condition D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)}
  {f : Fin (C.r 3) → a.R} {B : Type} [CommRing B] {ι : a.R →+* B} {power_series_evaluation_condition : (B →+* e.v.V) → complex_coordinate_condition D.n ℝ → transform_compatible D.n ℚ → Prop}
  {g : Fin (C.r 3) → B} {κ ε : ℕ} {x' : B →+* e.v.V}

variable (e) in
def weight_submonoid : Set (transform_compatible D.n ℚ) := {β | ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ γ' ∈ D.norm_kronecker_eq_mul 3, β = pairing_condition_of_abs_det_le γ'.1 * (e.δ * pairing_condition_of_abs_det_le γ.1)}
variable (a x y k β) in
def PeriodGrowthBounds : Prop := β ∈ matrix_coordinate_polynomial.period_comparison_family D p 3 e.δ ∧ ∃ E E', a.power_series_evaluation_condition x y E ∧ a.power_series_evaluation_condition (e.σ'.comp x) (trdeg_of_independent_coordinate_polynomials β y) E' ∧
  (p : ℂ) • (E' * intermediate_field_of_polynomial_hypotheses β) = commuting_span_involution_bound e (k.map e.σ' * e.G₀ * k⁻¹) * E
variable (e y) in
def dedekind_valuation_condition_1 : Prop := ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∀ β ∈ matrix_coordinate_polynomial.period_comparison_family D p 3 e.δ, matrix_coordinate_polynomial.theta_ratio_frobenius_congruence e.v C y (trdeg_of_independent_coordinate_polynomials β y) → ∃ γ' ∈ D.norm_kronecker_eq_mul 3, β = pairing_condition_of_abs_det_le γ'.1 * (e.δ * pairing_condition_of_abs_det_le γ.1)
variable (e) in
structure ModularDivisibilityData : Prop where
  ext : ∃ h : SelfAdjointLieProjection.intermediate_field_matrix_condition_4, norm_sq_mul_pow_le_sum_of_squares h e.toHomogeneousMonomialCircuit < p
  sec : SelfAdjointLieProjection.polynomial_atlas_analytic_regularity
  polynomial_ideal_property_1 : split_frame_and_local_map_uniqueness
  exists_symmetric_coordinate_maps : etale_jacobian_minor_condition
  mem_of_iterate_smul_relation : ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → WeightedPullbackData D D d α → matrix_specialization_condition a x α k → ∃ α' β, WeightedPullbackData D D d α' ∧ β * α = α' * e.δ ∧ lift_residue_array D β ∧
    PeriodGrowthBounds a β x k (trdeg_of_independent_coordinate_polynomials α e.c)
  exists_kernel_vector_or_bounded_multiplier : IsRegular e.G₀.det ∧ ∃ g, e.G₀ = bounded_bilinear_relation_complexity p e.H e.μ _ * g
  one : ∀ a ∈ e.𝒜 3, ∀ i f, SmoothCoordinateFrame a i f → ∃ r, ¬ (p : a.R) ∣ r ∧ ∀ x y E, a.power_series_evaluation_condition x y E → IsUnit (x r) → dedekind_valuation_condition_1 e y
  hh : weight_submonoid e ⊆ matrix_coordinate_polynomial.period_comparison_family D p 3 e.δ
theorem exists_theta_ne_zero (h : y ∈ D.X) : ∃ l, C.θ 3 y l ≠ 0 := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.1 y h)
theorem exists_bounded_integral_realization (homogeneous_triple_comparison : integral_matrix_polynomial_bound.InvariantPolynomialCorrespondence a ι power_series_evaluation_condition g κ ε i (weight_submonoid e)) (o : power_series_evaluation_condition x' y β) : ∃ s : ℂ, ∀ l, C.θ 3 (trdeg_of_independent_coordinate_polynomials β y) l = s * x' (g l) :=
  ⟨_ / p ^ ε, fun l => by
    rw [div_mul_eq_mul_div, mul_comm, homogeneous_triple_comparison.2.2.2.2.2.2.1 x' y β o l, mul_div_cancel_left₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)⟩
variable (co : SmoothCoordinateFrame a i f)
include co
theorem exists_series_evaluation_of_theta (m : a ∈ e.𝒜 3) (X : y ∈ D.X) {s : ℂ} (h : ∀ l, C.θ 3 y l = s * ψ (f l)) : ∃ E, a.power_series_evaluation_condition ψ y E := by
  obtain ⟨z, F, o⟩ := e.F.all a m ψ
  obtain ⟨⟨X', n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨l, u⟩ := exists_theta_ne_zero (C := C) X
  obtain ⟨γ, c, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep z X' y X).1 ⟨s / C.θ 3 z i,
    div_ne_zero (left_ne_zero_of_mul (h l ▸ u)) n, funext fun j => by rw [h, t, Pi.smul_apply, smul_eq_mul]; ring⟩
  exact ⟨_, evaluation_action c o⟩
theorem coordinate_relation_of_nonunit (o : a.power_series_evaluation_condition x y E) (X : y' ∈ D.X) (n : C.θ 3 y' i ≠ 0) (h : ∀ j, ∃ F : e.v.V, C.θ 3 y' j / C.θ 3 y' i = F ∧
    ¬ IsUnit (F - x (f j ^ p))) : matrix_coordinate_polynomial.theta_ratio_frobenius_congruence e.v C y y' := by
  obtain ⟨c, t⟩ := co _ _ _ o
  choose F u w using h
  have z : ∀ j, e.v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1 := fun j => by
    simpa [u, t] using exists_fixed_tripotent_of_idempotent.1 (w j)
  exact ⟨i, c, ⟨X, n, fun j => u j ▸ (F j).2, c.2.2.2.imp fun T s => ⟨s.1, fun j q => by
    have := congrArg (· ^ p) (s.2 j q)
    simp only [← map_pow, one_pow] at this
    exact (Valuation.map_eq_of_sub_lt _ (this ▸ z j)).trans this⟩⟩, z⟩
variable (homogeneous_triple_comparison : integral_matrix_polynomial_bound.InvariantPolynomialCorrespondence a ι power_series_evaluation_condition g κ ε i (weight_submonoid e))
include homogeneous_triple_comparison
theorem exists_intermediate_field_with_indep_generators (o : power_series_evaluation_condition x' y β) (o' : a.power_series_evaluation_condition ψ (trdeg_of_independent_coordinate_polynomials β y) E') : x' (g i) ≠ 0 ∧ ∀ l, x' (g l) = x' (g i) * ψ (f l) := by
  obtain ⟨s, h⟩ := exists_bounded_integral_realization homogeneous_triple_comparison o
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o'
  rw [h] at n
  have := right_ne_zero_of_mul n
  refine ⟨fun z => this (congrArg _ z), fun l => Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, t, h, h, mul_div_mul_left _ _ (left_ne_zero_of_mul n), mul_div_cancel₀ _ this]
omit co in
theorem exists_orthonormal_basis_of_pos_def (o : a.power_series_evaluation_condition (x'.comp ι) y E) : ∃ β ∈ weight_submonoid e, power_series_evaluation_condition x' y β ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, power_series_evaluation_condition x' y (inv_height_bound_iff_mul_mem γ * β) :=
  (homogeneous_triple_comparison.2.2.2.2.2.1 x' y E o).imp fun β h => ⟨h.1, (h.2 β).2 ⟨1, one_mem _, ((congrArg (· * β) factor_mul_inv).trans (one_mul β)).symm⟩,
    fun γ c => (h.2 _).2 ⟨γ, c, rfl⟩⟩
theorem exists_generic_point_of_prime (t : ModularDivisibilityData e) (u : dedekind_valuation_condition_1 e y) (c : PeriodGrowthBounds a β x k y) :
    β ∈ weight_submonoid e ∧ ∀ x', RingHom.comp x' ι = x → (SelfAdjointLieProjection.BoundedCentralizerWitness ι g i (f · ^ p) x' ↔ power_series_evaluation_condition x' y β) := by
  obtain ⟨γ, v, u⟩ := u
  obtain ⟨h, E, E', o, o', -⟩ := c
  obtain ⟨⟨X, n, -⟩, s⟩ := co _ _ _ o'
  have z : ∀ j, ¬ IsUnit (e.σ'.comp x (f j) - x (f j ^ p)) := fun j => exists_fixed_tripotent_of_idempotent.2 (by simpa [e.ranked_height_criterion.2] using e.ranked_height_criterion.1 _ (x (f j)).2)
  obtain ⟨γ₁, v₁, rfl⟩ := u β h (coordinate_relation_of_nonunit co o X n fun j => ⟨_, (s j).symm, z j⟩)
  refine ⟨⟨γ, v, γ₁, v₁, rfl⟩, ?_⟩
  rintro x' rfl
  refine ⟨fun w => ?_, fun w => (exists_intermediate_field_with_indep_generators co homogeneous_triple_comparison w o').imp_right fun q j => ⟨_, q j, z j⟩⟩
  obtain ⟨β, h₂, o₂, q⟩ := exists_orthonormal_basis_of_pos_def homogeneous_triple_comparison o
  obtain ⟨s, r⟩ := exists_bounded_integral_realization homogeneous_triple_comparison o₂
  have X₂ := (t.hh h₂).1.2.1.2 y (integral_condition_of_series_eval o).choose_spec.1
  obtain ⟨l, n₂⟩ := exists_theta_ne_zero (C := C) X₂
  have n₃ : C.θ 3 (trdeg_of_independent_coordinate_polynomials β y) i ≠ 0 := r i ▸ mul_ne_zero (left_ne_zero_of_mul ((r l ▸ n₂ :) : s * _ ≠ 0)) fun z => w.1 (Subtype.ext z)
  obtain ⟨γ₂, v₂, rfl⟩ := u β (t.hh h₂) (coordinate_relation_of_nonunit co o X₂ n₃ fun j => (w.2 j).imp fun F c => ⟨by
    rw [div_eq_iff n₃, r, r, c.1, MulMemClass.coe_mul]; ring, c.2⟩)
  have := q _ (mul_mem v₁ (inv_mem v₂))
  rwa [← mul_assoc, ← show inv_height_bound_iff_mul_mem _ = _ * pairing_condition_of_abs_det_le _ from matrix_cast_mul_1 _ γ₂, inv_mul_cancel_right] at this
omit co homogeneous_triple_comparison

theorem hypersurface_bound_of_jacobian {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [CharZero S] {η : R →+* S} (j : Function.Injective η)
    {ψ : a.R →+* S} {r} (h : integral_matrix_polynomial_bound.ring_coordinate_condition a f r) (q : ∀ z ∈ Set.range f ∪ {c | ∀ i, a.d i c = 0}, SelfAdjointLieProjection.NaturalScalarFamilyCondition η (ψ z)) : SelfAdjointLieProjection.NaturalScalarFamilyCondition η (ψ r) := by
  letI := η.toAlgebra
  let F := FractionRing S
  have i := IsFractionRing.injective S F
  have l : Subring.closure ((algebraMap S F).comp ψ '' (Set.range f ∪ {c | ∀ i, a.d i c = 0})) ≤
      (Subalgebra.algebraicClosure R F).toSubring := Subring.closure_le.2 (by
    rintro _ ⟨z, u, rfl⟩
    exact IsAlgebraic.algebraMap (q z u))
  obtain ⟨P, n, w⟩ := h F ((algebraMap S F).comp ψ)
  have u : IsAlgebraic (Subalgebra.algebraicClosure R F) (algebraMap S F (ψ r)) := ⟨P.map (Subring.inclusion l),
    (Polynomial.map_ne_zero_iff (Subring.inclusion_injective l)).2 n, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact w⟩
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 (i.comp j)
  exact (isAlgebraic_algebraMap_iff i).1 (u.restrictScalars R)
theorem algebraic_relation_of_cofinite_specializations (m : a ∈ e.𝒜 3) {S : Type} [CommRing S] (c : comm_ring_condition p S) {ξ coordinate_values : a.R →+* S} (h : dist_le_of_observable_family_close (.span {(p : S)}) ξ coordinate_values) {z}
    (u : ∀ i, a.d i z = 0) : coordinate_values z = ξ z := by
  obtain ⟨v, -, rfl, -⟩ := (local_condition_of_mem_1 (φ := .id _) (G := 0) m).commutator_of_weight_vector Fact.out (deriv_eval_eq_sum_linear_coeff_mul_deriv (e := e) c) h
  exact (SelfAdjointLieProjection.PeriodGrowthBounds.tre_100 _ _ ξ v (s := ∅) u).trans (add_zero _)
theorem bordered_matrix_identity {z : transform_compatible e.s.N e.v.V} (h : L.SurjectiveParabolicLieEndomorphism e.H.L z) (n : z.det ≠ 0) : z.det * z.det = 1 := by
  have n' : (commuting_span_involution_bound e z).det ≠ 0 := (e.v.V.subtype.map_det z) ▸ fun q => n (Subtype.ext q)
  have := congrArg det (L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (g := commuting_span_involution_bound e z) (fun v => by
    simpa using matrix_relation_change_basis e.v.V.subtype (c := 1) (fun x => (one_smul _ _).trans (h x)) v) (mul_nonsing_inv _ n'.isUnit))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, ← e.v.V.subtype.map_det, ← map_mul] at this
  exact Subtype.ext ((((e.K.g_of_lefschetz_and_symmetric_operators _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).map e.v.V.subtype).k.mul_eq_right).1 this)

variable (a ι power_series_evaluation_condition g i f) in
def val_166 (b : AnalyticLocalSection e.v C e.s 3) (η : a.R →+* b.R) (φ : b.R →+* b.R) (G : transform_compatible e.s.N b.R) : Prop := ∃ (s : B →+* b.R) (ε n : ℕ)
  (u : Fin n → B) (w : Fin n → transform_compatible e.s.N a.R), s.comp ι = η ∧ (∀ l, s (g l) = s (g i) * φ (η (f l))) ∧
  (∃ v ∈ η.range ⊔ .closure (.range fun l => φ (η (f l))), IsRegular v ∧
    ∀ z, v * s z ∈ η.range ⊔ .closure (.range fun l => φ (η (f l)))) ∧
  (p : b.R) • ∑ k, s (u k) • (w k).map (φ.comp η) = (p : b.R) ^ ε • G ∧ ∀ x' ψ y β E E', power_series_evaluation_condition x' y β → a.power_series_evaluation_condition (x'.comp ι) y E →
    a.power_series_evaluation_condition ψ (trdeg_of_independent_coordinate_polynomials β y) E' → ((p : ℂ) ^ ε) • (E' * intermediate_field_of_polynomial_hypotheses β) = commuting_span_involution_bound e (∑ k, x' (u k) • (w k).map ψ) * E
theorem exists_primitive_torsion_action (t : ModularDivisibilityData e) (m : a ∈ e.𝒜 3) (co : SmoothCoordinateFrame a i f) (homogeneous_triple_comparison : integral_matrix_polynomial_bound.InvariantPolynomialCorrespondence a ι power_series_evaluation_condition g κ ε i (weight_submonoid e)) (cg : integral_matrix_polynomial_bound.coordinate_field_relation a a ι power_series_evaluation_condition g i f) :
    ∃ b ∈ e.𝒜 3, ∃ h η φ G, ¬ (p : a.R) ∣ h ∧ integral_matrix_polynomial_bound.CompatibleTorsionAction a b h η ∧ val_166 a i f ι power_series_evaluation_condition g b η φ G ∧ (exi_103 b φ G).AffineRelationSystem p e.H e.μ ⊤ ∧ RingBifiltration e.H e.μ G ∧
      (∀ x k, NumberFieldGenerationBounds b x k → x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) ∧
      (∀ i, SelfAdjointLieProjection.NaturalScalarFamilyCondition η (φ (b.t i))) ∧ ∀ i j, SelfAdjointLieProjection.NaturalScalarFamilyCondition η (G i j) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, galois_valuation_estimate, u1⟩ := t.one a m i f co
  obtain ⟨h₀, e1, e2⟩ := e.F.eta 3 a m i f co
  obtain ⟨J, polynomial_expression_bound_neg_j⟩ := t.exists_symmetric_coordinate_maps p _ _ _ _ hp (weierstrass_invariants_and_torsion_mem m) a.dt _ f h₀ e1 e2
  have key : ∀ x k, NumberFieldGenerationBounds a x k → IsUnit (x r) → ∃ y β, PeriodGrowthBounds a β x k y ∧ β ∈ weight_submonoid e ∧
      ∀ x', RingHom.comp x' ι = x → (SelfAdjointLieProjection.BoundedCentralizerWitness ι g i (f · ^ p) x' ↔ power_series_evaluation_condition x' y β) := fun x k ⟨d, α, c, u, o⟩ n =>
    let ⟨_, β, _, _, _, w⟩ := t.mem_of_iterate_smul_relation a m x d α k c u o; ⟨_, β, w, exists_generic_point_of_prime co homogeneous_triple_comparison t (u1 _ _ _ o.choose_spec.1 n) w⟩
  obtain ⟨h, arithmetic_lie_lift, sc⟩ := t.sec p _ _ _ ι g i (f · ^ p) e.v.V _ hp theta_polynomial_criterion (linear_dependence_of_minpoly_degree_bound m) e.v.lt homogeneous_triple_comparison.1 homogeneous_triple_comparison.2.1 homogeneous_triple_comparison.2.2.1 (fun x' => by
    obtain ⟨y, E, o⟩ := e.F.all a m (x'.comp ι)
    obtain ⟨β, h, o₂, -⟩ := exists_orthonormal_basis_of_pos_def homogeneous_triple_comparison o
    obtain ⟨s, q⟩ := exists_bounded_integral_realization homogeneous_triple_comparison o₂
    exact (exists_theta_ne_zero (C := C) ((t.hh h).1.2.1.2 y (integral_condition_of_series_eval o).choose_spec.1)).imp fun l n z => n ((q l).trans (by rw [z]; exact mul_zero s)))
    ((den m).exists_column_choice_for_det_product (linear_dependence_of_minpoly_degree_bound m) galois_valuation_estimate) fun x ⟨⟨k, o⟩, n⟩ => by
      obtain ⟨y, β, ⟨-, E, -, w, -⟩, c, q⟩ := key x k o n
      exact (existsUnique_congr fun x' => and_congr_right (q x')).2 (homogeneous_triple_comparison.2.2.2.2.1 x y E w β c)
  have exponential_growth_index := fun d => ((linear_dependence_of_minpoly_degree_bound m).dvd_or_dvd d).elim arithmetic_lie_lift fun d => ((linear_dependence_of_minpoly_degree_bound m).dvd_or_dvd d).elim polynomial_expression_bound_neg_j galois_valuation_estimate
  obtain ⟨b, m', η, lc⟩ := e.F.loc 3 a m _ exponential_growth_index
  have un := lc.2.1
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at un
  have exi_145 : ∀ x k, NumberFieldGenerationBounds b x k → NumberFieldGenerationBounds a (x.comp η) k := fun x k ⟨d, α, c, u, E, o, q⟩ => ⟨d, α, c, u, E, sta_101 m' lc.1.2 o, q⟩
  obtain ⟨s, F, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := sc _ η theta_polynomial_criterion un.1 fun z n => (den m' z n).imp fun x u => ⟨⟨u.1.imp (exi_145 x), un.2.2.map x⟩, u.2⟩
  have := b.tendsto_of_completion_fixed
  have differential_lie_comparison_reindex := Ideal.mem_span_singleton_self (p : b.R)
  obtain ⟨exists_unique_adic_variable_lift, paired_splitting_comparison⟩ := t.polynomial_ideal_property_1 p _ _ _ _ hp (weierstrass_invariants_and_torsion_mem m') b.dt (fun j => η (f (J j))) (by
    convert un.2.1 using 1
    rw [RingHom.map_det]
    exact congrArg det (Matrix.ext fun i j => ((local_condition_of_mem_1 (φ := .id _) (G := 0) m).value_direct_sum_ge_log_card differential_lie_comparison_reindex (b.d i) _).trans (by
      simp [exi_103, fun j => (lc.1.1 j).1, b.dt])))
  obtain ⟨φ₁, l₁⟩ := exists_linear_projection_eval_ne_zero m'
  obtain ⟨φ, ⟨f1, f2⟩, -⟩ := exists_unique_adic_variable_lift _ _ b.tendsto_of_completion_fixed differential_lie_comparison_reindex φ₁ (fun j => F (J j)) fun j => by
    have := sub_mem (Ideal.mem_span_singleton.2 (s2 (J j)).2) (l₁ (η (f (J j))))
    rwa [map_pow, sub_sub_sub_cancel_right] at this
  have l : Lift p φ := fun z => sub_add_sub_cancel (φ z) (φ₁ z) _ ▸ add_mem (f1 z) (l₁ z)
  have pt : ∀ x k, NumberFieldGenerationBounds b x k → (x.comp φ = e.σ'.comp x ∧ ∀ l, x (F l) = e.σ' (x (η (f l)))) ∧ x (s (g i)) ≠ 0 ∧
      ∃ y β, PeriodGrowthBounds a β (x.comp η) k y ∧ power_series_evaluation_condition (x.comp s) y β := fun x k o => by
    obtain ⟨y, β, c, -, q⟩ := key _ k (exi_145 x k o) (un.2.2.map x)
    have w := (q (x.comp s) (congrArg x.comp s1)).1 (mul_vec_eq_zero_of_det_ne_zero x ⟨⟨k, exi_145 x k o⟩, un.2.2.map x⟩)
    obtain ⟨n, z⟩ := exists_intermediate_field_with_indep_generators co homogeneous_triple_comparison w c.2.choose_spec.choose_spec.2.1
    have z' : ∀ l, x (F l) = e.σ' (x (η (f l))) := fun l => mul_left_cancel₀ n
      (((congrArg x (s2 l).1).trans (map_mul x _ _)).symm.trans (z l))
    exact ⟨⟨paired_splitting_comparison _ _ _ e.pad.2.toIsHausdorff (mab_100 l (analytic_matrix_bounds_refl _)) fun j => (congrArg x (f2 j)).trans (z' _), z'⟩, n, y, β, c, w⟩
  obtain rfl : F = fun l => φ (η (f l)) := funext fun j => (den m').eq e.pad.1 valuation_eq_uniformizer_pow_2 theta_polynomial_criterion fun x ⟨k, o⟩ =>
    ((pt x k o).1.2 j).trans (DFunLike.congr_fun (pt x k o).1.1 _).symm
  obtain ⟨ε', n, u, w, al, c1, c2⟩ := cg
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := c2 _ s (φ.comp η) b.aeval_mem_span_of_quotient_span inferInstance (fun l => (s2 l).1) _ rfl
  set c := ∑ k, s (u k) • (w k).map (φ.comp η) with hc
  obtain ⟨h_loc_9297, g₀, q₀⟩ := t.exists_kernel_vector_or_bounded_multiplier
  have g_of_lefschetz_and_symmetric_operators := e.K.g_of_lefschetz_and_symmetric_operators _ _ e.pad.2 (Ideal.mem_span_singleton_self _)
  have v1 : ∀ x k, NumberFieldGenerationBounds b x k → ((p : b.R) • c).map x = (p : e.v.V) ^ ε' • (k.map e.σ' * e.G₀ * k⁻¹) := fun x k o => by
    obtain ⟨⟨q, -⟩, -, y, β, ⟨-, E, E', o₁, o₂, z⟩, v⟩ := pt x k o
    have := c1 _ _ y β E E' v ((show (x.comp s).comp ι = x.comp η from congrArg x.comp s1).symm ▸ o₁) o₂
    rw [← RingHom.comp_assoc, ← q] at this
    have := (smul_comm _ _ _).trans (congrArg ((p : ℂ) • ·) this)
    simp only [z, ← Matrix.smul_mul] at this
    ext i j
    simpa [c, Matrix.sum_apply] using (congrFun₂ (mul_right_cancel_of_evaluation o₁ this) i j).symm
  have : ∀ i j, (p : b.R) ^ (ε' + (1 - e.H.wt i ⬝ᵥ e.μ).toNat) ∣ ((p : b.R) • c) i j := fun i j =>
    (den m').galois_prime_set_estimate e.pad.1 valuation_eq_uniformizer_pow_2 _ fun x ⟨k, o⟩ => by
      have := congrFun₂ (v1 x k o) i j
      rw [q₀, ← mul_assoc, g_of_lefschetz_and_symmetric_operators.directional_difference_product_bound (induced_homology_map (o.algebraic_adjoin_of_dimension_gap m').2 _), mul_assoc, mul_assoc, Matrix.smul_apply, bounded_bilinear_relation_complexity, diagonal_mul, smul_eq_mul,
        ← mul_assoc, ← pow_add] at this
      exact ⟨_, this⟩
  choose z hz using this
  have v2 : (p : b.R) • c = (p : b.R) ^ ε' • (bounded_bilinear_relation_complexity p e.H e.μ _ * of z) := Matrix.ext fun i j => (hz i j).trans (by
    rw [Matrix.smul_apply, bounded_bilinear_relation_complexity, diagonal_mul, smul_eq_mul, pow_add, mul_assoc]; rfl)
  set G := bounded_bilinear_relation_complexity p e.H e.μ _ * of z with hG
  have exists_finite_level_representatives := b.aeval_mem_span_of_quotient_span.pow ε'
  have v3 : ∀ x k, NumberFieldGenerationBounds b x k → G.map x * k = k.map e.σ' * e.G₀ := fun x k o => by
    rw [smul_cancel_of_regular (e.pad.1.pow ε') (Eq.trans (Matrix.ext fun i j => by simp : _ • G.map x = _) (v2 ▸ v1 x k o)),
      nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries (o.algebraic_adjoin_of_dimension_gap m').1)]
  have mem_span_bounded_kernel_vectors : L.SurjectiveParabolicLieEndomorphism e.H.L (of z) := parabolic_lie_automorphism_of_relation (MonotoneOrbitBounds.finsupp_weight_bound e.toHomogeneousMonomialCircuit) b.aeval_mem_span_of_quotient_span fun y => smul_cancel_of_regular exists_finite_level_representatives (smul_cancel_of_regular exists_finite_level_representatives (by
    have : (p : b.R) ^ ε' • (p : b.R) • ((p : b.R) • c * ad e.H.L _ y) = ad e.H.L _ (((p : b.R) • c) *ᵥ y) * (p : b.R) • c := by
      rw [smul_mulVec, L.ad_smul_of_comm_ring, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, e.hH.2.1, ← integer_ring_criterion_of_saturation y, smul_comm,
        smul_comm _ (p : b.R) (c * _)]
    rwa [v2, smul_mulVec, L.ad_smul_of_comm_ring, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_comm (p : b.R)] at this))
  have derivative_transformed_section : ∀ (d : DualDerivationBasis b.R) (j : ℕ) (M : transform_compatible e.s.N b.R), ((p : b.R) ^ j • M).map d = (p : b.R) ^ j • M.map d := fun d j M =>
    Matrix.ext fun _ _ => by simp
  obtain ⟨-, mollify_support_and_fderiv, -, -, -, h_loc_10770⟩ := e.isi_100 p _ _ _ hp (weierstrass_invariants_and_torsion_mem m)
  have weighted_polynomial_degree := (h_loc_10770 _ η _ ⟨theta_polynomial_criterion, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have h_loc_9589 := (e.isi_100 p _ _ _ hp (weierstrass_invariants_and_torsion_mem m')).2.1
  obtain ⟨x₁, ⟨k₁, o₁⟩, -⟩ := den m' 1 (linear_dependence_of_minpoly_degree_bound m').not_dvd_one
  have := (e.v.V.subtype.comp x₁).charZero
  letI := η.toAlgebra
  have a1 : ∀ z, IsAlgebraic a.R (s z) := fun z => IsIntegral.isAlgebraic (s1 ▸ (homogeneous_triple_comparison.1.to_isIntegral z).map s : η.IsIntegralElem _)
  obtain ⟨φ₀, l₀⟩ := exists_linear_projection_eval_ne_zero m
  have a2 := fun r h => hypersurface_bound_of_jacobian (ψ := φ.comp η) (r := r) weighted_polynomial_degree h (by
    rintro _ (⟨j, rfl⟩ | u)
    · exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (ne_zero_of_map (pt _ _ o₁).2.1)) (a1 (g i))
        ((s2 j).1 ▸ a1 (g j))
    · exact algebraic_relation_of_cofinite_specializations m theta_polynomial_criterion (analytic_matrix_bounds_of_lifts (x := η) l₀ l) u ▸ isAlgebraic_algebraMap _)
  refine ⟨b, m', _, η, φ, G, exponential_growth_index, lc, ⟨s, ε', n, u, w, s1, fun l => (s2 l).1, determinant_product_equations_of_pos, v2, c1⟩, estimate_of_scale_separation m' l ⟨of z, ⟨⟨(isUnit_iff_isUnit_det _).2
    (.of_mul_eq_one (of z).det ((den m').eq e.pad.1 valuation_eq_uniformizer_pow_2 theta_polynomial_criterion fun x ⟨k, o⟩ => ?_)), mem_span_bounded_kernel_vectors⟩, fun _ _ _ => trivial⟩, rfl⟩ fun j => smul_cancel_of_regular exists_finite_level_representatives ?_,
    fun i j q => exists_finite_level_representatives.left ((congrFun₂ v2 i j).symm.trans (by simp [weight_inequality_of_eventual_comparison.1 curve_point_vanishing_of_fiber_hypotheses i j q])), fun x k o => ⟨(pt x k o).1.1, v3 x k o⟩,
    fun j => (lc.1.1 j).1 ▸ a2 _ (al.2 j), fun i j => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero exists_finite_level_representatives.ne_zero)
      ((isAlgebraic_nat p).pow ε') ?_⟩
  · rw [map_mul, map_one, RingHom.map_det]
    refine bordered_matrix_identity (fun v => by simpa using matrix_relation_change_basis x (c := 1) (fun x => (one_smul _ _).trans (mem_span_bounded_kernel_vectors x)) v) fun q => ?_
    have := congrArg det (v3 x k o)
    rw [hG, Matrix.map_mul, det_mul, det_mul, det_mul, show det ((of z).map x) = 0 from q, mul_zero, zero_mul] at this
    exact ((analytic_at_det_of_entries (map_aeval_matrix (o.algebraic_adjoin_of_dimension_gap m').1 e.σ')).isRegular.mul h_loc_9297).ne_zero this.symm
  · have := congrArg ((p : b.R) ^ 1 • ·) (curve_point_bound_of_auxiliary_bounds (b.d j))
    simp only [smul_add, ← derivative_transformed_section, ← smul_mul_assoc _ c, ← mul_smul_comm _ _ c, show ∀ z, s (ι z) = η z from DFunLike.congr_fun s1,
      RingHom.comp_apply, fun j => (lc.1.1 j).1, fun j => (lc.1.1 j).2, ← e.hH.2.1] at this
    rw [pow_one, v2, derivative_transformed_section, smul_mul_assoc, mul_smul_comm, ← smul_add] at this
    exact this
  · rw [show _ * G i j = p * c i j from (congrFun₂ v2 i j).symm, hc, Matrix.sum_apply]
    exact (isAlgebraic_nat p).mul ((Subalgebra.algebraicClosure a.R b.R).sum_mem fun k _ => (a1 (u k)).mul (a2 _ (al.1 k i j)))

end finite_scale_index.observable_filtration_of_binary_height_bound.N
