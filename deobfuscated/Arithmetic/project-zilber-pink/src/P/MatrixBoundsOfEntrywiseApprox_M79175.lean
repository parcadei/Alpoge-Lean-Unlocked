import P.ExistsFixedTripotentOfIdempotent_M93113

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.observable_filtration_of_binary_height_bound.N
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.RankedValueSpace.A finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open integral_matrix_polynomial_bound (PadicComplexValuation AnalyticLocalSection WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over SamePowerClasses)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalBoxApproximation C p} {M M' d d' : ℕ} {a : AnalyticLocalSection e.v C e.s M} {b : AnalyticLocalSection e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : transform_compatible D.n ℚ} {x : a.R →+* e.v.V} {k : transform_compatible e.s.N e.v.V} {y : complex_coordinate_condition D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ φ' : a.R →+* a.R} {G G' : transform_compatible e.s.N a.R} {ψ : b.R →+* b.R} {Γ : transform_compatible e.s.N b.R}

variable (a) in
abbrev LocalConjugateCompatibility {A : Type} [CommRing A] (x x' : a.R →+* A) (Y : transform_compatible e.s.N A) : Prop := SelfAdjointLieProjection e.H (exi_103 a (.id _) 0) (.span {(p : A)}) x x' Y
variable (a φ G) in
def analytic_ideal_condition_1 (x : a.R →+* e.v.V) (k : transform_compatible e.s.N e.v.V) : Prop := ∃ Y, LocalConjugateCompatibility a (e.σ'.comp x) (x.comp φ) Y ∧ G.map x * k = Y * (k.map e.σ' * e.G₀)
variable (a φ G) in
def compatible_automorphisms : Prop := (exi_103 a φ G).AffineRelationSystem p e.H e.μ ⊤ ∧ ∃ h, ¬ (p : a.R) ∣ h ∧ ∀ x k, NumberFieldGenerationBounds a x k → IsUnit (x h) → analytic_ideal_condition_1 a φ G x k
include e in
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv {A : Type} [CommRing A] (h : comm_ring_condition p A) : BoundedMatrixComparison p (.span {(p : A)}) p := exists_adic_divided_powers e.K.hp.1 e.K.hp.2 h
theorem theta_polynomial_criterion : comm_ring_condition p a.R := ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩
theorem opposite_eigenvalues_mul_eq_one (l : Lift p φ) (l' : Lift p φ') : dist_le_of_observable_family_close (.span {(p : a.R)}) φ φ' := fun r =>
  sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (l' r) (l r)
theorem mab_100 (l : Lift p φ) {x' : a.R →+* e.v.V} (h : dist_le_of_observable_family_close (.span {(p : e.v.V)}) (x.comp φ) x') (f) : ¬ IsUnit (x' f - e.σ'.comp x f) := by
  have q : Ideal.span {(p : e.v.V)} ≤ IsLocalRing.maximalIdeal _ := (Ideal.span_singleton_le_iff_mem _).2 valuation_eq_uniformizer_pow_2
  have t : e.σ' (x f) - x f ^ p ∈ IsLocalRing.maximalIdeal _ := exists_fixed_tripotent_of_idempotent.2 (by
    simpa [e.ranked_height_criterion.2] using e.ranked_height_criterion.1 _ (x f).2)
  have := sub_mem (add_mem (q (h f)) (q (map_span_nat_cast_le x (Ideal.mem_map_of_mem x (l f))))) t
  rwa [map_sub, map_pow, RingHom.comp_apply, sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
section
variable (m : a ∈ e.𝒜 M)
include m
theorem exists_unique_local_conjugate {A : Type} [CommRing A] (c : comm_ring_condition p A) {x x' : a.R →+* A} (h : dist_le_of_observable_family_close (.span {(p : A)}) x x') : ∃! Y, LocalConjugateCompatibility a x x' Y :=
  (local_condition_of_mem_1 m).exists_unique_self_adjoint_projection Fact.out (deriv_eval_eq_sum_linear_coeff_mul_deriv (e := e) c) h
theorem mem_add_subgroup_of_eq {X} (h : polynomial_ideal_point_set_condition p X) (q : ∀ x ∈ X, G.map x = G'.map (x : a.R →+* e.v.V)) : G = G' :=
  Matrix.ext fun i j => h.eq e.pad.1 valuation_eq_uniformizer_pow_2 theta_polynomial_criterion fun x u => congrFun₂ (q x u) i j
theorem analytic_ideal_condition_1.lift (h : analytic_ideal_condition_1 a φ G x k) {Y} (t : LocalConjugateCompatibility a φ φ' Y) : analytic_ideal_condition_1 a φ' (Y * G) x k := by
  obtain ⟨Z, z, q⟩ := h
  have t' := self_adjoint_lie_projection_map x t (map_span_nat_cast_le x)
  exact ⟨_, (local_condition_of_mem_1 m).lie_projection_comp Fact.out (deriv_eval_eq_sum_linear_coeff_mul_deriv (e := e) e.pad) z.1 z t'.1 t', by rw [Matrix.map_mul, mul_assoc, q, mul_assoc]⟩
theorem compatible_automorphisms.lift (h : compatible_automorphisms a φ G) (l : Lift p φ') {Y} (t : LocalConjugateCompatibility a φ φ' Y) : compatible_automorphisms a φ' (Y * G) :=
  have f := (use SelfAdjointLieProjection.projection_inverse_identities e.lt.1 _ _ _ h.1 _ φ' (.id _) theta_polynomial_criterion l).2 (Y * G) ⟨Y, self_adjoint_projection_replace t _ _, rfl⟩
  ⟨estimate_of_scale_separation m l f.1 fun _ => f.2.1 _, h.2.imp fun _ u => ⟨u.1, fun x k o c => (u.2 x k o c).lift m t⟩⟩
theorem compatible_automorphisms.lift_unique_of_jacobian (h : compatible_automorphisms a φ G) (h' : compatible_automorphisms a φ G') : G = G' := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine mem_add_subgroup_of_eq m (((den m).exists_column_choice_for_det_product (linear_dependence_of_minpoly_degree_bound m) n).exists_column_choice_for_det_product (linear_dependence_of_minpoly_degree_bound m) n') fun x ⟨⟨⟨k, o⟩, c⟩, c'⟩ => ?_
  obtain ⟨Y, t, q⟩ := u x k o c
  obtain ⟨Y', t', q'⟩ := u' x k o c'
  exact (o.algebraic_adjoin_of_dimension_gap m).1.1.1.mul_right_cancel (q.trans ((exists_unique_local_conjugate m e.pad t.1).unique t t' ▸ q'.symm))
variable (m' : b ∈ e.𝒜 M') (o : Over a b η g α)
include m' o
theorem derivation_compatibility_of_realizations : (∀ r, (p : a.R) ∣ η r → (p : b.R) ∣ r) ∧ (∀ ψ, Lift p ψ → ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ) ∧
    ∀ x x' : a.R →+* e.v.V, (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x :=
  have h := (use e.mor e.lt.2.1 _ _ _ _ _ η (local_condition_of_mem_1 m') translated_coordinate_estimate (weierstrass_invariants_and_torsion_mem m') _ (local_condition_of_mem_1 m) translated_coordinate_estimate (weierstrass_invariants_and_torsion_mem m) (bifiltration_and_deriv_compatibility_of_over o).1 (bifiltration_and_deriv_compatibility_of_over o).2.1 (bifiltration_and_deriv_compatibility_of_over o).2.2).2
  ⟨h.1, h.2.1, fun x x' => h.2.2 _ x x' e.pad.2.toIsHausdorff⟩
variable (c : φ.comp η = η.comp ψ)
include c
theorem exi_200 (h : dist_le_of_observable_family_close (.span {(p : e.v.V)}) (e.σ'.comp x) (x.comp φ)) : ∃ Y Y', (analytic_ideal_condition_1 a φ G x k ↔ G.map x * k = Y) ∧
    (analytic_ideal_condition_1 b ψ Γ (x.comp η) (g.1.map x * k) ↔ (Γ.map η * g.1).map x * k = Y') ∧ Y' = (g.1.map φ).map x * Y := by
  obtain ⟨Y, t, u⟩ := exists_unique_local_conjugate m e.pad h
  have q : (x.comp φ).comp η = (x.comp η).comp ψ := congrArg x.comp c
  obtain ⟨Y', t', u'⟩ := exists_unique_local_conjugate m' e.pad (x := e.σ'.comp (x.comp η)) (x' := (x.comp η).comp ψ) (q ▸ fun f => h (η f))
  have n := (local_condition_of_mem_1 m).projection_intertwines_base_change Fact.out (deriv_eval_eq_sum_linear_coeff_mul_deriv (e := e) e.pad) h t (local_condition_of_mem_1 m') (bifiltration_and_deriv_compatibility_of_over o).2.2 (q ▸ t')
  have z : Γ.map (x.comp η) * (g.1.map x * k) = (Γ.map η * g.1).map x * k := by rw [Matrix.map_mul, mul_assoc]; rfl
  refine ⟨_, _, ⟨fun ⟨_, s, w⟩ => u _ s ▸ w, fun w => ⟨Y, t, w⟩⟩, ⟨fun ⟨_, s, w⟩ => z ▸ u' _ s ▸ w, fun w => ⟨Y', t', z ▸ w⟩⟩, ?_⟩
  rw [Matrix.map_mul, mul_assoc, ← mul_assoc Y', ← mul_assoc _ Y]
  exact congrArg (· * _) n
theorem analytic_ideal_condition_1.exists_prime_le_of_derivative_det_not_mem (n : Γ.map η * g.1 = g.1.map φ * G) (h : analytic_ideal_condition_1 a φ G x k) : analytic_ideal_condition_1 b ψ Γ (x.comp η) (g.1.map x * k) := by
  obtain ⟨Y, _, s, t, rfl⟩ := exi_200 m m' o c (G := G) (k := k) (Γ := Γ) h.choose_spec.1.1
  rw [t, n, Matrix.map_mul, mul_assoc, s.1 h]
theorem analytic_ideal_condition_1.up (u : (exi_103 a φ G).AffineRelationSystem p e.H e.μ ⊤) (u' : (exi_103 b ψ Γ).AffineRelationSystem p e.H e.μ ⊤) (n : Γ.map η * g.1 = g.1.map φ * G)
    (h : analytic_ideal_condition_1 b ψ Γ (x.comp η) (g.1.map x * k)) : analytic_ideal_condition_1 a φ G x k := by
  obtain ⟨x', w, q⟩ := e.K.field_product_uniform_bound u (deriv_eval_eq_sum_linear_coeff_mul_deriv (e := e) e.pad) u' (bifiltration_and_deriv_compatibility_of_over o).1 (bifiltration_and_deriv_compatibility_of_over o).2.1 (bifiltration_and_deriv_compatibility_of_over o).2.2 (x.comp φ) (e.σ'.comp (x.comp η))
    ((congrArg x.comp c : (x.comp φ).comp η = (x.comp η).comp ψ) ▸ analytic_matrix_bounds_symm h.choose_spec.1.1)
  obtain rfl := (derivation_compatibility_of_realizations m m' o).2.2 _ _ (mab_100 u.pad.2 w) q
  obtain ⟨Y, _, s, t, rfl⟩ := exi_200 m m' o c (G := G) (k := k) (Γ := Γ) (analytic_matrix_bounds_symm w)
  rw [t, n, Matrix.map_mul, mul_assoc] at h
  exact s.2 ((map_aeval_matrix (map_aeval_matrix (bifiltration_and_deriv_compatibility_of_over o).1 φ) x).1.1.mul_left_cancel h)
theorem compatible_automorphisms.linear_differential_operator_identity (w : d.Coprime p) (v : WeightedPullbackData D D d α) (h : compatible_automorphisms a φ G) (h' : compatible_automorphisms b ψ Γ) : Γ.map η * g.1 = g.1.map φ * G := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine mem_add_subgroup_of_eq m (((den m).exists_column_choice_for_det_product (linear_dependence_of_minpoly_degree_bound m) n).exists_column_choice_for_det_product (linear_dependence_of_minpoly_degree_bound m) (mt ((derivation_compatibility_of_realizations m m' o).1 r') n')) fun x ⟨⟨⟨k, z⟩, i⟩, i'⟩ => ?_
  obtain ⟨Y, _, s, t, rfl⟩ := exi_200 m m' o c (G := G) (k := k) (Γ := Γ) (u x k z i).choose_spec.1.1
  refine (z.algebraic_adjoin_of_dimension_gap m).1.1.1.mul_right_cancel ((t.1 (u' _ _ (z.map m m' w v o) i')).trans ?_)
  rw [Matrix.map_mul, mul_assoc, s.1 (u x k z i)]
omit o c m m' in
theorem map_one_intertwine_iff : Γ.map η * (1 : GL _ a.R).1 = (1 : GL _ a.R).1.map φ * G ↔ Γ.map η = G := by
  rw [Units.val_one, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
omit o in
theorem compatible_automorphisms.pull (s : SamePowerClasses a b η) (l : Lift p φ) (h : compatible_automorphisms b ψ Γ) : compatible_automorphisms a φ (Γ.map η) := by
  have f := (use SelfAdjointLieProjection.projection_inverse_identities e.lt.1 _ _ _ h.1 _ φ η theta_polynomial_criterion l).2 _ ((use e.can e.lt.2.2 _ _ _ h.1 _).2.1 φ η c.symm)
  have u : (exi_103 a φ (Γ.map η)).AffineRelationSystem p e.H e.μ ⊤ := estimate_of_scale_separation m l f.1 fun i => by
    simpa only [differential_transform_compatible, exi_103, RingHom.comp_apply, RingHom.id_apply, fun j => (s.1 j).1, fun j => (s.1 j).2] using f.2.1 (a.d i)
  obtain ⟨u', r, n, t⟩ := h
  exact ⟨u, η r, mt ((derivation_compatibility_of_realizations m m' s.2).1 r) n, fun x k z i =>
    (t _ _ (z.map m m' (Nat.coprime_one_left p) orbit_approximation_even_scale s.2) i).up m m' s.2 c u u' (map_one_intertwine_iff.2 rfl)⟩
end

variable (a φ) in
def projective_residue_value : transform_compatible e.s.N a.R := Classical.epsilon (compatible_automorphisms a φ)
theorem exists_compatible_lift (ι : b.R ≃+* a.R) (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) : Lift p ψ := fun f => by
  have := map_span_nat_cast_le ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l (ι f)))
  rw [← h] at this
  simpa using this
theorem exists_conjugate_endomorphism (ι : b.R ≃+* a.R) (φ : a.R →+* a.R) : ∃ ψ : b.R →+* b.R, ∀ f, ι (ψ f) = φ (ι f) :=
  ⟨ι.symm.toRingHom.comp (φ.comp ι.toRingHom), fun _ => ι.apply_symm_apply _⟩
variable (e) in
def determinant_product_equations : Prop := ∀ a ∈ e.𝒜 3, ∀ φ, Lift p φ → ∃ G, compatible_automorphisms a φ G
variable (ex : determinant_product_equations e) (m : a ∈ e.𝒜 M)
include ex m
theorem automorphism_compatible_of_map_constants (l : Lift p φ) : compatible_automorphisms a φ (projective_residue_value a φ) := by
  obtain ⟨-, b, m', j, s⟩ := e.F.norm_kronecker_eq_mul M a m
  obtain ⟨ψ, h⟩ := exists_conjugate_endomorphism j φ
  obtain ⟨Γ, u⟩ := ex b m' ψ (exists_compatible_lift j l h)
  exact Classical.epsilon_spec ⟨_, u.pull m m' (RingHom.ext fun f => (h f).symm) s l⟩
theorem homogeneous_relations_change_basis (l : Lift p φ) (l' : Lift p φ') : ∃ Y, LocalConjugateCompatibility a φ φ' Y ∧ projective_residue_value a φ' = Y * projective_residue_value a φ :=
  (exists_unique_local_conjugate m theta_polynomial_criterion (opposite_eigenvalues_mul_eq_one l l')).exists.imp fun _ t => ⟨t, (automorphism_compatible_of_map_constants ex m l').lift_unique_of_jacobian m ((automorphism_compatible_of_map_constants ex m l).lift m l' t)⟩
theorem linear_differential_operator_identity (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : WeightedPullbackData D D d α) (o : Over a b η g α) (l : Lift p ψ) :
    ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ ∧ (projective_residue_value b ψ).map η * g.1 = g.1.map φ * projective_residue_value a φ :=
  ((derivation_compatibility_of_realizations m m' o).2.1 ψ l).imp fun _ h => ⟨h.1, h.2, (automorphism_compatible_of_map_constants ex m h.1).linear_differential_operator_identity m m' o h.2 w v (automorphism_compatible_of_map_constants ex m' l)⟩
omit ex in
theorem exists_linear_projection_eval_ne_zero : ∃ φ : a.R →+* a.R, Lift p φ := (e.isi_100 p _ _ _ Fact.out (weierstrass_invariants_and_torsion_mem m)).2.2.2.2.1
theorem analytic_ideal_condition_1.finite_bound_of_height_and_encoding (l : Lift p φ) (l' : Lift p φ') (h : analytic_ideal_condition_1 a φ (projective_residue_value a φ) x k) : analytic_ideal_condition_1 a φ' (projective_residue_value a φ') x k :=
  let ⟨_, t, q⟩ := homogeneous_relations_change_basis ex m l l'; q ▸ h.lift m t
theorem NumberFieldGenerationBounds.complex_coordinate_components (h : NumberFieldGenerationBounds a x k) (l : Lift p φ) : analytic_ideal_condition_1 a φ (projective_residue_value a φ) x k := by
  have i : PositiveTraceInvolution e fun a x k => ∀ φ, Lift p φ → analytic_ideal_condition_1 a φ (projective_residue_value a φ) x k := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun t ψ l => let ⟨φ, l', c, n⟩ := linear_differential_operator_identity ex m m' w v o l; (t φ l').exists_prime_le_of_derivative_det_not_mem m m' o c n, fun t φ' l' =>
      let ⟨ψ, l⟩ := exists_linear_projection_eval_ne_zero m'; let ⟨_, l'', c, n⟩ := linear_differential_operator_identity ex m m' w v o l
      ((t ψ l).up m m' o c (automorphism_compatible_of_map_constants ex m l'').1 (automorphism_compatible_of_map_constants ex m' l).1 n).finite_bound_of_height_and_encoding ex m l'' l'⟩
  obtain ⟨-, r, n, u⟩ := automorphism_compatible_of_map_constants ex m l
  obtain ⟨x', ⟨k', o⟩, c⟩ := den m r n
  exact (predicate_iff_base_point i m h).2 ((predicate_iff_base_point i m o).1 fun _ l' => (u _ _ o c).finite_bound_of_height_and_encoding ex m l l') φ l
theorem germ_rigidity_of_local_constancy (f₀ : RingBifiltration e.H e.μ e.G₀ ∧ IsRegular e.G₀.det) (l : Lift p φ) (f : RingBifiltration e.H e.μ (projective_residue_value a φ)) (h : NumberFieldGenerationBounds a x k) :
    x.comp φ = e.σ'.comp x ∧ (projective_residue_value a φ).map x * k = k.map e.σ' * e.G₀ := by
  obtain ⟨Y, t, q⟩ := h.complex_coordinate_components ex m l
  have u := h.algebraic_adjoin_of_dimension_gap m
  have o := (automorphism_compatible_of_map_constants ex m l).1
  have := e.K.eq_of_coefficient_map_eq o (deriv_eval_eq_sum_linear_coeff_mul_deriv (e := e) e.pad) t.1 (self_adjoint_projection_replace t _ _) (ring_bifiltration_of_mul_right (exists_leibniz_correction (induced_homology_map u.2 _) f₀.1)
    (det_mul _ e.G₀ ▸ (analytic_at_det_of_entries (map_aeval_matrix u.1 e.σ')).isRegular.mul f₀.2) (q ▸ exists_leibniz_correction (induced_homology_map f x) u.2))
  rw [← this] at t
  rw [(exists_unique_local_conjugate m e.pad t.1).unique t (self_adjoint_projection_replace (e.K.tendsto_of_flat_valuation_transfer o (deriv_eval_eq_sum_linear_coeff_mul_deriv (e := e) e.pad) _) _ _), one_mul] at q
  exact ⟨this.symm, q⟩
omit ex m in
theorem exists_generated_affine_relation {z w : a.R} {u : a.Rˣ} (h : (p : a.R) ∣ z - u * w) : IsUnit (x z) ↔ IsUnit (x w) := by
  obtain ⟨t, q⟩ := h
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← IsUnit.mul_iff.trans (and_iff_right (u.isUnit.map x)),
    ← IsLocalRing.residue_ne_zero_iff_isUnit, ← map_mul, eq_add_of_sub_eq q, map_add, map_add, map_mul x, map_mul, map_natCast x,
    (IsLocalRing.residue_eq_zero_iff _).2 (valuation_eq_uniformizer_pow_2 (e := e)), zero_mul, zero_add]
theorem transformed_is_unit_iff (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : WeightedPullbackData D D d α) (o : Over a b η g α) (l : Lift p φ) (l' : Lift p ψ) :
    IsUnit (x (exists_open_root_multiplicity_bound e.H e.μ (projective_residue_value a φ))) ↔ IsUnit (x (η (exists_open_root_multiplicity_bound e.H e.μ (projective_residue_value b ψ)))) := by
  obtain ⟨φ', l₁, c, n⟩ := linear_differential_operator_identity ex m m' w v o l'
  obtain ⟨Y, t, q⟩ := homogeneous_relations_change_basis ex m l₁ l
  have c1 := use e.can e.lt.2.2 _ _ _ (automorphism_compatible_of_map_constants ex m' l').1 a.R
  obtain ⟨-, _, u⟩ := c1.2.2.1 φ' η _ _ _ theta_polynomial_criterion l₁ (c1.2.1 φ' η c.symm) (automorphism_compatible_of_map_constants ex m l₁).1.wn (bifiltration_and_deriv_compatibility_of_over o).1 (bifiltration_and_deriv_compatibility_of_over o).2.1 n
  obtain ⟨-, _, u'⟩ := (use e.can e.lt.2.2 _ _ _ (automorphism_compatible_of_map_constants ex m l₁).1 a.R).2.2.1 φ (.id _) _ _ 1 theta_polynomial_criterion l ⟨Y, self_adjoint_projection_replace t _ _, q⟩
    (automorphism_compatible_of_map_constants ex m l).1.wn one_action_witt_lift ring_bifiltration_one (by rw [com_120, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]; rfl)
  exact (exists_generated_affine_relation u').trans (exists_generated_affine_relation u)
omit ex m in
theorem det_weight_two_submatrix : (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det = exists_open_root_multiplicity_bound e.H e.μ G :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    change _ = 2 ↔ _
    omega) (G.submatrix (fun i : {i // e.H.wt i ⬝ᵥ e.μ = 1} => i.1) fun i => i.1)
theorem linear_map_comp_zero (l : Lift p φ) : integral_matrix_polynomial_bound.projective_residue_value a φ (projective_residue_value a φ) := by
  have o := (automorphism_compatible_of_map_constants ex m l).1
  obtain ⟨g, u, q⟩ := o.wn
  replace q : projective_residue_value a φ = _ := q
  refine ⟨fun i => (e.hH.2.1 ▸ o.flat i :), fun z => ?_, u.1.1.unit, diagonal_eq_weight_matrix (e := e) a.R ▸ q⟩
  rw [q, ← e.hH.2.1, mul_assoc, u.1.2, ← mul_assoc, ← smul_mul_assoc,
    (e.K.g_of_lefschetz_and_symmetric_operators _ _ a.tendsto_of_completion_fixed (Ideal.mem_span_singleton_self _)).bilinear_transform_intertwines, mulVec_mulVec, mul_assoc]
theorem exists_unique_power_series_lift (l : Lift p φ) (l' : Lift p φ') (q : (Fin e.s.m → ℕ) → a.R)
    (h : ∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) (k : ℕ) : ∀ᶠ n in Filter.atTop,
      ∃ Q : transform_compatible e.s.N a.R, projective_residue_value a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (integral_matrix_polynomial_bound.exists_glued_residue_data a (integral_matrix_polynomial_bound.exists_eventual_affine_exponent I)).map φ) * projective_residue_value a φ =
        p ^ k • Q := by
  obtain ⟨Y, ⟨-, q', h', t⟩, w⟩ := homogeneous_relations_change_basis ex m l l'
  obtain rfl : q = q' := funext fun I => (SelfAdjointLieProjection.bounded_comparison_of_total_degree Fact.out (deriv_eval_eq_sum_linear_coeff_mul_deriv (e := e) theta_polynomial_criterion)).compressed_linear_combination
    (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _) ((h I).trans (h' I).symm)
  have j : exists_glued_residue_data e.H (exi_103 a (.id _) 0) = integral_matrix_polynomial_bound.exists_glued_residue_data a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [exists_glued_residue_data, ih, e.hH.2.1]; rfl
  refine (t k).mono fun n s => ?_
  simp only [j, growth_subalgebra.coordinate_integrality_condition_1, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at s
  choose Z z using s
  refine ⟨of Z * projective_residue_value a φ, ?_⟩
  rw [w, ← sub_mul, ← smul_mul_assoc]
  exact congrArg (· * _) (Matrix.ext fun i j => (z i j).trans (by simp))
theorem analytic_growth_of_local_bounds (l : Lift p φ) (o : a.power_series_evaluation_condition x y E) (h : IsUnit (x (exists_open_root_multiplicity_bound e.H e.μ (projective_residue_value a φ)))) : ∃ b ∈ e.𝒜 M, ∃ η c x' φ',
    Over b a η c 1 ∧ (∃ E', b.power_series_evaluation_condition x' y E') ∧ RingHom.comp x' η = x ∧ Lift p φ' ∧ integral_matrix_polynomial_bound.RingBifiltration (projective_residue_value b φ') := by
  obtain ⟨b, m', η, s⟩ := e.F.loc M a m _ fun u => valuation_eq_uniformizer_pow_2 (isUnit_of_dvd_unit (map_natCast x p ▸ map_dvd x u) h)
  obtain ⟨x', rfl, -⟩ := s.2.2.2.2.2 _ x e.pad.2 h
  obtain ⟨ψ, l', -, n⟩ := linear_differential_operator_identity ex m' m (Nat.coprime_one_left p) orbit_approximation_even_scale s.1.2 l
  obtain ⟨ψ', ⟨l₁, _, ⟨Y, t, rfl⟩, f⟩, -⟩ := (use e.can e.lt.2.2 _ _ _ (automorphism_compatible_of_map_constants ex m' l').1 a.R).2.2.2.2 (by
    have := s.2.1
    rw [exists_open_root_multiplicity_bound, RingHom.map_det] at this
    exact show IsUnit (exists_open_root_multiplicity_bound e.H e.μ (projective_residue_value b ψ)) from map_one_intertwine_iff.1 n ▸ this)
  exact ⟨b, m', η, 1, x', ψ', s.1.2, ⟨E, s.2.2.2.2.1 _ _ _ o⟩, rfl, l₁,
    weight_inequality_of_eventual_comparison.2 (((automorphism_compatible_of_map_constants ex m' l').lift m' l₁ (self_adjoint_projection_replace t _ _)).lift_unique_of_jacobian m' (automorphism_compatible_of_map_constants ex m' l₁) ▸ f)⟩
theorem symplectic_similitude_product_transport {b : AnalyticLocalSection e.v C e.s M} {c : AnalyticLocalSection e.v C e.s 3} (m' : b ∈ e.𝒜 M) (m'' : c ∈ e.𝒜 3) (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R)
    (s : SamePowerClasses b c j.toRingHom) (s' : SamePowerClasses a c (j.trans ι).toRingHom) {ψ} (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) :
    (projective_residue_value b ψ).map ι = projective_residue_value a φ := by
  obtain ⟨χ, u⟩ := exists_conjugate_endomorphism j ψ
  have l' := exists_compatible_lift ι l h
  have t := automorphism_compatible_of_map_constants ex m'' (exists_compatible_lift j l' u)
  rw [(automorphism_compatible_of_map_constants ex m' l').lift_unique_of_jacobian m' (t.pull m' m'' (RingHom.ext fun f => (u f).symm) s l'),
    (automorphism_compatible_of_map_constants ex m l).lift_unique_of_jacobian m (t.pull m m'' (RingHom.ext fun f => ((congrArg ι (u f)).trans (h _)).symm) s' l)]
  rfl

end finite_scale_index.observable_filtration_of_binary_height_bound.N
