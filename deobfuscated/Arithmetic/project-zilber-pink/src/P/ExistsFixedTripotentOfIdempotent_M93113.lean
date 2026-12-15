import P.LiftResidueArray_M03519
import P.TendstoOfFlatValuationTransfer_M00576
import P.NormKroneckerEqMul_M86032

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.observable_filtration_of_binary_height_bound.N
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.RankedValueSpace.A finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open integral_matrix_polynomial_bound (PadicComplexValuation AnalyticLocalSection WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over)

section
variable {p : ℕ} {R V : Type} [CommRing R] [CommRing V] {X : Set (R →+* V)} {f g : R}
variable (p X) in
def polynomial_ideal_point_set_condition : Prop := ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ X, IsUnit (x f)
theorem polynomial_ideal_point_set_condition.exists_column_choice_for_det_product (h : polynomial_ideal_point_set_condition p X) (q : Prime (p : R)) (n : ¬ (p : R) ∣ g) : polynomial_ideal_point_set_condition p {x ∈ X | IsUnit (x g)} := fun f c =>
  (h (f * g) fun d => (q.dvd_or_dvd d).elim c n).imp fun x u =>
    have := IsUnit.mul_iff.1 (map_mul x f g ▸ u.2); ⟨⟨u.1, this.2⟩, this.1⟩
variable (h : polynomial_ideal_point_set_condition p X) (r : IsRegular (p : V)) (n : ¬ IsUnit (p : V))
include h r n
theorem polynomial_ideal_point_set_condition.galois_prime_set_estimate (k : ℕ) (e : ∀ x ∈ X, (p : V) ^ k ∣ x f) : (p : R) ^ k ∣ f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    obtain ⟨g, rfl⟩ : (p : R) ∣ f := by_contra fun c => (h f c).elim fun x u =>
      n (isUnit_of_dvd_unit ((dvd_pow_self _ k.succ_ne_zero).trans (e x u.1)) u.2)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih fun x u => ?_)
    obtain ⟨z, t⟩ := e x u
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact ⟨z, r.left t⟩
theorem polynomial_ideal_point_set_condition.eq (c : comm_ring_condition p R) (e : ∀ x ∈ X, x f = x g) : f = g := sub_eq_zero.1 (eq_zero_of_forall_pow_dvd c.2 fun k => by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h.galois_prime_set_estimate r n k fun x u => by rw [map_sub, e x u, sub_self]; exact dvd_zero _)
end

def norm_sq_mul_pow_le_sum_of_squares {Q} (h : uniform_paired_coordinate_condition Q) (s : HomogeneousMonomialCircuit) : ℕ := @Nat.find _ (Classical.decPred _) (h _ _ s.H s.hH.1)
theorem find_le_of_exists_le {P : ℕ → Prop} {b : ℕ} (h : ∃ c, P c) (k : ∃ c ≤ b, P c) : @Nat.find _ (Classical.decPred _) h ≤ b :=
  let ⟨_, l, k⟩ := k; (@Nat.find_min' _ (Classical.decPred _) h _ k).trans l
theorem use {Q} (h : uniform_paired_coordinate_condition Q) {s : HomogeneousMonomialCircuit} {p : ℕ} [Fact p.Prime] (l : norm_sq_mul_pow_le_sum_of_squares h s < p) : Q p s.H s.μ ⊤ (norm_sq_mul_pow_le_sum_of_squares h s) :=
  (@Nat.find_spec _ (Classical.decPred _) (h _ _ s.H s.hH.1)).2 ⊤ p _ Fact.out l (MonotoneOrbitBounds.finsupp_weight_bound s)

structure RationalBoxApproximation {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (p : ℕ) [Fact p.Prime] extends HomogeneousMonomialCircuit where
  v : PadicComplexValuation p
  c : complex_coordinate_condition D.n ℝ
  𝔱 : RootCorootAxioms D.n
  δ : transform_compatible D.n ℚ
  (r m N : ℕ)
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (integral_matrix_polynomial_bound.IntegerRingDomain C s K₁ N)
  𝒜 : ∀ M, Set (AnalyticLocalSection v C s M)
  F : integral_matrix_polynomial_bound.PrimeToLevelCover v C s H 𝒜 𝒢 r m c 𝔱
  eventually_distance_bound_of_rationality : r.Coprime p
  weighted_monomial_mem : integral_matrix_polynomial_bound.MatrixSplittingConditions v C r m c 𝔱 δ
  pad : comm_ring_condition p v.V
  σ : ℂ ≃+* ℂ
  σ' : v.V →+* v.V
  ranked_height_criterion : v.theta_ratio_frobenius_congruence σ ∧ ∀ x, (σ' x : ℂ) = σ x
  a₀ : AnalyticLocalSection v C s 3
  x₀ : a₀.R →+* v.V
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  initial_evaluation : a₀ ∈ 𝒜 3 ∧ a₀.power_series_evaluation_condition x₀ c E₀
  G₀ : transform_compatible s.N v.V
  K : PrimeAdicLiftingHypotheses p H μ ⊤
  isi_100 : SelfAdjointLieProjection.bounded_product_ring_adic_lifting_condition
  mor : SelfAdjointLieProjection.integral_valuation_hypothesis
  can : SelfAdjointLieProjection.small_integral_dedekind_field_condition
  lt : norm_sq_mul_pow_le_sum_of_squares SelfAdjointLieProjection.projection_inverse_identities toHomogeneousMonomialCircuit < p ∧ norm_sq_mul_pow_le_sum_of_squares mor toHomogeneousMonomialCircuit < p ∧ norm_sq_mul_pow_le_sum_of_squares can toHomogeneousMonomialCircuit < p
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalBoxApproximation C p} {M M' d d' : ℕ} {a : AnalyticLocalSection e.v C e.s M} {b : AnalyticLocalSection e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : transform_compatible D.n ℚ} {x : a.R →+* e.v.V} {k : transform_compatible e.s.N e.v.V} {y : complex_coordinate_condition D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R} {G : transform_compatible e.s.N a.R}
variable (e) in
abbrev commuting_span_involution_bound : transform_compatible e.s.N e.v.V →+* transform_compatible e.s.N ℂ := e.v.V.subtype.mapMatrix
theorem growth_bounds_of_inj_on : Function.Injective (commuting_span_involution_bound e) := Matrix.map_injective Subtype.val_injective
theorem exists_fixed_tripotent_of_idempotent {z : e.v.V} : ¬ IsUnit z ↔ e.v.V.valuation z < 1 := (e.v.V.valuation_lt_one_iff z)
theorem valuation_eq_uniformizer_pow_2 : ¬ IsUnit (p : e.v.V) := exists_fixed_tripotent_of_idempotent.2 e.v.lt
variable (a φ G) in
def exi_103 : ScaledLaurentMonomialData e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, G⟩
theorem weierstrass_invariants_and_torsion_mem (m : a ∈ e.𝒜 M) : SelfAdjointLieProjection.BoundedProductRing p a.t := ⟨⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩, (e.F.dom M a m).1, a.exists_unique_adic_variable_lift⟩
theorem linear_dependence_of_minpoly_degree_bound (m : a ∈ e.𝒜 M) : Prime (p : a.R) := (e.isi_100 p _ _ _ Fact.out (weierstrass_invariants_and_torsion_mem m)).1
theorem local_condition_of_mem_1 (m : a ∈ e.𝒜 M) : SelfAdjointLieProjection.SplitAdicFrameConditions p e.H ⊤ (exi_103 a φ G) :=
  ⟨⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩, (e.isi_100 p _ _ _ Fact.out (weierstrass_invariants_and_torsion_mem m)).2.2.2.1, a.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ a.is_algebraic_of_forall_valuation_subrings⟩
theorem translated_coordinate_estimate : SelfAdjointLieProjection.parity_subring e.H e.μ ⊤ (exi_103 a φ G) := ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => by
  have := e.hH.2.2 i
  rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
  change _ = 0 ↔ _
  omega), a.translated_coordinate_estimate⟩
theorem estimate_of_scale_separation (m : a ∈ e.𝒜 M) (l : Lift p φ) (w : differential_family_bound p e.H e.μ ⊤ G)
    (f : ∀ i, differential_transform_compatible e.H (exi_103 a φ G) (exi_103 a φ G) (a.d i) (.id _) φ G) : (exi_103 a φ G).AffineRelationSystem p e.H e.μ ⊤ :=
  have o := local_condition_of_mem_1 (φ := φ) (G := G) m
  ⟨⟨o.1, l⟩, o.2, o.3, o.4, o.5, translated_coordinate_estimate, fun i => by simpa [differential_transform_compatible, exi_103, a.dt] using f i, w⟩
theorem weight_inequality_of_eventual_comparison {R : Type} [CommRing R] {G : transform_compatible e.s.N R} : integral_matrix_polynomial_bound.RingBifiltration G ↔ RingBifiltration e.H e.μ G := forall₂_congr fun i j => by
  have := e.hH.2.2 i; have := e.hH.2.2 j
  exact imp_congr_left (by rw [Fin.lt_def]; omega)
theorem diagonal_eq_weight_matrix (R : Type) [CommRing R] : diagonal (fun c => (p : R) ^ (2 - e.s.w c : ℕ)) = bounded_bilinear_relation_complexity p e.H e.μ R :=
  congrArg diagonal (funext fun i => congrArg _ (by have := e.hH.2.2 i; omega))
theorem exi_119 (m : a ∈ e.𝒜 M) : 3 ∣ M := let ⟨⟨k, h, _⟩, _⟩ := e.F.norm_kronecker_eq_mul M a m; ⟨k, h⟩
theorem lift_unique_of_jacobian (m : a ∈ e.𝒜 M) (h : a.power_series_evaluation_condition x y E) (h' : a.power_series_evaluation_condition x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'
  have : γ.1 = 1 := Matrix.ext fun i j => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((mem_congruence_image_iff.1
    (((e.weighted_monomial_mem.tower_1 (p * ((γ.1 - 1) i j).natAbs + 1) 0 (by simp)).1 y y (germ_expression_refl (integral_condition_of_series_eval h))).2 γ (generated_le_of_subset (exi_119 m) g)
      (u ▸ germ_expression_refl (integral_condition_of_series_eval h))).1).2 i j) (by
    have := Nat.le_mul_of_pos_left ((γ.1 - 1) i j).natAbs (Fact.out : p.Prime).pos
    rw [Int.natAbs_natCast, ← Matrix.sub_apply]; omega))
  rw [this, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
theorem exists_invariant_of_bounded_degree (m : a ∈ e.𝒜 M) (o : Over a b η g α) (h : a.power_series_evaluation_condition x y E) :
    ∃ E', b.power_series_evaluation_condition (x.comp η) (trdeg_of_independent_coordinate_polynomials α y) E' ∧ E' * intermediate_field_of_polynomial_hypotheses α = commuting_span_involution_bound e (g.1.map x) * E := by
  obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [lift_unique_of_jacobian m u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem sta_101 (m : a ∈ e.𝒜 M) (o : Over a b η 1 1) (h : a.power_series_evaluation_condition x y E) : b.power_series_evaluation_condition (x.comp η) y E := by
  obtain ⟨F, u, w⟩ := exists_invariant_of_bounded_degree m o h
  rw [transform_single_one, Matrix.mul_one, Units.val_one, Matrix.map_one _ (map_zero x) (map_one x), map_one, Matrix.one_mul] at w
  rwa [trace_one_ne_zero_of_finite_extension, w] at u
theorem bifiltration_and_deriv_compatibility_of_over (o : Over a b η g α) : valuation_transform_condition e.H ⊤ g.1 ∧ RingBifiltration e.H e.μ g.1 ∧
    ∀ i, differential_transform_compatible e.H (exi_103 a (.id _) 0) (exi_103 b (.id _) 0) (a.d i) (RingHom.id _) η g.1 :=
  ⟨⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩, weight_inequality_of_eventual_comparison.1 o.2.1, fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q⟩

variable (a x) in
def matrix_specialization_condition (α : transform_compatible D.n ℚ) (k : transform_compatible e.s.N e.v.V) : Prop := ∃ E, a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials α e.c) E ∧ E * intermediate_field_of_polynomial_hypotheses α = commuting_span_involution_bound e k * e.E₀
variable (a x k) in
def NumberFieldGenerationBounds : Prop := ∃ d α, Nat.Coprime d p ∧ WeightedPullbackData D D d α ∧ matrix_specialization_condition a x α k
theorem uniform_pair_independence (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : Over a b η g β) (h : a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials α e.c) E) :
    matrix_specialization_condition a x α k ↔ matrix_specialization_condition b (x.comp η) (β * α) (g.1.map x * k) := by
  obtain ⟨F, u, w⟩ := exists_invariant_of_bounded_degree m o h
  rw [← action_iff_mul_action] at u
  refine ⟨fun ⟨_, t, s⟩ => ⟨F, u, ?_⟩, fun ⟨_, t, s⟩ => ⟨E, h, ?_⟩⟩
  · rw [matrix_lift_mul_2, ← Matrix.mul_assoc, w, lift_unique_of_jacobian m h t, Matrix.mul_assoc, s, map_mul, Matrix.mul_assoc]
  · rw [lift_unique_of_jacobian m' t u, matrix_lift_mul_2, ← Matrix.mul_assoc, w, map_mul, Matrix.mul_assoc, Matrix.mul_assoc] at s
    obtain ⟨z, q⟩ := ((g.isUnit.map x.mapMatrix).map (commuting_span_involution_bound e)).exists_left_inv
    have q : z * commuting_span_involution_bound e (g.1.map x) = 1 := q
    rw [← Matrix.one_mul (E * _), ← q, Matrix.mul_assoc, s, ← Matrix.mul_assoc, q, Matrix.one_mul]
theorem NumberFieldGenerationBounds.map (h : NumberFieldGenerationBounds a x k) (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : WeightedPullbackData D D d β) (o : Over a b η g β) :
    NumberFieldGenerationBounds b (x.comp η) (g.1.map x * k) :=
  let ⟨_, _, c', u', E, t⟩ := h; ⟨_, _, c.mul_left c', weighted_pullback_comp u u', (uniform_pair_independence m m' o t.1).1 ⟨E, t⟩⟩
variable (e) in
def PositiveTraceInvolution (P : ∀ {M} (a : AnalyticLocalSection e.v C e.s M), (a.R →+* e.v.V) → transform_compatible e.s.N e.v.V → Prop) : Prop := ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M',
  ∀ η g d α, Nat.Coprime d p → WeightedPullbackData D D d α → Over a b η g α → ∀ x k, NumberFieldGenerationBounds a x k → (P a x k ↔ P b (x.comp η) (g.1.map x * k))
variable {P : ∀ {M} (a : AnalyticLocalSection e.v C e.s M), (a.R →+* e.v.V) → transform_compatible e.s.N e.v.V → Prop}
theorem con_101 (i : PositiveTraceInvolution e P) {Q : Prop} (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : WeightedPullbackData D D d β) (o : Over a b η g β)
    (u' : WeightedPullbackData D D d α) (h : a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials α e.c) E) :
    (∃ k, matrix_specialization_condition a x α k ∧ (P a x k ↔ Q)) ↔ ∃ k, matrix_specialization_condition b (x.comp η) (β * α) k ∧ (P b (x.comp η) k ↔ Q) := by
  have t := fun k s => i _ _ a m b m' η g d β c u o x k ⟨d, α, c, u', s⟩
  refine ⟨fun ⟨k, s, q⟩ => ⟨_, (uniform_pair_independence m m' o h).1 s, (t k s).symm.trans q⟩, fun ⟨k, s, q⟩ => ?_⟩
  obtain ⟨z, w⟩ := (g.isUnit.map x.mapMatrix).exists_right_inv
  rw [← one_mul k, ← w, mul_assoc] at s q
  exact ⟨_, (uniform_pair_independence m m' o h).2 s, (t _ ((uniform_pair_independence m m' o h).2 s)).trans q⟩
theorem exists_specialization_preserving_predicate (i : PositiveTraceInvolution e P) (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : WeightedPullbackData D D d α) (h : a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials α e.c) E) :
    ∃ k, matrix_specialization_condition a x α k ∧ (P a x k ↔ P e.a₀ e.x₀ 1) := by
  obtain ⟨-, b, combine_algebra_blocks, j, s⟩ := e.F.norm_kronecker_eq_mul M a m
  have X := (integral_condition_of_series_eval e.initial_evaluation.2).choose_spec.1
  have u1 : WeightedPullbackData D D d 1 := weighted_pullback_self u.1
  have h_loc_18639 := (trace_one_ne_zero_of_finite_extension e.c).symm ▸ e.initial_evaluation.2
  obtain ⟨e₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, q₁, v₁⟩ := e.F.exists_pullback_evaluation 1 d α e.c b combine_algebra_blocks _ _ (Nat.coprime_one_left p) c u X (sta_101 m s.2 h)
  obtain ⟨e₂, m₂, x₂, η₂, g₂, ⟨E₂, o₂⟩, q₂, v₂⟩ := e.F.exists_pullback_evaluation 1 d 1 e.c e.a₀ e.initial_evaluation.1 _ _ (Nat.coprime_one_left p) c u1 X h_loc_18639
  obtain ⟨e₃, m₃, ξ₁, ξ₂, f₁, f₂, x₃, w₁, w₂, rfl, rfl, E₃, residue_measure_scale⟩ := e.F.meet _ e₁ m₁ e₂ m₂ _ _ _ _ _ o₁ o₂
  rw [← trace_one_ne_zero_of_finite_extension e.c] at o₁ o₂ residue_measure_scale
  rw [con_101 i m combine_algebra_blocks c u1 s.2 u h, ← q₁, one_mul, ← mul_one α, ← con_101 i m₁ combine_algebra_blocks c u v₁ u1 o₁, ← mul_one (1 : transform_compatible D.n ℚ),
    ← con_101 i m₃ m₁ c u1 w₁ u1 residue_measure_scale, con_101 i m₃ m₂ c u1 w₂ u1 residue_measure_scale, mul_one (1 : transform_compatible D.n ℚ), con_101 i m₂ e.initial_evaluation.1 c u1 v₂ u1 o₂, q₂, mul_one]
  exact ⟨1, ⟨_, h_loc_18639, by rw [transform_single_one, map_one, Matrix.mul_one, Matrix.one_mul]⟩, Iff.rfl⟩
theorem predicate_iff_base_point (i : PositiveTraceInvolution e P) (m : a ∈ e.𝒜 M) (h : NumberFieldGenerationBounds a x k) : P a x k ↔ P e.a₀ e.x₀ 1 := by
  obtain ⟨d, α, c, u, E, t, s⟩ := h
  obtain ⟨k', ⟨E', t', s'⟩, q⟩ := exists_specialization_preserving_predicate i m c u t
  rwa [growth_bounds_of_inj_on (mul_right_cancel_of_evaluation e.initial_evaluation.2 (s.symm.trans (lift_unique_of_jacobian m t t' ▸ s')))]
theorem definable_of_coordinate_preservation (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : WeightedPullbackData D D d α) (h : a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials α e.c) E) : ∃ k, matrix_specialization_condition a x α k :=
  (exists_specialization_preserving_predicate (P := fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) m c u h).imp fun _ => And.left
theorem NumberFieldGenerationBounds.algebraic_adjoin_of_dimension_gap (h : NumberFieldGenerationBounds a x k) (m : a ∈ e.𝒜 M) : valuation_transform_condition e.H ⊤ k ∧ RingBifiltration e.H e.μ k :=
  (predicate_iff_base_point (P := fun _ _ k => valuation_transform_condition e.H ⊤ k ∧ RingBifiltration e.H e.μ k) (fun _ _ _ _ _ _ _ g _ _ _ _ o x k _ => by
    have u := map_aeval_matrix (bifiltration_and_deriv_compatibility_of_over o).1 x
    have f := induced_homology_map (bifiltration_and_deriv_compatibility_of_over o).2.1 x
    refine ⟨fun t => ⟨siegel_arithmetic_action_mul u t.1, exists_leibniz_correction f t.2⟩, fun t => ?_⟩
    rw [← nonsing_inv_mul_cancel_left _ k (analytic_at_det_of_entries u)]
    exact ⟨siegel_arithmetic_action_mul (eval_fixed_of_mem u) t.1, exists_leibniz_correction (exists_nonzero_product_inv_mem f (analytic_at_det_of_entries u)) t.2⟩) m h).2 ⟨one_action_witt_lift, ring_bifiltration_one⟩
theorem mem_top_neighborhood (h : y ∈ D.X) (c) : y ∈ D.analytic_sequence_of_auxiliary_hypotheses ⊤ c := ⟨h, by
  rw [pi_eq_sum_univ' (y - c)]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [cartier_operator_of_perfect_field, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)⟩
theorem den (m : a ∈ e.𝒜 M) : polynomial_ideal_point_set_condition p {x | ∃ k, NumberFieldGenerationBounds a x k} := fun f n => by
  obtain ⟨⟨M, rfl, c⟩, -⟩ := e.F.norm_kronecker_eq_mul M a m
  obtain ⟨b, combine_algebra_blocks, η, l⟩ := e.F.loc _ a m f n
  obtain ⟨x, y, E, o⟩ := (e.F.dom _ b combine_algebra_blocks).2
  obtain ⟨α, x', E', ⟨⟨j, u⟩, -⟩, o', t⟩ := e.F.specialization_norm_condition M c a m ⊤ (.inl rfl) _ y (mem_top_neighborhood (integral_condition_of_series_eval o).choose_spec.1 _) E 1 1 (fun _ => f)
    (sta_101 combine_algebra_blocks l.1.2 o) (by simpa using l.2.1.map x)
  exact ⟨x', (definable_of_coordinate_preservation m (e.eventually_distance_bound_of_rationality.pow_left j) u o').imp fun _ s => ⟨_, _, e.eventually_distance_bound_of_rationality.pow_left j, u, s⟩, by simpa using t⟩

end finite_scale_index.observable_filtration_of_binary_height_bound.N
