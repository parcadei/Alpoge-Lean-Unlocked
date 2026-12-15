import P.ValMapRingHom_M33879
import P.TendstoOfFlatValuationTransfer_M00576
import P.DerivEvalEqSumLinearCoeffMulDeriv_M04843
import P.ExistsBoundedCounterexampleCondition_M38479

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration IsLocalRing MvPowerSeries
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p}
theorem integral_matrix_of_induction {Q : ∀ {n l : ℕ}, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l → ℕ → growth_subalgebra.IntegralLieBracketBasis l → Prop} (h : growth_subalgebra.box_parametrization_principle Q) : IntegralMatrixHypotheses fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem integral_matrix_of_top_bound {Q : ∀ (_ : ℕ) {n l : ℕ}, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop} (h : uniform_paired_coordinate_condition Q) :
    IntegralMatrixHypotheses fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := (integral_matrix_of_induction h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ prod_vars_is_homogeneous l (weight_add_degree_le e.toHomogeneousMonomialCircuit)⟩
theorem residue_weighted_subobject {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : embedding_family_condition Q) : IntegralMatrixHypotheses fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h g.toHomogeneousMonomialCircuit; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem integral_hypotheses_of_uniform_bound {Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop} (h : uniform_matrix_algebra_condition Q) : IntegralMatrixHypotheses fun e => ∃ c, Q e c :=
  fun D C g s => let ⟨c, h0, u⟩ := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
variable (e) in
structure PrimeAdicLiftingHypotheses : Prop where
  k : MonotoneOrbitBounds.PrimeAdicLiftingHypotheses p e.H e.μ ⊤
  fb : ∀ m (R : Type) [CommRing R] (a : ScaledLaurentMonomialData _ m R), a.AffineRelationSystem p e.H e.μ ⊤ → exists_unique_controlled_fiber_map_of_lift p e.H e.μ ⊤ a
  exists_bounded_degree_coefficients : automorphic_norm_condition_1
  rel : ∀ (F : Type) [CommRing F] (A : Subring F) (j : e.W →+* F), (∀ w, j w ∈ A) → ∀ g ∈ growth_subalgebra.G e.H ⊤ A,
    Lie.ProductFieldAutomorphism e.H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ growth_subalgebra.G e.H ⊤ A, g * g' = 1
theorem affine_relation_system_of_lt_prime (w : automorphic_norm_condition_1) {c : ℕ} (l : c < p) {F : Type} [CommRing F] {A : Subring F} (j : e.W →+* F) (h : ∀ w, j w ∈ A) : growth_subalgebra.AffineRelationSystem c A := by
  obtain ⟨a, b, t⟩ : IsCoprime (c.factorial : e.W) p := Nat.Coprime.cast (prod_vars_is_homogeneous.coprime_factorial_of_lt l).symm
  obtain ⟨u, s⟩ := (isUnit_of_mul_isUnit_right (MonotoneOrbitBounds.determinant_valuation_le (z := a * c.factorial) (w.2 p e.toLoc).2.1.2
    (Ideal.mem_span_singleton'.2 ⟨-b, by linear_combination -t⟩))).exists_left_inv
  exact ⟨j u, h u, by simpa using congrArg j s⟩
theorem exists_adic_lifting_threshold (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (fb : ComplexMatrixHypotheses) (w : automorphic_norm_condition_1) : IntegralMatrixHypotheses PrimeAdicLiftingHypotheses := ((integral_matrix_of_top_bound (MonotoneOrbitBounds.exists_adic_lifting_threshold ty nat exists_congruent_lift_of_small_coordinates)).eve_100 ((integral_matrix_of_top_bound fb).eve_100
  (integral_matrix_of_induction growth_subalgebra.number_field_valuation_condition_holds_1))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (affine_relation_system_of_lt_prime w l j h)).2.1⟩
variable {L L' d : ℕ} {a : AnalyticLocalSection e.w 𝒞 e.s L} {b : AnalyticLocalSection e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : transform_compatible e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : transform_compatible D.n ℚ}
theorem matrix_lift_of_local_data {φ₀} (h : SelfAdjointLieProjection e.H (e.exi_103 a φ₀) I x x' Y) : matrix_lift_condition a I x x' Y := fun _ => MonotoneOrbitBounds.self_adjoint_projection_replace h _ _
theorem matrix_lift_map (h : matrix_lift_condition a I x x' Y) (τ : A →+* B) {J : Ideal B} (l : I ≤ J.comap τ) : matrix_lift_condition a J (τ.comp x) (τ.comp x') (Y.map τ) :=
  fun φ => self_adjoint_lie_projection_map (h φ) τ l
theorem filtered_condition_iff : matrix_endomorphism_condition a φ G x k ↔ valuation_transform_condition e.H ⊤ k ∧ RingBifiltration e.H e.μ k ∧ ∃ G₁, transform_compatible_at e a φ x G₁ ∧ com_120 φ G₁ G k :=
  ⟨fun ⟨φ₀, l, u, v, G₁, w, z⟩ => ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩, fun ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩ => ⟨φ₀, l, u, v, G₁, w, z⟩⟩
theorem matrix_endomorphism_map (h : matrix_endomorphism_condition a φ G x k) (τ : A →+* B) {ψ : B →+* B} (t : ψ.comp τ = τ.comp φ) :
    matrix_endomorphism_condition a ψ (G.map τ) (τ.comp x) (k.map τ) := let ⟨φ₀, l, u⟩ := h; ⟨φ₀, l, invariant_family_map u τ t⟩
theorem exists_monic_division_degree_bound (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : e.v.ν u.1 ≤ e.v.ν v.1) : v ∣ u :=
  have z : v.1 ≠ 0 := fun t => z (Subtype.ext t)
  ⟨⟨u.1 / v.1, (e.valuation_le_pow_of_mem_pow _).2 (by rw [map_div₀]; exact div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
theorem exists_span_pow_le_span (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : u ∈ maximalIdeal _) : ∃ k, Ideal.span {u} ^ k ≤ Ideal.span {v} := by
  obtain ⟨k, t⟩ := exists_pow_lt_of_lt_one (e.v.ν.pos fun t => z (Subtype.ext t)) ((homogeneous_relation_matrix e u).1 h)
  exact ⟨k, by rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]; exact exists_monic_division_degree_bound e z (by simpa using t.le)⟩
theorem prime_mem_maximal_ideal_1 (e : Loc p) : (p : e.w.V) ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 e.w.lt
theorem linear_polynomial_independence_bound {x x' : a.R →+* e.w.V} (m : dist_le_of_observable_family_close (maximalIdeal _) x x') :
    ∃ ϖ ∈ maximalIdeal e.w.V, (p : e.w.V) ∈ Ideal.span {ϖ} ∧ dist_le_of_observable_family_close (Ideal.span {ϖ}) x x' := by
  classical
  obtain ⟨f, h, -⟩ := a.exists_unique_adic_variable_lift
  have t : ((f.comp MvPolynomial.C).comp (Int.castRingHom (ZMod p))).FiniteType := (RingHom.FiniteType.comp
    (.of_finitePresentation ((RingHom.etale_iff_formallyUnramified_and_smooth f).1 h).2.finitePresentation)
    (RingHom.finiteType_algebraMap.2 inferInstance)).comp (.of_surjective _ (ZMod.ringHom_surjective _))
  rw [Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ _), RingHom.finiteType_algebraMap] at t
  obtain ⟨s, hs⟩ := t.1
  choose u hu using Ideal.Quotient.mk_surjective (I := Ideal.span {(p : a.R)})
  let T : Finset e.w.V := insert (p : e.w.V) (s.image fun r => x' (u r) - x (u r))
  obtain ⟨ϖ, w⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (T : Set e.w.V)) ⟨T, rfl⟩
  have w : ∀ v ∈ T, v ∈ Ideal.span {ϖ} := fun v h => w.le (Ideal.subset_span h)
  have exists_uniform_valuation_bound_of_is_algebraic := w p (Finset.mem_insert_self _ _)
  refine ⟨ϖ, (Ideal.span_le (s := T)).2 (fun v h => ?_) (‹_ = Submodule.span _ {ϖ}›.ge (Submodule.mem_span_singleton_self _)), exists_uniform_valuation_bound_of_is_algebraic, fun r => ?_⟩
  · obtain rfl | h := Finset.mem_insert.1 h
    · exact prime_mem_maximal_ideal_1 _
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h; exact m _
  let q : ∀ x : a.R →+* e.w.V, a.R ⧸ Ideal.span {(p : a.R)} →+* e.w.V ⧸ Ideal.span {ϖ} := fun x =>
    Ideal.quotientMap _ x (span_singleton_le_comap x (map_natCast x p ▸ exists_uniform_valuation_bound_of_is_algebraic))
  have : (q x').toIntAlgHom = (q x).toIntAlgHom := AlgHom.ext_of_adjoin_eq_top hs fun r h => by
    rw [← hu r]; exact Ideal.Quotient.eq.2 (w _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)))
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ r))
namespace PrimeAdicLiftingHypotheses
variable (κ : PrimeAdicLiftingHypotheses e)
include κ
theorem binary_cubic_covariant_holds : 3 < p := κ.k.hp.2
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv (P : comm_ring_condition p A) : BoundedMatrixComparison p (Ideal.span {(p : A)}) p := MonotoneOrbitBounds.exists_adic_divided_powers prod_vars_is_homogeneous κ.binary_cubic_covariant_holds P
theorem g_of_lefschetz_and_symmetric_operators (P : comm_ring_condition p A) : PairedRepresentationBounds e.H e.μ A := κ.k.g_of_lefschetz_and_symmetric_operators A _ P.2 (Ideal.mem_span_singleton_self _)
theorem ad_mul_vec_decomposition : comm_ring_condition p e.W := (κ.exists_bounded_degree_coefficients.2 p e.toLoc).2.1
theorem has_lift : Lift p e.valuation_ring_endomorphism := (κ.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.1
theorem maximal_ideal_eq_span_prime : maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, t⟩ := (κ.exists_bounded_degree_coefficients.2 p e.toLoc).1.2; t.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem power_series_map_of_derivations : (maximalIdeal e.w.V).comap e.ι = Ideal.span {(p : e.W)} :=
  ((κ.maximal_ideal_eq_span_prime ▸ maximalIdeal.isMaximal e.W).eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top)
    (span_singleton_le_comap _ (map_natCast e.ι p ▸ prime_mem_maximal_ideal_1 _))).symm
theorem preserves_sum_symplectic_forms {g : transform_compatible e.s.N e.K} (h : g ∈ growth_subalgebra.G e.H ⊤ ⊤) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ ∈ growth_subalgebra.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', u, v⟩ := κ.rel _ ⊤ e.W.subtype (fun _ => trivial) g h
  rw [inv_eq_right_inv v]; exact ⟨v, mul_eq_one_comm.1 v, u⟩
theorem inv_mem_and_exists_lift {g : transform_compatible e.s.N e.K} (h : g ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring) :
    g⁻¹ ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring ∧ ∃ k : transform_compatible e.s.N e.W, k.map e.W.subtype = g ∧ valuation_transform_condition e.H ⊤ k := by
  obtain ⟨s, t, g', u, v⟩ := κ.rel _ _ e.W.subtype (fun w => w.2) g h
  have t' := (κ.rel _ _ e.W.subtype (fun w => w.2) g' u).2.1
  have i : Function.Injective fun M : transform_compatible e.s.N e.W => M.map e.W.subtype := Matrix.map_injective Subtype.val_injective
  refine ⟨inv_eq_right_inv v ▸ u, of fun i j => ⟨_, t i j⟩, rfl, ⟨.of_mul_eq_one (of fun i j => ⟨_, t' i j⟩) (i
    (Matrix.map_mul.trans (v.trans (Matrix.map_one _ rfl rfl).symm))), fun z => i ?_⟩, fun _ _ _ => trivial⟩
  simp only [Matrix.map_mul, ← map_matrix_ad, ← map_mul_vec_comp_eq_comp_mul_vec]
  exact s.2 _
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : BoundedMatrixComparison p I π) (m : dist_le_of_observable_family_close (Ideal.span {π}) x x')
include P m
theorem exists_unique_self_adjoint_projection : ∃ Y, matrix_lift_condition a I x x' Y :=
  let ⟨_, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha; (κ.k.ty _ _ _ (MonotoneOrbitBounds.affine_relations_of_lift e ha l) A I π x x' P m).1.exists.imp fun _ => matrix_lift_of_local_data
theorem matrix_lift_unique_1 (h : matrix_lift_condition a I x x' Y) (h' : matrix_lift_condition a I x x' Y') : Y = Y' :=
  let ⟨_, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha; (κ.k.ty _ _ _ (MonotoneOrbitBounds.affine_relations_of_lift e ha l) A I π x x' P m).1.unique (h _) (h' _)
theorem projection_congruent_one (h : matrix_lift_condition a I x x' Y) : valuation_transform_condition e.H ⊤ Y ∧ growth_subalgebra.coordinate_integrality_condition_1 (Ideal.span {π}) Y 1 :=
  let ⟨_, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha; ((κ.k.ty _ _ _ (MonotoneOrbitBounds.affine_relations_of_lift e ha l) A I π x x' P m).2 Y (h _)).imp_right (·.1)
theorem matrix_lift_trans (h : matrix_lift_condition a I x x' Y) (m' : dist_le_of_observable_family_close (Ideal.span {π}) x' x'') (h' : matrix_lift_condition a I x' x'' Y') : matrix_lift_condition a I x x'' (Y' * Y) :=
  let ⟨_, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha; matrix_lift_of_local_data (((κ.k.ty _ _ _ (MonotoneOrbitBounds.affine_relations_of_lift e ha l) A I π x x' P m).2 Y (h _)).2.2.2 _ _ m' (h' _))
theorem eq_of_coefficient_map_eq (h : matrix_lift_condition a I x x' Y) (f : RingBifiltration e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨_, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha
  obtain rfl := κ.k.eq_of_coefficient_map_eq (MonotoneOrbitBounds.affine_relations_of_lift e ha l) P m (h _) f
  exact ⟨rfl, κ.matrix_lift_unique_1 ha P m h (matrix_lift_of_local_data (κ.k.tendsto_of_flat_valuation_transfer (MonotoneOrbitBounds.affine_relations_of_lift e ha l) P x))⟩
theorem algebraic_relation_of_cofinite_specializations {c} (h : ∀ i, a.d i c = 0) : x c = x' c := by
  obtain ⟨φ, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha
  have o := MonotoneOrbitBounds.affine_relations_of_lift e ha l
  obtain ⟨Y, t⟩ := κ.exists_unique_self_adjoint_projection ha P m
  obtain z | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin e.s.N)
  · rw [(κ.eq_of_coefficient_map_eq ha P m t fun i => z.elim i).1]
  have := κ.k.nat _ _ _ o A _ _ _ ⊤ (.id _) (scalar _ c) o (fun i => by
    have : (scalar (Fin e.s.N) c).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c, h]
    exact (congrArg (· + _) this).trans ((zero_add _).trans (scalar_commute c (fun _ => .all _ _) _).eq)) I π x x' Y Y P m (t φ) (t φ)
  rw [scalar_apply, diagonal_map (map_zero _), diagonal_map (map_zero _), ← scalar_apply, ← scalar_apply,
    ← (scalar_commute _ (fun _ => .all _ _) _).eq, (κ.projection_congruent_one ha P m t).1.1.1.mul_left_inj] at this
  simpa using congrFun₂ this i i
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem linear_differential_operator_identity (h : matrix_lift_condition a I x x' Y) (h' : matrix_lift_condition b I (x.comp η) (x'.comp η) Y') : Y' * g.1.map x = g.1.map x' * Y :=
  let ⟨_, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha; let ⟨_, l'⟩ := MonotoneOrbitBounds.exists_lift_of_mem e hb
  κ.k.nat _ _ _ (MonotoneOrbitBounds.affine_relations_of_lift e ha l) A _ _ _ ⊤ η g.1 (MonotoneOrbitBounds.affine_relations_of_lift e hb l') (compatible_matrix_images o _ _) I π x x' Y Y' P m (h _) (h' _)
theorem matrix_lift_change_basis (h : matrix_lift_condition a I x x' Y) : matrix_lift_condition b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x) := by
  obtain ⟨Y', t⟩ := κ.exists_unique_self_adjoint_projection hb P (analytic_matrix_bounds_comp m η)
  rwa [← κ.linear_differential_operator_identity ha P m hb o h t, mul_assoc, map_mul_inv_eq_one, mul_one]
omit m in
theorem field_product_uniform_bound {y} (m : dist_le_of_observable_family_close (Ideal.span {π}) (x.comp η) y) : ∃ x', dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ x'.comp η = y :=
  let ⟨_, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha; let ⟨_, l'⟩ := MonotoneOrbitBounds.exists_lift_of_mem e hb
  κ.k.field_product_uniform_bound (MonotoneOrbitBounds.affine_relations_of_lift e ha l) P (MonotoneOrbitBounds.affine_relations_of_lift e hb l') (valuation_transform_of_over o) (bifiltration_of_over o) (compatible_matrix_images o _ _) x y m
end
section
variable (P : comm_ring_condition p A) (l : Lift p φ)
include P l
theorem exists_compatible_transform (x : a.R →+* A) : ∃ G, transform_compatible_at e a φ x G :=
  let ⟨φ₀, u⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha; (κ.fb _ _ _ (MonotoneOrbitBounds.affine_relations_of_lift e ha u) A φ x P l).1.exists.imp fun _ h => ⟨φ₀, u, h⟩
theorem controlled_fiber_map_of_oscillation (h : transform_compatible_at e a φ x G) {φ₀} (u : integral_matrix_polynomial_bound.Lift a φ₀) : ControlledFiberMap p e.H (e.exi_103 a φ₀) φ x G :=
  let ⟨_, v, w⟩ := h; MonotoneOrbitBounds.controlled_fiber_of_oscillation e κ.k ha v u P l w
theorem differential_bound_of_compatible (h : transform_compatible_at e a φ x G) : differential_family_bound p e.H e.μ ⊤ G := let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (MonotoneOrbitBounds.affine_relations_of_lift e ha v) A φ x P l).2 G w).1
theorem compatible_locus_of_congruence (h : transform_compatible_at e a φ x G) (h' : transform_compatible_at e a φ x' G') (t : matrix_lift_condition a (Ideal.span {(p : A)}) x x' Y) : com_120 φ G G' Y :=
  let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (MonotoneOrbitBounds.affine_relations_of_lift e ha v) A φ x P l).2 G w).2.2 x' G' Y (κ.controlled_fiber_map_of_oscillation ha P l h' v) (t _)
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : WeightedPullbackData D D d α) (o : Over a b η g α)
include hb c h o
theorem map_mem_compatible_locus (u : transform_compatible_at e a φ x G) (v : transform_compatible_at e b φ (x.comp η) G') : com_120 φ G G' (g.1.map x) := by
  obtain ⟨ψ, v, Y', t', rfl⟩ := v
  obtain ⟨ψ', w, s, z⟩ := e.integral_matrix_bound_data.nat L L' a ha b hb η g α d c h o ψ v
  obtain ⟨Y, t, rfl⟩ := κ.controlled_fiber_map_of_oscillation ha P l u w
  have := κ.linear_differential_operator_identity ha (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv P) t.1 hb o (matrix_lift_of_local_data t) (by
    have := matrix_lift_of_local_data t'; rwa [show (x.comp η).comp (e.exi_103 b ψ).φ = (x.comp ψ').comp η from congrArg x.comp s.symm] at this)
  have z := congrArg (·.map x) z
  simp only [Matrix.map_mul] at z
  exact (mul_assoc _ _ _).trans ((congrArg (Y' * ·) z).trans ((mul_assoc _ _ _).symm.trans
    ((congrArg (· * _) this).trans (mul_assoc _ _ _))))
theorem matrix_condition_mul_iff : matrix_endomorphism_condition a φ G x (k * g.1.map x) ↔ matrix_endomorphism_condition b φ G (x.comp η) k := by
  have u := map_aeval_matrix (valuation_transform_of_over o) x
  have f := induced_homology_map (bifiltration_of_over o) x
  have i := mul_nonsing_inv_cancel_right _ k (analytic_at_det_of_entries u)
  simp only [filtered_condition_iff]
  refine ⟨fun ⟨r, s, G₁, t, z⟩ => ⟨i ▸ siegel_arithmetic_action_mul r (eval_fixed_of_mem u), ring_bifiltration_of_mul_right f (analytic_at_det_of_entries u).isRegular s, ?_⟩, fun ⟨r, s, G₁, t, z⟩ => ⟨siegel_arithmetic_action_mul r u, exists_leibniz_correction s f, ?_⟩⟩
  · exact (κ.exists_compatible_transform hb P l _).imp fun _ v => ⟨v, i ▸ coeff_mul_sub_extremes_mem (continuous_at_period_matrix (κ.map_mem_compatible_locus ha P l hb c h o t v) (analytic_at_det_of_entries u)) z⟩
  · exact (κ.exists_compatible_transform ha P l _).imp fun _ v => ⟨v, coeff_mul_sub_extremes_mem (κ.map_mem_compatible_locus ha P l hb c h o v t) z⟩
theorem matrix_condition_comp (u : matrix_endomorphism_condition a φ G x k) : matrix_endomorphism_condition b φ G (x.comp η) (k * g⁻¹.1.map x) :=
  (κ.matrix_condition_mul_iff ha P l hb c h o).1 (by rwa [mul_assoc, map_inv_mul_eq_one, mul_one])
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem exists_section_derivative_matrix : IsUnit (Matrix.of fun i j => a.d i (η (b.t j))).det := by
  obtain ⟨φ, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha
  obtain ⟨φ', l'⟩ := MonotoneOrbitBounds.exists_lift_of_mem e hb
  have P : comm_ring_condition p a.R := ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩
  have m := Ideal.mem_span_singleton_self (p : a.R)
  have : ∀ j : Fin e.s.m, ∃ v : Fin e.s.m → a.R, ∀ i, (p : a.R) ∣ (1 : transform_compatible e.s.m a.R) j i - ∑ r, v r * a.d r (η (b.t i)) := fun j => by
    obtain ⟨y, ⟨u, v⟩, -⟩ := (MonotoneOrbitBounds.affine_relations_of_lift e hb l').exists_unique_adic_variable_lift _ _ a.tendsto_of_completion_fixed m η (fun i => η (b.t i) + p * (1 : transform_compatible e.s.m a.R) j i) fun i =>
      (congrArg (· ∈ Ideal.span {(p : a.R)}) (add_sub_cancel_left (η (b.t i)) _)).mpr (Ideal.mul_mem_right _ _ m)
    obtain ⟨x, s, rfl⟩ := κ.field_product_uniform_bound ha (x := .id _) (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv P) hb o u
    choose w hw using fun i => Ideal.mem_span_singleton.1 (s (a.t i))
    refine ⟨w, fun i => ?_⟩
    obtain ⟨z, t⟩ := MonotoneOrbitBounds.definable_of_prime_presentations (MonotoneOrbitBounds.affine_relations_of_lift e ha l) m s (Ideal.span_singleton_pow _ 2).le (fun i => ⟨_, hw i⟩) (η (b.t i))
    refine ⟨z, a.aeval_mem_span_of_quotient_span.left ?_⟩
    have v : x (η (b.t i)) = _ := v i
    have hw : ∀ i, x ((e.exi_103 a φ).t i) - RingHom.id _ ((e.exi_103 a φ).t i) = _ := hw
    simp only [hw, v] at t
    simp only [mul_sub, Finset.mul_sum, ← mul_assoc, ← pow_two, ← t, RingHom.id_apply, add_sub_add_left_eq_sub]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => (mul_comm _ _).trans (mul_assoc _ _ _).symm)
  choose v wed_100 using this
  refine abs_val_eq_one_of_valuation_eq_one ((Ideal.span_singleton_le_iff_mem _).2 (BoundedLieFiltration.exists_section_derivative_matrix P)) ?_
  rw [RingHom.map_det]
  refine isUnit_det_of_left_inverse (B := (Ideal.Quotient.mk _).mapMatrix (of v)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : a.R)})).mapMatrix]
  exact Matrix.ext fun i j => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (wed_100 i j))).symm
theorem power_series_lift_comparison {x x' : a.R →+* e.w.V} (m : dist_le_of_observable_family_close (maximalIdeal _) x x') (h : x.comp η = x'.comp η) : x = x' := by
  obtain ⟨φ, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha
  obtain ⟨ϖ, w, exists_uniform_valuation_bound_of_is_algebraic, m⟩ := linear_polynomial_independence_bound m
  have P := (κ.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.1
  let δ : Fin e.s.m → e.w.V := fun i => x' (a.t i) - x (a.t i)
  obtain ⟨π, s⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (Set.range δ)) (Submodule.fg_span (Set.finite_range δ))
  have d : ∀ i, π ∣ δ i := fun i => Ideal.mem_span_singleton.1 (s.le (Ideal.subset_span ⟨i, rfl⟩))
  have le : ∀ J : Ideal e.w.V, (∀ i, δ i ∈ J) → π ∈ J := fun J t =>
    Ideal.span_le.2 (Set.range_subset_iff.2 t) (s.ge (Submodule.mem_span_singleton_self _))
  obtain rfl | z := eq_or_ne π 0
  · obtain ⟨k, t⟩ := exists_span_pow_le_span e.toLoc P.1.ne_zero w
    exact ((MonotoneOrbitBounds.affine_relations_of_lift e ha l).exists_unique_adic_variable_lift _ _ (MonotoneOrbitBounds.adic_complete_of_pow_le P.2 ((Ideal.span_singleton_le_iff_mem _).2 exists_uniform_valuation_bound_of_is_algebraic) t) exists_uniform_valuation_bound_of_is_algebraic x _ fun i => m _).unique
      ⟨analytic_matrix_bounds_refl, fun i => (sub_eq_zero.1 (zero_dvd_iff.1 (d i))).symm⟩ ⟨m, fun _ => rfl⟩
  obtain ⟨k, t⟩ := exists_span_pow_le_span e.toLoc (pow_ne_zero 2 z) w
  have u := (κ.exists_section_derivative_matrix ha hb o).map x
  rw [RingHom.map_det] at u
  obtain ⟨c, t⟩ := Ideal.mem_span_singleton.1 (le (Ideal.span {π ^ 2}) fun i => by
    rw [← vecMul_one δ, ← mul_nonsing_inv _ u, ← vecMul_vecMul]
    show ∑ j : Fin e.s.m, _ * _ ∈ _
    refine sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ?_)
    have := MonotoneOrbitBounds.definable_of_prime_presentations (MonotoneOrbitBounds.affine_relations_of_lift e ha l) exists_uniform_valuation_bound_of_is_algebraic m t d (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun h _).symm, sub_add_cancel_left, dvd_neg] at this
    exact this.trans (dvd_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)))
  exact ((Ideal.span_singleton_le_iff_mem _).2 w (le _ fun i => m _) (.of_mul_eq_one c
    (mul_left_cancel₀ z (by rw [mul_one, ← mul_assoc, ← pow_two, ← t])))).elim
theorem exists_basis_of_independent_span {x : a.R →+* e.w.V} {x₀} (h : x.comp η = e.ι.comp x₀) : ∃ x₁, x = e.ι.comp x₁ := by
  let q := Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.power_series_map_of_derivations.ge
  let ε := RingEquiv.ofBijective q ⟨Ideal.quotientMap_injective' κ.power_series_map_of_derivations.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((homogeneous_relation_matrix _ _).2 t)).symm⟩⟩
  let z := ε.symm.toRingHom.comp ((Ideal.Quotient.mk _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (z (a.t i))
  obtain ⟨y, ⟨u, -⟩, -⟩ := PolynomialSpecialization_13.exists_polynomial_split_frame p _ _ a.t ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ a.exists_unique_adic_variable_lift _ _ κ.ad_mul_vec_decomposition.2 (Ideal.mem_span_singleton_self _) z τ hτ
  have m : dist_le_of_observable_family_close (maximalIdeal _) x (e.ι.comp y) := fun f =>
    Ideal.Quotient.eq.1 ((congrArg ε (DFunLike.congr_fun u f)).trans (ε.apply_symm_apply _))
  obtain ⟨x₁, s, t⟩ := κ.field_product_uniform_bound ha (x := y) (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv κ.ad_mul_vec_decomposition) hb o (y := x₀) fun f => κ.power_series_map_of_derivations.le (by
    have := analytic_matrix_bounds_symm (analytic_matrix_bounds_comp m η) f
    rw [h] at this; exact Ideal.mem_comap.2 (map_sub e.ι _ _ ▸ this))
  exact ⟨x₁, κ.power_series_lift_comparison ha hb o (weighted_partial_coeff_matrix m (map_derivation_det s _ κ.power_series_map_of_derivations.ge)) (by rw [h, ← t]; rfl)⟩
end PrimeAdicLiftingHypotheses
theorem ideal_bound_of_adic_lifting (k : IntegralMatrixHypotheses PrimeAdicLiftingHypotheses) : differential_system_prime_ideal_lifting := k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.matrix_condition_mul_iff ha P l hb c h o, fun _ _ _ _ P m => κ.matrix_lift_change_basis ha P m hb o⟩

end finite_scale_index.RankedValueSpace.X
