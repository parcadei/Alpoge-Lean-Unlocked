import P.BoundedWeightedFamilyEstimate_M06019
import P.NormKroneckerEqMul_M86032
import P.ExistsCongruentLiftOfSmallCoordinates_M63005
import P.IntegralMatrixHypotheses_M67818

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over permutation_support_condition)
open Ideal (mem_span_singleton)

section
variable {P : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop}
  {Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → Prop}
theorem determinant_equations_of_extension (h : ∀ D C p [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p), Top.is_admissible_form D → 3 < p → Q e) : uniform_matrix_algebra_condition fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem predicate_modus_ponens (h : uniform_matrix_algebra_condition P) (k : uniform_matrix_algebra_condition fun e _ => ∀ c, P e c → Q e) : uniform_matrix_algebra_condition fun e _ => Q e := fun D C g s =>
  let ⟨c, _, h⟩ := h D C g s
  let ⟨c', _, k⟩ := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem functional_vanishes_on_subspace (s : RankedValueSpace.HomogeneousMonomialCircuit) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem toE {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : embedding_family_condition P) : uniform_matrix_algebra_condition fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.toHomogeneousMonomialCircuit).imp fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg LocalSubgroupData.toHomogeneousMonomialCircuit u) l⟩
theorem toP {P : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop} (h : uniform_paired_coordinate_condition P) :
    embedding_family_condition fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit)⟩

variable {p : ℕ}
theorem exists_nonarchimedean_approximation (w : automorphic_norm_condition_1) (e : Loc p) : FourierJacobiConditions p e.W := by
  obtain ⟨⟨-, h, m⟩, pa, -, -, -, ac, -⟩ := w.2 p e
  have m' : IsLocalRing.maximalIdeal e.W = differential_lie_comparison_reindex p e.W :=
    m.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)))
  refine ⟨e.v.hp.1, pa, m' ▸ IsLocalRing.maximalIdeal.isMaximal _, fun f local_congruence_of_intertwining d => ?_⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (f.map (IsLocalRing.residue _)) (by rw [local_congruence_of_intertwining.degree_map]; exact d.ne')
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, m'] at ha
  exact ⟨a, mem_span_singleton.1 ha⟩
theorem loc_embedding_injective (e : Loc p) : Function.Injective e.ι := fun _ _ h =>
  have := congrArg Subtype.val h
  Subtype.ext (Subtype.ext this)
theorem dvd_of_embedding_dvd (e : Loc p) {a b : e.W} (h : e.ι a ∣ e.ι b) : a ∣ b := by
  obtain ⟨w, h⟩ := h
  have h' := congrArg Subtype.val h
  by_cases z : a.1 = 0
  · rw [show a = 0 from Subtype.ext z, map_zero, zero_mul, map_eq_zero_iff _ (loc_embedding_injective e)] at h
    exact h ▸ dvd_zero a
  refine ⟨⟨b.1 / a.1, ?_⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
  change ((b.1 / a.1 : e.K) : ℂ) ∈ e.w.V
  rw [Subfield.coe_div, show (b.1 : ℂ) = a.1 * w from h', mul_div_cancel_left₀ _ fun u => z (Subtype.ext u)]
  exact w.2

section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : RingExtensionWithParameters p W m}
theorem eq_zero_of_forall_pow_dvd (h : comm_ring_condition p A) {f : A} (k : ∀ i : ℕ, (p : A) ^ i ∣ f) : f = 0 := h.2.haus f fun i => SModEq.zero.2 (by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, mem_span_singleton]; exact k i)
theorem is_unit_of_congruent (h : IsAdicComplete (differential_lie_comparison_reindex p A) A) {a b : A} (u : IsUnit a) (k : (p : A) ∣ b - a) : IsUnit b := by
  have := u.mul (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (mem_span_singleton.2 k)) u.unit⁻¹.1)
  rwa [mul_add, mul_left_comm, u.mul_val_inv, mul_one, mul_one, sub_add_cancel] at this
theorem is_unit_of_not_dvd (h : comm_ring_condition p A) (m : (differential_lie_comparison_reindex p A).IsMaximal) {a : A} (k : ¬ (p : A) ∣ a) : IsUnit a := by
  obtain ⟨b, c, u, e⟩ := m.exists_inv (mt mem_span_singleton.1 k)
  exact isUnit_of_mul_isUnit_right (is_unit_of_congruent h.2 isUnit_one (b := b * a) (by
    rw [← e, sub_add_cancel_left, dvd_neg]; exact mem_span_singleton.1 u))
theorem pow_dvd_of_integral_evaluations (f : A →+* B) {a : A} {i : ℕ} (h : (p : A) ^ i ∣ a) : (p : B) ^ i ∣ f a := by simpa using map_dvd f h
theorem prime_dvd_map (f : A →+* B) {a : A} (h : (p : A) ∣ a) : (p : B) ∣ f a := by simpa using map_dvd f h
theorem mem_ideal_power_of_constant_mul_mem {f : A →+* B} (s : IsSaturated_1 p f) (r : IsRegular (p : B)) (i : ℕ) : ∀ a, (p : B) ^ i ∣ f a → (p : A) ^ i ∣ a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rintro a ⟨c, h⟩
    obtain ⟨a, rfl⟩ := s a ⟨p ^ i * c, by rw [h]; ring⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at h
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (ih a ⟨c, r.1 h⟩)
theorem injective_of_saturated {f : A →+* B} (s : IsSaturated_1 p f) (h : comm_ring_condition p A) (r : IsRegular (p : B)) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun a z => eq_zero_of_forall_pow_dvd h fun i => mem_ideal_power_of_constant_mul_mem s r i a (z ▸ dvd_zero _)
theorem saturated_of_maximal (m : (differential_lie_comparison_reindex p A).IsMaximal) (n : differential_lie_comparison_reindex p B ≠ ⊤) (f : A →+* B) : IsSaturated_1 p f := fun _ h => mem_span_singleton.1
  ((m.eq_of_le (Ideal.comap_ne_top f n) (finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence f)).ge (mem_span_singleton.2 h))
theorem ring_hom_condition_1.comp {η : R →+* S} {θ : S →+* A} : ring_hom_condition_1 p η → ring_hom_condition_1 p θ → ring_hom_condition_1 p (θ.comp η) := fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a c, by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, d, RingHom.comp_assoc]⟩
theorem ring_hom_condition_id : ring_hom_condition_1 p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem action_order_condition.comp {φ ψ χ} {i : R →+* S} {k : S →+* A} (a : action_order_condition p φ ψ i) (b : action_order_condition p ψ χ k) : action_order_condition p φ χ (k.comp i) :=
  ⟨b.1, b.2.1, b.2.2.1, by rw [← RingHom.comp_assoc, b.2.2.2.1, RingHom.comp_assoc, a.2.2.2.1, RingHom.comp_assoc],
    a.2.2.2.2.comp b.2.2.2.2⟩
theorem action_order_condition.self {φ ψ} {i : R →+* S} (a : action_order_condition p φ ψ i) : action_order_condition p ψ ψ (RingHom.id S) := ⟨a.1, a.2.1, a.2.2.1, rfl, ring_hom_condition_id⟩
theorem action_order_condition.exists_nsmul_mem_lattice_span {φ ψ} {i : R →+* S} (o : action_order_condition p φ φ (RingHom.id R)) (a : action_order_condition p φ ψ i) : IsSaturated_1 p i := saturated_of_maximal o.2.1 a.2.1.ne_top i
abbrev RingExtensionWithParameters.up (U : RingExtensionWithParameters p W m) (i : U.S →+* B) (h : comm_ring_condition p B) (k : ring_hom_condition_1 p i) : RingExtensionWithParameters p W m :=
  ⟨B, i.comp U.j, fun l => i (U.t l), h, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ U.exists_unique_adic_variable_lift.comp k⟩
theorem SurjectiveParabolicLieEndomorphism.analytic_at_matrix_of : SurjectiveParabolicLieEndomorphism U U (RingHom.id _) := ⟨rfl, fun _ => rfl⟩
theorem SurjectiveParabolicLieEndomorphism.comp {π π'} (a : SurjectiveParabolicLieEndomorphism U V π) (b : SurjectiveParabolicLieEndomorphism V T π') : SurjectiveParabolicLieEndomorphism U T (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => (congrArg π' (a.2 i)).trans (b.2 i)⟩
theorem SurjectiveParabolicLieEndomorphism.sec_103 {π} (a : SurjectiveParabolicLieEndomorphism U V π) (z : V.S →+* A) : (z.comp π).comp U.j = z.comp V.j := by rw [RingHom.comp_assoc, a.1]
theorem RingExtensionWithParameters.polynomial_ideal_point_set_condition.mono {𝒪 𝒪'} (h : U.polynomial_ideal_point_set_condition 𝒪) (k : ∀ z ∈ U.FilteredRationalSection, z ∈ 𝒪 → z ∈ 𝒪') : U.polynomial_ideal_point_set_condition 𝒪' :=
  fun f u => h f fun z s o => u z s (k z s o)
variable (w : FourierJacobiConditions p W)
include w
theorem dynamical_setting_of_local_bounds (sum_range_double_even_odd : translation_integral_polynomial_condition) {𝒪} (h : U.polynomial_ideal_point_set_condition 𝒪) {f g : U.S} (k : ∀ z ∈ U.FilteredRationalSection, z ∈ 𝒪 → z f = z g) : f = g :=
  sub_eq_zero.1 (eq_zero_of_forall_pow_dvd U.pad fun l => (sum_range_double_even_odd p W m U w).1 𝒪 h l _ fun z s o => by rw [map_sub, k z s o, sub_self]; exact dvd_zero _)
theorem matrix_ext_of_eval_eq_1 (sum_range_double_even_odd : translation_integral_polynomial_condition) {𝒪} (h : U.polynomial_ideal_point_set_condition 𝒪) {a b : Type} {f g : Matrix a b U.S} (k : ∀ z ∈ U.FilteredRationalSection, z ∈ 𝒪 → f.map z = g.map z) : f = g :=
  Matrix.ext fun i j => dynamical_setting_of_local_bounds w sum_range_double_even_odd h fun z s o => congrFun₂ (k z s o) i j
theorem prod_map_permuted_ratio (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (eval_sum_smul_basis : mv_polynomial_integrality) {π π'} (a : SurjectiveParabolicLieEndomorphism U V π) (b : SurjectiveParabolicLieEndomorphism U V' π') : ∃ (T : RingExtensionWithParameters p W m) (ρ : _) (ρ' : _), SurjectiveParabolicLieEndomorphism V T ρ ∧ SurjectiveParabolicLieEndomorphism V' T ρ' ∧
    ρ'.comp π' = ρ.comp π ∧ ∀ (A : Type) [CommRing A] (u : V.S →+* A) (v : V'.S →+* A), IsAdicComplete (differential_lie_comparison_reindex p A) A →
      v.comp π' = u.comp π → ∃ z : T.S →+* A, z.comp ρ = u ∧ z.comp ρ' = v := by
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep p _ _ V.S π' w.1 V'.pad ((eval_sum_smul_basis p W m U w).1 _ _ b) π V.pad.1
  exact ⟨V.up i h1 h2, i, y, ⟨rfl, fun _ => rfl⟩, ⟨(b.sec_103 y).symm.trans ((congrArg (RingHom.comp · U.j) h3).trans (a.sec_103 i)), fun l =>
    (congrArg y (b.2 l)).symm.trans ((DFunLike.congr_fun h3 _).trans (congrArg i (a.2 l)))⟩, h3, fun A _ u v c e => (h4 A u v c e).exists⟩
theorem power_series_map_of_derivations (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (c : IsAdicComplete (differential_lie_comparison_reindex p A) A) (q : (differential_lie_comparison_reindex p A).IsPrime) (z : U.S →+* A) :
    ∃ (V : RingExtensionWithParameters p W m) (π : _) (z' : V.S →+* A), SurjectiveParabolicLieEndomorphism U V π ∧ V.auxiliary_matrix_minor ∧ z'.comp π = z := by
  obtain ⟨-, -, -, -, lo, n, ε, o, pr⟩ := eval_sum_smul_basis p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ differential_lie_comparison_reindex p A := not_forall.1 fun h => q.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := lo (ε i)
  obtain ⟨z', e, -⟩ := h5 A z c (is_unit_of_congruent c isUnit_one (mem_span_singleton.1 ((q.mem_or_mem (by
    rw [mul_sub, ← map_mul, (o.idem i).eq, mul_one, sub_self]; exact zero_mem _)).resolve_left hi)))
  have e1 : π (ε i) = 1 := h2.mul_left_cancel (by rw [← map_mul, (o.idem i).eq, mul_one])
  have l : Ideal.span {(p : U.S), 1 - ε i} ≤ (differential_lie_comparison_reindex p V.S).comap π := Ideal.span_le.2 (by
    rintro _ (rfl | rfl) <;> simp [e1, Ideal.mem_span_singleton_self])
  simp only [e1, one_pow, one_mul, ← mem_span_singleton] at h3 h4
  refine ⟨V, π, z', h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (map_one z' ▸ finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence z' ((Ideal.eq_top_iff_one _).1 t))),
    fun {a b} h => ?_⟩, e⟩
  obtain ⟨a', -, ha⟩ := h3 a
  obtain ⟨b', -, hb⟩ := h3 b
  obtain ⟨k, hk⟩ := h4 (a' * b') (by
    convert sub_mem (sub_mem h (Ideal.mul_mem_right b _ ha)) (Ideal.mul_mem_left _ (π a') hb) using 1
    rw [map_mul]; ring)
  have s : ∀ {A : Type} [CommRing A] {I : Ideal A} {a b : A}, a - b ∈ I → b ∈ I → a ∈ I := fun h k => (Submodule.sub_mem_iff_left _ k).1 h
  exact ((pr i).mem_or_mem (((pr i).mem_or_mem (Ideal.span_mono (by simp) hk)).resolve_left fun u => (pr i).ne_top
    ((Ideal.eq_top_iff_one _).2 (s (Ideal.subset_span (Or.inr rfl)) ((pr i).mem_of_pow_mem _ u))))).imp
    (fun u => s ha (l u)) fun u => s hb (l u)
end

section
variable {n l m m' : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {g g' G G' G'' : transform_compatible n A} {φ : A →+* A}
theorem exists_bounded_projective_scaling (h : ProductFieldAutomorphism H.L g) : valuation_transform_condition H ⊤ g := ⟨h, fun _ _ _ => AddSubgroup.mem_top _⟩
theorem dyadic_weighted_fiber_estimate (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem map_eval_specialization {x : R →+* A} {ψ} {z : A →+* B} (h : ControlledFiberMap p H a φ x G) (e : z.comp φ = ψ.comp z) : ControlledFiberMap p H a ψ (z.comp x) (G.map z) := by
  obtain ⟨Y, t, rfl⟩ := h
  have := finite_scale_index.SelfAdjointLieProjection.self_adjoint_lie_projection_map_1 z (finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence z) t
  rw [← RingHom.comp_assoc x φ, e] at this
  exact ⟨_, this, Matrix.map_mul⟩
theorem compatible_matrix_map {ψ} {z : A →+* B} (h : com_120 φ G G' g) (e : z.comp φ = ψ.comp z) : com_120 ψ (G.map z) (G'.map z) (g.map z) := by
  rw [com_120, ← Matrix.map_mul, h, Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, e, RingHom.coe_comp]
theorem comparison_trans (h : com_120 φ G G' g) (k : com_120 φ G' G'' g') : com_120 φ G G'' (g' * g) := by
  rw [com_120, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem relation_inv (u : IsUnit g) (h : com_120 φ G G' g) : com_120 φ G' G g⁻¹ := by
  rw [com_120, ← mul_nonsing_inv_cancel_right g G' (dyadic_weighted_fiber_estimate u), h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (dyadic_weighted_fiber_estimate u),
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem differential_transform_inverse {d x y} (u : IsUnit g) (h : differential_transform_compatible H a b d x y g) : differential_transform_compatible H b a d y x g⁻¹ := by
  have e := finite_scale_index.SelfAdjointLieProjection.PeriodGrowthBounds.derivation_map_matrix_mul d g⁻¹ g
  have i := nonsing_inv_mul _ (dyadic_weighted_fiber_estimate u)
  have j := mul_nonsing_inv _ (dyadic_weighted_fiber_estimate u)
  rw [i, show (1 : transform_compatible n A).map d = 0 from Matrix.ext fun i j => by simp [one_apply, apply_ite d]] at e
  unfold differential_transform_compatible at h ⊢
  generalize ad H.L A _ = s at h ⊢
  generalize ad H.L A _ = t at h ⊢
  linear_combination (norm := noncomm_ring) i * s * g⁻¹ - e * g⁻¹ - g⁻¹ * h * g⁻¹ - (g⁻¹.map d + g⁻¹ * t) * j
theorem ring_bifiltration_diagonal_1 (d : Fin n → A) : RingBifiltration H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem bifiltration_of_compatible (u : IsUnit g) (f : RingBifiltration H μ g) (f' : RingBifiltration H μ G') (h : com_120 φ G G' g) : RingBifiltration H μ G := by
  rw [← nonsing_inv_mul_cancel_right g G (dyadic_weighted_fiber_estimate u), relation_inv u h]
  exact exists_leibniz_correction (exists_leibniz_correction (induced_homology_map (exists_nonzero_product_inv_mem f (dyadic_weighted_fiber_estimate u)) φ) f') f
theorem exists_diagonal_with_prescribed_norms {S : Subring A} (h : g ∈ growth_subalgebra.T H S) : ∃ d, g = diagonal d := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨ν, u, -, -, rfl⟩ := h; exact ⟨_, rfl⟩
  | one => exact ⟨_, rfl⟩
  | mul _ _ _ _ a b => obtain ⟨d, rfl⟩ := a; obtain ⟨d', rfl⟩ := b; exact ⟨_, diagonal_mul_diagonal d d'⟩
theorem map_integral_exponent_matrix_1 (f : A →+* B) (N : ℕ) (ν) : (integral_exponent_matrix p H μ N ν A).map f = integral_exponent_matrix p H μ N ν B := by
  rw [integral_exponent_matrix, diagonal_map (map_zero f)]; simp [integral_exponent_matrix]
theorem polynomial_expression_map (f : A →+* B) : exists_open_root_multiplicity_bound H μ (G.map f) = f (exists_open_root_multiplicity_bound H μ G) := (f.map_det _).symm
theorem is_unit_of_bifiltration_1 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) (h : differential_family_bound p H μ ⊤ G) (f : RingBifiltration H μ G) : IsUnit (exists_open_root_multiplicity_bound H μ G) := by
  obtain ⟨g, a, rfl⟩ := h
  have f' := exists_nonzero_product_inv_mem (fun i j l => (r.pow _).1 (((diagonal_mul _ g i j).symm.trans (f i j l)).trans (mul_zero _).symm)) (analytic_at_det_of_entries a)
  refine isUnit_det_of_right_inverse (B := g⁻¹.submatrix Subtype.val Subtype.val) (Matrix.ext fun i j => ?_)
  rw [← submatrix_one _ Subtype.val_injective, ← mul_nonsing_inv g (analytic_at_det_of_entries a), submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1), Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by
      rw [f' k j (j.2.symm ▸ (abs_le.1 (w k)).2.lt_of_ne k.2), mul_zero], add_zero]
  simp [bounded_bilinear_relation_complexity, i.2]
end

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {α β : transform_compatible D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : OrthogonalParitySystem e L} {b : OrthogonalParitySystem e L'} {κ : transform_compatible D.n (EventuallyRingHom p)} {y : complex_coordinate_condition D.n ℝ}
theorem action_mul_apply {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : bounded_weighted_family_estimate e (g * h) = bounded_weighted_family_estimate e g * bounded_weighted_family_estimate e h :=
  Matrix.map_mul (f := e.w.V.subtype.comp e.ι)
theorem val_map_ring_hom (z : A →+* B) (j x x' Γ f) : z (val e a a' j x x' Γ f) = val e a a' (z.comp j) (z.comp x) (z.comp x') (Γ.map z) f :=
  (MvPolynomial.hom_eval₂ f j z _).trans (congrArg (f.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl)))
theorem fixes_residue_of_fixes_generators (h : ∀ x ∈ e.𝔱, α *ᵥ x = x) : trdeg_of_independent_coordinate_polynomials α D.y₀ = D.y₀ := (Submodule.span_le (p := LinearMap.eqLocus
    (α.map (Rat.cast : ℚ → ℝ)).mulVecLin LinearMap.id)).2 (by
  rintro _ ⟨x, u, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm.trans (congrArg _ (congrFun (h x u) i))) e.exi_138.1.2.2
theorem complex_structure_mul_vec_eq_zero (h : WeightedPullbackData D D d α) {x : complex_coordinate_condition D.n ℂ} (c : ∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0) : ∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ intermediate_field_of_polynomial_hypotheses α *ᵥ x = 0 := fun y u => by
  have i := c _ ((exists_left_inverse_pullback h).2.1.2 y u)
  have k : ∀ z, intermediate_field_of_polynomial_hypotheses α * ad D.L ℂ z = ad D.L ℂ (intermediate_field_of_polynomial_hypotheses α *ᵥ z) * intermediate_field_of_polynomial_hypotheses α := B.map_ad_intertwining (Rat.castHom ℂ) h.2.1.1
  have t : intermediate_field_of_polynomial_hypotheses α⁻¹ *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (trdeg_of_independent_coordinate_polynomials α⁻¹ y) := funext fun i => by simp [intermediate_field_of_polynomial_hypotheses, trdeg_of_independent_coordinate_polynomials, block_mem_lie_algebra_iff, mulVec, dotProduct]
  rw [IsHypersurfacePresentation.complex_structure_intertwine, ← one_mulVec (block_mem_lie_algebra_iff y), ← pullback_factor_mul_inv h, ← mulVec_mulVec, mulVec_mulVec x, ← k, ← mulVec_mulVec, t]
  exact (congrArg _ i).trans (mulVec_zero _)
theorem permutation_support_mul (h : WeightedPullbackData D D d β) (u : permutation_support_condition e.w D α) (v : permutation_support_condition e.w D β) : permutation_support_condition e.w D (α * β) := fun x c => by
  rw [matrix_lift_mul_2, ← mulVec_mulVec]
  exact (v x c).trans (u _ (complex_structure_mul_vec_eq_zero h c))
theorem support_of_intertwining (h : int_102 D p β) : permutation_support_condition e.w D β := by
  obtain ⟨d, c, h⟩ := h
  have k : ∀ β, WeightedPullbackData D D d β → ∀ x : complex_coordinate_condition D.n ℂ, (∀ i, x i ∈ e.w.V) → ∀ i, (intermediate_field_of_polynomial_hypotheses β *ᵥ x) i ∈ e.w.V := fun β h x u i =>
    show ∑ j, intermediate_field_of_polynomial_hypotheses β i j * x j ∈ e.w.V from sum_mem fun j _ => mul_mem (by
      obtain ⟨Z, z⟩ := (weighted_pullback_self_iff.1 h).2.2.2.2.1
      obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom e.w.V)
      obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
        e.w.lt.ne (by simpa using (e.w.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
      have q' : (w : ℂ) * d = 1 := by simpa using congrArg e.w.V.subtype q
      have z' : (Z i j : ℂ) = d * β i j := by exact_mod_cast (congrFun₂ z i j : (Z i j : ℚ) = d * β i j)
      rw [show intermediate_field_of_polynomial_hypotheses β i j = w * Z i j by rw [z', ← mul_assoc, q', one_mul]; rfl]
      exact mul_mem w.2 (intCast_mem _ _)) (u j)
  exact fun x _ => ⟨k β h x, fun u => by simpa only [mulVec_mulVec, pullback_inverse_mul h, one_mulVec] using k _ (exists_left_inverse_pullback h) _ u⟩
theorem exists_weighted_pullback_of_prime_power (h : WeightedPullbackData D D d α) (u : permutation_support_condition e.w D α) (N : ℕ) : WeightedPullbackData D D (d ^ N) (α ^ N) ∧ permutation_support_condition e.w D (α ^ N) := by
  induction N with
  | zero => exact ⟨orbit_approximation_even_scale, support_of_intertwining ⟨1, Nat.coprime_one_left p, orbit_approximation_even_scale⟩⟩
  | succ N ih => rw [pow_succ, pow_succ]; exact ⟨weighted_pullback_comp ih.1 h, permutation_support_mul h ih.2 u⟩
theorem height_action_comp {β' τ h} (k : integral_matrix_polynomial_bound.Gal_100 e.w e.𝔱 3 h τ) (u : α * β = β' * (τ * e.δ ^ N)) : trdeg_of_independent_coordinate_polynomials α (trdeg_of_independent_coordinate_polynomials β D.y₀) = trdeg_of_independent_coordinate_polynomials β' D.y₀ := by
  rw [← action_iff_mul_action, u, action_iff_mul_action, fixes_residue_of_fixes_generators (e := e) fun x m => ?_]
  rw [← mulVec_mulVec, show e.δ ^ N *ᵥ x = x from N.rec (one_mulVec x) fun N ih => by
    rw [pow_succ, ← mulVec_mulVec, e.weighted_monomial_mem.prime_power_move_estimate.2.1 x m, ih], k.2.1 x m]
theorem weight_reflection_orbit_mul {γ : matrix_transformation_group D.n} (g : γ ∈ D.norm_kronecker_eq_mul L) : WeightReflectionOrbit e N α y → WeightReflectionOrbit e N (inv_height_bound_iff_mul_mem γ * α) y := fun ⟨d, β, β', τ, h, a, b, c, r⟩ =>
  ⟨d, β, inv_height_bound_iff_mul_mem γ * β', τ, h, a, b, one_mul d ▸ weighted_pullback_comp (exists_intertwining_congruence_element g) c, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, by
    rw [mul_assoc, r.2.2.2.2.2, mul_assoc]⟩
theorem exists_indicator_witnesses {E₀ M} {a a' : OrthogonalParitySystem e (3 * M)} {ξ coordinate_values Γ} (r : ArithmeticProjectorData e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) (o : WeightReflectionOrbit e N α y)
    (t : IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ) : permutation_support_condition e.w D α ∧ ∃ x x' ε ε' ν, ∃ s ∈ measure_coordinate_condition e, ξ = e.ι.comp x ∧ coordinate_values = e.ι.comp x' ∧
      (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧ Γ = (ε'⁻¹ * (s * integral_exponent_matrix p e.H e.μ N ν e.W * ε)).map e.ι ∧
      (ProductFieldAutomorphism e.H.L ε ∧ RingBifiltration e.H e.μ ε ∧ ∀ G, transform_compatible_at e a e.valuation_ring_endomorphism x G → com_120 e.valuation_ring_endomorphism G (bounded_bilinear_relation_complexity p e.H e.μ e.W) ε) ∧
      ProductFieldAutomorphism e.H.L ε' ∧ RingBifiltration e.H e.μ ε' ∧ ∀ G, transform_compatible_at e a' e.valuation_ring_endomorphism x' G → com_120 e.valuation_ring_endomorphism G (bounded_bilinear_relation_complexity p e.H e.μ e.W) ε' := by
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le⟩ := o
  obtain ⟨-, -, E, E', u, u', w⟩ := t
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := r
  obtain ⟨q, ν, s, hs, l, v⟩ := f.ty1 N τ ⟨h, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩
  obtain ⟨x, ε, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := r M c a m β ξ E ⟨d, cd, hb⟩ u
  obtain ⟨x', ε', f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := r M c a' m' β' coordinate_values E' ⟨d, cd, hb'⟩ (height_action_comp def_101 cubic_threshold_le ▸ u')
  have k := exists_weighted_pullback_of_prime_power f.del.1 f.del.2 N
  refine ⟨?_, x, x', ε, ε', ν, s, hs, e1, f1, l, Matrix.map_injective e.w.V.subtype_injective (mul_right_cancel_of_evaluation u ?_), ⟨e2, spe_100, integral_polynomial_hypothesis_of_aux_conditions⟩, f2, map_ring_bifiltration_exp_mul_exp, bracket_eq_zero_of_fixed⟩
  · rw [← mul_one α, ← mul_inv_eq_one_of_weighted_pullback hb, ← mul_assoc, cubic_threshold_le]
    exact permutation_support_mul (exists_left_inverse_pullback hb) (permutation_support_mul (weighted_pullback_comp ist_100 k.1) (support_of_intertwining ⟨d, cd, hb'⟩) (permutation_support_mul k.1 q k.2)) (support_of_intertwining ⟨d, cd, exists_left_inverse_pullback hb⟩)
  obtain ⟨t, rfl⟩ := exists_diagonal_with_prescribed_norms ht
  obtain ⟨s, rfl⟩ := exists_diagonal_with_prescribed_norms hs.1
  have cm : diagonal t * bounded_weighted_family_estimate e (diagonal s * integral_exponent_matrix p e.H e.μ N ν e.W) = bounded_weighted_family_estimate e (diagonal s * integral_exponent_matrix p e.H e.μ N ν e.W) * diagonal t := by
    rw [integral_exponent_matrix, diagonal_mul_diagonal, show bounded_weighted_family_estimate e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : bounded_weighted_family_estimate e ε'⁻¹ * bounded_weighted_family_estimate e ε' = 1 := by
    rw [← action_mul_apply, nonsing_inv_mul _ (dyadic_weighted_fiber_estimate f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = bounded_weighted_family_estimate e _ * E
  rw [← w, ← mul_one α, ← mul_inv_eq_one_of_weighted_pullback hb, ← mul_assoc, cubic_threshold_le, ← Matrix.one_mul E', ← i, matrix_lift_mul_2, matrix_lift_mul_2, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), lie_bracket_matrix_intertwine, Matrix.mul_assoc _ (bounded_weighted_family_estimate e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, action_mul_apply _ F, ← Matrix.mul_assoc _ _ (bounded_weighted_family_estimate e F), cm, Matrix.mul_assoc _ _ (bounded_weighted_family_estimate e F), ← finite_prime_condition_of_max_valuation_diff, action_mul_apply ε'⁻¹, action_mul_apply _ ε]
  simp only [Matrix.mul_assoc, pullback_factor_mul_inv hb, Matrix.mul_one]
theorem exists_intertwining_lift (h3 : 3 < p) (l : 3 ∣ L) {η g ξ E} (o : Over a b η g α) (h : a.power_series_evaluation_condition ξ y E) :
    ∃ E', b.power_series_evaluation_condition (ξ.comp η) (trdeg_of_independent_coordinate_polynomials α y) E' ∧ E' * intermediate_field_of_polynomial_hypotheses α = (g.1.map ξ).map e.w.V.subtype * E := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 ξ y E h
  rw [power_series_evaluation_unique h3 l u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem automorphism_and_bifiltration {η g} (o : Over a b η g α) : ProductFieldAutomorphism e.H.L g.1 ∧ RingBifiltration e.H e.μ g.1 :=
  ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun i j h => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]
    omega)⟩
theorem bounded_lie_filtration_of_prime_base_change {η g φ} (k : (e.exi_103 a φ).AffineRelationSystem p e.H e.μ ⊤) (o : Over a b η g α) (h : comm_ring_condition p A) (x : a.R →+* A) :
    BoundedLieFiltration a b x (x.comp η) (g.1.map x) := fun _ φ' d =>
  have := h.2
  (finite_scale_index.SelfAdjointLieProjection.local_condition_of_mem_1 k).derivation_compatibility_of_basis (b := e.exi_103 b φ') (Ideal.mem_span_singleton_self _) (fun i => by
    have := o.1 i
    rw [← e.hH.2.1] at this
    simpa [differential_transform_compatible, RationalMatrixAlgebraConditions.exi_103, a.dt, ite_smul] using this) d

end finite_scale_index.period_coordinate_list
