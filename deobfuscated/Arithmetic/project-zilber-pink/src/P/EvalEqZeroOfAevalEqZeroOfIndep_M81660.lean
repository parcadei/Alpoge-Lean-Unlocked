import P.IsIntegralOfPrimeLocalTests_M85110

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.P
open Matrix Complex MvPolynomial Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.H
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound SL analytic_condition_on_polynomials analytic_mv_polynomial_condition conjugate_period_lattice_trans is_symm_congr conjugate_period_lattice_refl)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (eval_mem_weight_filtration)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (eval_sum_elim_eq_algebra_map_mul coordinate_delta_identity)
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)

section
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : PointedDifferentialAlgebra A N) {ψ : A →ₐ[ℂ] A} {T T' P : transform_compatible N ℂ}
def eval_eq_zero_of_aeval_eq_zero_of_indep (P : transform_compatible N ℂ) : PointedDifferentialAlgebra A N := ⟨fun a => ∑ b, P b a • R.d b, R.ev⟩
theorem transformed_derivation_expansion (P : transform_compatible N ℂ) (a : Fin N) (x : A) : (eval_eq_zero_of_aeval_eq_zero_of_indep R P).d a x = ∑ b, P b a • R.d b x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := A) (M := A)) _ _) x).trans (Finset.sum_apply _ _ _)
def e721402 (f : Fin (N + 1) → A) : transform_compatible (N + 1) ℂ := (R.wei_130 f).map R.ev
theorem eval_det_eq_det_eval_1 (f : Fin (N + 1) → A) : R.ev (R.wei_130 f).det = (e721402 R f).det := R.ev.map_det _
theorem determinant_substitution_identity (P : transform_compatible N ℂ) (f : Fin (N + 1) → A) : (eval_eq_zero_of_aeval_eq_zero_of_indep R P).wei_130 f = R.wei_130 f * (eval_sum_elim_eq_algebra_map_mul 1 0 P).map (algebraMap ℂ A) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [PointedDifferentialAlgebra.wei_130, eval_sum_elim_eq_algebra_map_mul, transformed_derivation_expansion, Algebra.smul_def, mul_comm]
theorem det_change_of_basis (P : transform_compatible N ℂ) (f : Fin (N + 1) → A) : ((eval_eq_zero_of_aeval_eq_zero_of_indep R P).wei_130 f).det = P.det • (R.wei_130 f).det := by
  rw [determinant_substitution_identity, det_mul, ← (algebraMap ℂ A).mapMatrix_apply, ← RingHom.map_det, coordinate_delta_identity, one_mul, Algebra.smul_def, mul_comm]
theorem centralizer_vanishing_criterion (P : transform_compatible N ℂ) (f : Fin (N + 1) → A) : e721402 (eval_eq_zero_of_aeval_eq_zero_of_indep R P) f = e721402 R f * eval_sum_elim_eq_algebra_map_mul 1 0 P := by
  rw [e721402, determinant_substitution_identity, Matrix.map_mul, Matrix.map_map]
  exact congrArg _ (Matrix.ext fun _ _ => R.ev.commutes _)
theorem evaluation_matrix_smul (z : ℂ) (f : Fin (N + 1) → A) : (R.wei_130 fun i => z • f i) = z • R.wei_130 f :=
  Matrix.ext fun i j => Fin.cases rfl (fun a => (R.d a).map_smul z (f i)) j
theorem idempotent_lift_bound (f : Fin (N + 1) → A) (g : A) : (R.wei_130 f).det * g = ∑ r, (R.wei_130 (Function.update f r g)).det * f r ∧
    ∀ a, (R.wei_130 f).det * R.d a g = ∑ r, (R.wei_130 (Function.update f r g)).det * R.d a (f r) := by
  have := fun j => congrFun (mulVec_cramer (R.wei_130 f)ᵀ (Fin.cons g fun p => R.d p g)) j
  simp only [mulVec, dotProduct, cramer_transpose_apply, det_transpose, Pi.smul_apply, smul_eq_mul, transpose_apply,
    show ∀ r, (R.wei_130 f).updateRow r (Fin.cons g fun p => R.d p g) = R.wei_130 (Function.update f r g) from fun r =>
      (Function.comp_update (fun g => (Fin.cons g fun p => R.d p g : Fin (N + 1) → A)) f r g).symm, mul_comm (R.wei_130 f _ _)] at this
  exact ⟨(this 0).symm, fun a => (this a.succ).symm⟩
theorem iterated_action_smul (z : ℂ) : ∀ w x, R.exists_glued_residue_data w (z • x) = z * R.exists_glued_residue_data w x
  | [], x => map_smul R.ev z x
  | a :: w, x => (congrArg (R.exists_glued_residue_data w) ((R.d a).map_smul z x)).trans (iterated_action_smul z w _)
variable {R}
theorem subrepresentation_of_intertwining (h : R.Sub ψ T) (e : T * P = P * T') : (eval_eq_zero_of_aeval_eq_zero_of_indep R P).Sub ψ T' := fun x => ⟨(h x).1, fun a => by
  simp only [transformed_derivation_expansion, (h x).2, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b l => (T' b a * P l b) • ψ (R.d l x))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  exact congrArg (· • _) (by simpa only [mul_apply, mul_comm] using congrFun₂ e l a)⟩
theorem frame_change_matrix (h : R.Sub ψ T) (f : Fin (N + 1) → A) : (e721402 R fun i => ψ (f i)) = e721402 R f * eval_sum_elim_eq_algebra_map_mul 1 0 T := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [e721402, PointedDifferentialAlgebra.wei_130, eval_sum_elim_eq_algebra_map_mul, (h _).1, (h _).2, mul_comm]
theorem diagonal_action_weight {Λ : Fin N → ℂ} (h : R.Sub ψ (diagonal Λ)) : ∀ w x, R.exists_glued_residue_data w (ψ x) = (w.map Λ).prod * R.exists_glued_residue_data w x
  | [], x => (h x).1.trans (one_mul _).symm
  | a :: w, x => by
    rw [PointedDifferentialAlgebra.exists_glued_residue_data, PointedDifferentialAlgebra.exists_glued_residue_data, (h x).2, Finset.sum_eq_single a (fun b _ n => by rw [diagonal_apply_ne _ n, zero_smul]) (by simp),
      iterated_action_smul, diagonal_action_weight h w, diagonal_apply_eq, List.map_cons, List.prod_cons, mul_assoc]
theorem map_aeval_int_1 {A' σ : Type} [CommRing A'] [Algebra ℂ A'] (φ : A →ₐ[ℂ] A') (f : σ → A) (p : MvPolynomial σ ℂ) :
    φ (aeval f p) = aeval (fun i => φ (f i)) p := by
  induction p using MvPolynomial.induction_on <;> simp [*]
end

theorem proj (κ : Type) {n : ℂ} (n0 : n ≠ 0) : ∃ (l : ℂ → ℂ) (Λ : MvPolynomial κ ℂ → MvPolynomial κ Alg_100), l n = 1 ∧
    (∀ x a, is_dependent_over_set a → l (x * a) = l x * a) ∧ ∀ P, (∀ e, P.IsHomogeneous e → (map Alg_100.subtype (Λ P)).IsHomogeneous e) ∧
      ∀ v : κ → ℂ, (∀ i, is_dependent_over_set (v i)) → eval v (map Alg_100.subtype (Λ P)) = l (eval v P) := by
  classical
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton Alg_100 ℂ n).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton Alg_100 n0)
  have m : ∀ x a, is_dependent_over_set a → (l (x * a) : ℂ) = l x * a := fun x a h => by
    rw [mul_comm, mul_comm _ a]; exact congrArg Subtype.val (l.map_smul ⟨a, mem_algebraic_numbers_iff_1.2 h⟩ x)
  refine ⟨fun x => l x, fun P => ∑ ν ∈ P.support, monomial ν (l (P.coeff ν)),
    congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l n = 1), m, fun P => ⟨fun e h => .map (.sum _ _ _ fun ν a =>
      isHomogeneous_monomial _ (h.degree_eq_sum_deg_support a).symm) _, fun v h => ?_⟩⟩
  beta_reduce
  rw [eval_eq v P, map_sum, map_sum, map_sum l, AddSubmonoidClass.coe_finset_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_monomial, eval_monomial, m _ _ (mem_algebraic_numbers_iff_1.1 (prod_mem fun i _ => _root_.pow_mem (mem_algebraic_numbers_iff_1.2 (h i)) _))]
  rfl

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} (c : HomogeneousConePresentation D) {k k' M : ℕ} {α : transform_compatible D.n ℚ} {x y : complex_coordinate_condition D.n ℝ} {ζ z : ℂ}
  (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : smooth_continuity_condition_2) (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : finite_scale_index.F.polynomial_elimination_condition_11)
  (wo : holds_after_finite_extension.analytic_regularity_3) (wz : analytic_mv_polynomial_condition) (analytic_comparison_of_trace : analytic_condition_on_polynomials) (sl : SL) (pc : fib_100.joint_weight_filtration) (hk : fib_100.siegel_uniformization_of_galois_compatibility)
include polynomial_continuity_condition_holds_1
include c count_le_succ_height_mul_pi in
theorem den {f d : complex_coordinate_condition D.n ℝ → ℂ} (a : f ∈ intertwining_condition D) (b : d ∈ intertwining_condition D) (hy : y ∈ D.X) (n : d y ≠ 0)
    (h : ∀ p, D.complex_matrix_function_condition p → d p ≠ 0 → f p = 0) : ∀ x ∈ D.X, f x = 0 :=
  (minimal_relation_of_independent_eval count_le_succ_height_mul_pi f a d b fun _ hx => Set.EqOn.of_subset_closure (s := {x | D.complex_matrix_function_condition x}) (g := fun _ => 0)
    (fun p q => mul_eq_zero.2 (or_iff_not_imp_right.2 (h p q))) (continuous_on_directional_derivative c (mul_mem a b).1) continuousOn_const
    (fun _ q => q.1) (fun x hx => closure_mono (fun _ => And.right)
      ((polynomial_continuity_condition_holds_1 D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩)) hx).resolve_right fun q => n (q y hy)
include a2 polynomial_elimination_of_local_criteria pc hk
theorem level_compatibility_of_galois_comparison (p : 0 < M) (d : 3 ∣ M) (h : D.complex_matrix_function_condition x) (a : D.OrderedFamilyIso D α) (Ψ : transform_compatible D.n ℚ → complex_coordinate_condition D.n ℝ → ℂ) (H : ∀ σ x' u β M',
    (∀ a, is_dependent_over_set a → σ a = a) → C.GaloisLevelCompatibility σ x x' u → ConjugatePeriodLattice M (u M) 1 → D.OrderedFamilyIso D β → 0 < M' →
    (∀ y y', C.conjugate_orbit_condition σ u M' y y' → ∃ v, C.GaloisLevelCompatibility σ (aeval_preserves_congruence D α y) (aeval_preserves_congruence D β y') v) → σ (Ψ α x) = Ψ β x') : is_dependent_over_set (Ψ α x) := by
  haveI : Countable (transform_compatible D.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℚ))
  refine algebraic_number_map_is_algebraic ((a2 Alg_100 algebraic_numbers_countable_3).2.1 _ (((Set.countable_univ.prod (polynomial_continuity_condition_holds_1 D).1).image fun q => Ψ q.1 q.2).mono ?_))
  rintro _ ⟨σ, e, rfl⟩
  obtain ⟨x', u, m, g⟩ := (C.ex M σ p d (e _ (mem_algebraic_numbers_iff_1.2 (C.base M p d).2))).1 x h.1
  obtain ⟨x'', v, m', -⟩ := (fib_100.graded_matrix_ring C).tot M _ _ _ _ p d m _ (ordered_iso_apply_mem a h.1)
  obtain ⟨β, b, -, -, U⟩ := hk D D (fib_100.graded_matrix_ring C) (fib_100.graded_matrix_ring C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨M', p', U⟩ := U 3 three_pos
  exact ⟨(β, x'), ⟨trivial, (polynomial_elimination_of_local_criteria D C σ x x' u m h).1⟩, (H σ x' u β M' (fun a q => e a (mem_algebraic_numbers_iff_1.2 q)) m g b p'
    fun y y' r => (U y y' r).imp fun _ => And.left).symm⟩
theorem dependent_frame_coordinate (p : 0 < M) (d : 3 ∣ M) (h : D.complex_matrix_function_condition x) (a : D.OrderedFamilyIso D α) (i j : Fin (C.r M)) : is_dependent_over_set (exists_intermediate_field_with_indep_generators (C.θ M) i x j) :=
  level_compatibility_of_galois_comparison (C := C) a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria pc hk p d h a (fun _ x => exists_intermediate_field_with_indep_generators (C.θ M) i x j) fun σ x' u _ _ e m g _ _ _ => by
    obtain ⟨-, -, s, s0, hs⟩ := (C.ex M σ p d (e _ (C.base M p d).2)).2 x x' u m g
    simp only [exists_intermediate_field_with_indep_generators, hs, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0]

include lv count_le_succ_height_mul_pi wo wz analytic_comparison_of_trace in
theorem exists_homogeneous_auxiliary_family (p : 0 < M) (d : 3 ∣ M) (w : RationalBoxApproximation.DifferentialHeightData D M (C.θ M) k) : ∃ a : ℂ, a ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous ((c.N + 1) * k + 1) ∧ (∀ ν, is_dependent_over_set (Q.coeff ν)) ∧
      ∀ y ∈ D.X, exists_auxiliary_polynomial_degree_bound c (fun i x => C.θ M x (I i)) y ^ k = a * eval (C.θ M y) Q := by
  obtain ⟨ζ, z, ist_101, -, z0, H⟩ := analytic_independence_of_injective_derivative C c a2 count_le_succ_height_mul_pi wo wz analytic_comparison_of_trace p d w
  obtain ⟨l, Λ, l1, exists_square_decomposition_of_quartic, exi_119⟩ := proj (Fin (C.r M)) (inv_ne_zero z0)
  have o := (lv D 1).2 1 (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (D.norm_kronecker_eq_mul 1).one_mem)
  refine ⟨z⁻¹, inv_ne_zero z0, fun I => ?_⟩
  have witt_linear_map := tripotent_decomposition_pow (tripotent_decomposition_auxiliary c wo (F := coordinate_field_condition_matrix C M ∘ I) fun _ => coordinate_decomposition w _) k
  obtain ⟨R, r1, r2⟩ := (w.2 _ _).1 witt_linear_map
  obtain ⟨i, hi⟩ : ∃ i, coordinate_field_condition_matrix C M i D.y₀ ≠ 0 := Function.ne_iff.1 ((C.base M p d).1.model.ne _ exists_bounded_polynomial_coefficients)
  refine ⟨_, (exi_119 R).1 _ r1, fun ν => by rw [coeff_map]; exact mem_algebraic_numbers_iff_1.1 (Subtype.prop _), fun y hy => sub_eq_zero.1
    (den c count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 (f := fun x => exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I) x ^ k - z⁻¹ * eval (C.θ M x) (map Alg_100.subtype (Λ R))) (d := coordinate_field_condition_matrix C M i)
      (sub_mem witt_linear_map.1 ((intertwining_condition D).smul_mem (eval_mem_weight_filtration (C.base M p d).1.integral_of_derivation_valuation_bounds _) z⁻¹)) (coordinate_decomposition w i).1 exists_bounded_polynomial_coefficients hi (fun x h n => ?_) y hy)⟩
  have al := level_compatibility_of_galois_comparison (C := C) a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria pc hk p d h o (fun _ x => z * exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I) x ^ k / coordinate_field_condition_matrix C M i x ^ ((c.N + 1) * k + 1))
    fun σ x' u _ _ e m g _ _ _ => by
      obtain ⟨s, r, q, q'⟩ := H σ x x' (e _ (ist_101.isAlgebraic.extendScalars Int.cast_injective)) ⟨u, m, g⟩
      simp only [q.2.2.1, q.2.2.2, map_div₀, map_mul, map_pow, mul_pow]
      rw [← mul_assoc, q', mul_comm (σ z) (s ^ _), mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ q.1)]
  have e : C.θ M x = C.θ M x i • exists_intermediate_field_with_indep_generators (C.θ M) i x := funext fun j => (mul_div_cancel₀ _ n).symm
  have e1 : exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I) x ^ k = _ := r2 x h.1
  refine sub_eq_zero.2 (e1.trans ?_)
  replace n : C.θ M x i ≠ 0 := n
  beta_reduce at al
  have hs := fun Q (q : IsHomogeneous Q ((c.N + 1) * k + 1)) => show eval (C.θ M x) Q = _ from
    (congrArg (eval · Q) e).trans (BoundedIntegralSolution.homogeneous_ideal_vanishes_smul q _ _)
  rw [e1, hs _ r1, mul_div_assoc, coordinate_field_condition_matrix, mul_div_cancel_left₀ _ (pow_ne_zero _ n)] at al
  have := exists_square_decomposition_of_quartic z⁻¹ _ al
  rw [inv_mul_cancel_left₀ z0] at this
  rw [hs _ r1, hs _ ((exi_119 R).1 _ r1), (exi_119 R).2 _ (dependent_frame_coordinate a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria pc hk p d h o i), this, l1]
  field_simp

variable (C k) in
def transfer_derivation_bounds (α : transform_compatible D.n ℚ) : Fin (C.r 3) ⊕ Fin (C.r 3) → complex_coordinate_condition D.n ℝ → ℂ := Sum.elim (exists_rational_intertwiner_of_weight_vanishing C) fun i => sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i)
variable (C k M) in
def normalized_coordinate_ratio (α : transform_compatible D.n ℚ) (p : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) (x : complex_coordinate_condition D.n ℝ) : ℂ := coordinate_field_condition_matrix C M p.1 x * transfer_derivation_bounds C k α p.2 x
theorem derivative_denominator_bound (g : chart_arithmetic_condition C c k ζ z) (h : D.complex_matrix_function_condition x) (a : D.OrderedFamilyIso D α) (i : Fin (C.r 3)) : (∀ j, is_dependent_over_set (transfer_derivation_bounds C k α j x / exists_rational_intertwiner_of_weight_vanishing C i x)) ∧
    ∀ j, is_dependent_over_set (z * map_polynomial_family_comp C c k α j x / exists_rational_intertwiner_of_weight_vanishing C i x ^ ((c.N + 1) * k + 1)) := by
  have az : is_dependent_over_set ζ := g.1.1.isAlgebraic.extendScalars Int.cast_injective
  refine ⟨fun j => level_compatibility_of_galois_comparison (C := C) a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria pc hk three_pos dvd_rfl h a (fun α x => transfer_derivation_bounds C k α j x / exists_rational_intertwiner_of_weight_vanishing C i x) ?_, fun j =>
    level_compatibility_of_galois_comparison (C := C) a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria pc hk three_pos dvd_rfl h a (fun α x => z * map_polynomial_family_comp C c k α j x / exists_rational_intertwiner_of_weight_vanishing C i x ^ ((c.N + 1) * k + 1)) ?_⟩ <;>
    intro σ x' u β M' e m _ b p U <;> obtain ⟨s, s0, t, t'⟩ := g.2.2 σ u α β M' (e _ az) a b p U x x' ⟨u, m, conjugate_period_lattice_refl⟩
  · have : transfer_derivation_bounds C k β j x' = s * σ (transfer_derivation_bounds C k α j x) := Sum.rec (fun j => (t j).1) (fun j => (t j).2) j
    simp only [this, (t i).1, map_div₀, mul_div_mul_left _ _ s0]
  · simp only [t', (t i).1, map_div₀, map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
omit polynomial_continuity_condition_holds_1 a2 polynomial_elimination_of_local_criteria pc hk in
include hc ce cn in
theorem coordinate_matrix_power_identity (w : RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k) (w' : RationalBoxApproximation.DifferentialHeightData D M (C.θ M) k') (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (hx : x ∈ D.X) :
    exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ fun r => (t, .inl (I r))) x = coordinate_field_condition_matrix C M t x ^ (c.N + 1) * exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) x :=
  det_scaled_derivations c hc ce cn (F := coordinate_field_condition_matrix C 3 ∘ I) hx (coordinate_decomposition w' t).1.1 fun _ => (coordinate_decomposition w _).1.1
include hc ce cn lv wo wz analytic_comparison_of_trace sl
theorem differential_height_minor_bound (w : RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k) (p : 0 < M) (d : 3 ∣ M) (w' : RationalBoxApproximation.DifferentialHeightData D M (C.θ M) k') (g : chart_arithmetic_condition C c k ζ z) (h : D.complex_matrix_function_condition x)
    (a : D.OrderedFamilyIso D α) (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (J : Fin (c.N + 1) → _) :
    is_dependent_over_set (exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ J) x / exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ fun r => (t, .inl (I r))) x) := by
  refine level_compatibility_of_galois_comparison (C := C) a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria pc hk p d h a (fun α x => exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ J) x / exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ fun r => (t, .inl (I r))) x)
    fun σ x' u β M' e m g' b p' U => ?_
  have e' := e _ (C.base M p d).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := exists_orthogonal_decomposition c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := exists_orthogonal_decomposition c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * (M * M') := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * (M * M') := (d₁.mul_right _).mul_right _
  have h_le_4040 : M ∣ M₁ * M₂ * (M * M') := (dvd_mul_right _ _).mul_left _
  have f₀ := fun i => tripotent_decomposition_transfer lv d₃ (coordinate_decomposition w i)
  have E := analytic_comparison_of_trace D C c σ x x' u _ (k' + k) _ (normalized_coordinate_ratio C k M α) (normalized_coordinate_ratio C k M β) p₃ d₃ m (fun q => ⟨tripotent_decomposition_mul (tripotent_decomposition_transfer lv h_le_4040 (coordinate_decomposition w' _))
    (Sum.rec (motive := fun j => D.OrthogonalTripotentDecomposition _ k (transfer_derivation_bounds C k α j)) f₀ (fun i => tripotent_decomposition_transfer lv ((dvd_mul_right M₁ M₂).mul_right _) (f₁ i)) q.2),
    tripotent_decomposition_mul (tripotent_decomposition_transfer lv h_le_4040 (coordinate_decomposition w' _)) (Sum.rec (motive := fun j => D.OrthogonalTripotentDecomposition _ k (transfer_derivation_bounds C k β j)) f₀
      (fun i => tripotent_decomposition_transfer lv ((dvd_mul_left M₂ M₁).mul_right _) (f₂ i)) q.2)⟩) fun y y' r => by
      have exi_145 := ((fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring C) σ x x' u m).2.2.2 _ y y' p₃ d₃ r).1
      obtain ⟨v, m₁, g₁⟩ := exi_145 M h_le_4040
      obtain ⟨s, r, q⟩ := scaled_from_cols_weight_le C c wz analytic_comparison_of_trace p d w' e' ⟨v, m₁, conjugate_period_lattice_trans g₁ g'⟩
      obtain ⟨s', s0, t, -⟩ := g.2.2 σ u α β M' (e _ (g.1.1.isAlgebraic.extendScalars Int.cast_injective)) a b p' U y y'
        (exi_145 M' ((dvd_mul_left _ _).mul_left _))
      refine ⟨s * s', mul_ne_zero q.1 s0, funext fun j => ?_⟩
      have : transfer_derivation_bounds C k β j.2 y' = s' * σ (transfer_derivation_bounds C k α j.2 y) := Sum.rec (motive := fun j => transfer_derivation_bounds C k β j y' = s' * σ (transfer_derivation_bounds C k α j y))
        (fun j => (t j).1) (fun j => (t j).2) j.2
      rw [Pi.smul_apply, smul_eq_mul, normalized_coordinate_ratio, normalized_coordinate_ratio, this, q.2.2.1, map_mul, mul_mul_mul_comm]
  obtain ⟨s, -, s0, -, q, -⟩ := scaled_from_cols_weight_le C c wz analytic_comparison_of_trace p d w' e' ⟨u, m, g'⟩
  obtain ⟨-, r, -, tendsto_inv_pow_at_top_zero, -, q'⟩ := scaled_from_cols_weight_le C c wz analytic_comparison_of_trace three_pos dvd_rfl w (e _ (C.base 3 three_pos dvd_rfl).2) ⟨u, m, (C.wf _ _ _ _ m).2.2.1⟩
  have e0 : exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M β ∘ fun r => (t, .inl (I r))) x' =
      s ^ (c.N + 1) * r * σ (exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ fun r => (t, .inl (I r))) x) := by
    rw [coordinate_matrix_power_identity c hc ce cn w w' t I h.1, coordinate_matrix_power_identity c hc ce cn w w' t I (C.wf _ _ _ _ m).2.1, q, q', map_mul, map_pow]; ring
  beta_reduce
  by_cases n : exists_auxiliary_polynomial_degree_bound c (normalized_coordinate_ratio C k M α ∘ fun r => (t, .inl (I r))) x = 0
  · rw [e0, n, map_zero, mul_zero, div_zero, div_zero, map_zero]
  · rw [coordinate_factor_identity E n e0 J, e0, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ s0) tendsto_inv_pow_at_top_zero), map_div₀]

end finite_scale_index.weight_submonoid.P
