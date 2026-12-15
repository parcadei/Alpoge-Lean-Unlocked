import P.ZeroFreePolydiscIffRingBifiltration_M29731
import P.ValuationPowDegreeLeOfTotalDegreeLe_M26734
import P.ExistsCongruentLiftOfSmallCoordinates_M63005
import P.AdjointRelationOfTraceSqEq_M77761

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open finite_scale_index.SelfAdjointLieProjection (SplitAdicFrameConditions local_condition_of_mem_1 self_adjoint_lie_projection_map_1 differential_transition_mul frobenius_lifts_congruent witt_lift_of_coordinate_congruence bounded_matrix_comparison_of_odd_prime differential_transform_identity SplitInvariantFrame eq_zero_of_mem_all_ideal_powers)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : transform_compatible n A}
  {Z Z' : complex_coordinate_condition n A}

variable (p H μ) in
structure PrimeAdicLiftingHypotheses : Prop where
  hp : p.Prime
  o : p ≠ 2
  g_of_lefschetz_and_symmetric_operators : ∀ {A : Type} [CommRing A], comm_ring_condition p A → PairedRepresentationBounds H μ A
  transfer_invariant_valuation_predicate : ∀ {A : Type} [CommRing A] {Λ} {g : transform_compatible n A}, comm_ring_condition p A → g ∈ growth_subalgebra.G H Λ ⊤ → valuation_transform_condition H Λ g
  wn : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : ScaledLaurentMonomialData n m R} {φ : A →+* A} {x G}, a.AffineRelationSystem p H μ Λ → comm_ring_condition p A → Lift p φ →
    ControlledFiberMap p H a φ x G → differential_family_bound p H μ Λ G ∧ ∀ d, differential_transform_compatible H a a d x (φ.comp x) G
  exists_congruent_lift_of_small_coordinates : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : ScaledLaurentMonomialData n m R} {Z}, a.AffineRelationSystem p H μ Λ → comm_ring_condition p A → wit_100 H μ Λ Z → ∀ x : R →+* A,
    ∃! x', dist_le_of_observable_family_close (differential_lie_comparison_reindex p A) x x' ∧ ∃ Y, SelfAdjointLieProjection H a (differential_lie_comparison_reindex p A) x x' Y ∧ RingBifiltration H μ (Y * ex H ((p : A) • Z))
theorem exists_adic_lifting_threshold (s : growth_subalgebra.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → PrimeAdicLiftingHypotheses p H μ := by
  obtain ⟨c, c0, h⟩ := lie_word_functional_of_index_bounds s
  obtain ⟨c1, -, h1⟩ := finite_scale_index.SelfAdjointLieProjection.projection_inverse_identities _ _ H s
  obtain ⟨c2, -, h2⟩ := finite_scale_index.SelfAdjointLieProjection.exists_congruent_lift_of_small_coordinates _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P affine_lie_morphism_of_torsion_fixed f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P affine_lie_morphism_of_torsion_fixed).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (bounded_matrix_comparison_of_odd_prime hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have log_height_ratio_le : IsUnit (2 * 3 : A) := by convert E.log_height_ratio_le using 1; norm_num
  have γ : growth_subalgebra.PairedRepresentationBounds H A := ⟨isUnit_of_mul_isUnit_left log_height_ratio_le, isUnit_of_mul_isUnit_right log_height_ratio_le, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.mem_of_coordinate_extension i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from growth_subalgebra.coeff_derivative_recurrence i] at this
    rw [growth_subalgebra.coeff_derivative_recurrence]; exact this⟩
  obtain ⟨g', -, e⟩ := growth_subalgebra.binary_lie_comparison_property.exists_right_inverse_mem γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), growth_subalgebra.binary_lie_comparison_property.parabolic_lie_automorphism_of_mem γ h⟩, fun i j z => by_contra fun c =>
    z (growth_subalgebra.binary_lie_comparison_property.mem_homogeneous_monomial_circuit_1 h i j c)⟩
theorem uniform_paired_coordinate_condition_of_lifting {Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop}
    (h : ∀ p n l (H : WeightedLieBasis n l) μ Λ c, PrimeAdicLiftingHypotheses p H μ → Q p H μ Λ c) : uniform_paired_coordinate_condition Q :=
  fun n l H s => (exists_adic_lifting_threshold s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩

theorem controlled_fiber_map_comp (h : ControlledFiberMap p H a φ x G) (τ : A →+* B) {ψ : B →+* B} (e : ψ.comp τ = τ.comp φ) : ControlledFiberMap p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  refine ⟨Y.map τ, ?_, Matrix.map_mul⟩
  rw [← RingHom.comp_assoc x τ ψ, e]; exact self_adjoint_lie_projection_map_1 τ (witt_lift_of_coordinate_congruence τ) t
theorem one_map_dual_derivation (d : DualDerivationBasis A) : (1 : transform_compatible n A).map d = 0 := by
  ext i j; simp [one_apply, apply_ite d]
theorem differential_transform_inverse {d : DualDerivationBasis A} {y : R' →+* A} (h : differential_transform_compatible H a b d x y g) (e : g' * g = 1) : differential_transform_compatible H b a d y x g' := by
  have z := finite_scale_index.SelfAdjointLieProjection.PeriodGrowthBounds.derivation_map_matrix_mul d g' g
  rw [e, one_map_dual_derivation] at z
  rw [differential_transform_compatible, ← mul_one (_ + _), ← mul_eq_one_comm.1 e, ← mul_assoc, add_mul, mul_assoc g', ← h, mul_add, ← add_assoc, ← z, zero_add,
    ← mul_assoc, e, one_mul]
theorem equivariant_translation {c : A} (r : IsRegular c) (e : g * g' = c • 1) : IsRegular g.det :=
  (isRegular_mul_iff.1 (by rw [← det_mul, e, det_smul, det_one, mul_one]; exact r.pow _)).1
theorem mul_right_cancel_of_regular {c : A} (r : IsRegular c) (e : g * g' = c • 1) (h : G * g = G' * g) : G = G' :=
  smul_cancel_of_regular r (by rw [← mul_one G, ← mul_one G', ← mul_smul_comm, ← mul_smul_comm, ← e, ← mul_assoc, h, mul_assoc])
theorem eq_of_adic_matrix_bounds {I : Ideal A} [IsHausdorff I A] (u : (p : A) ∈ I) (s : ∀ w : R, ∃ a, (p : R) ∣ w - a ^ p) (h : dist_le_of_observable_family_close I x x') : x' = x := by
  have : ∀ k w, x' w - x w ∈ I ^ (k + 1) := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact h
    | succ k ih =>
      intro w
      obtain ⟨a, b, e⟩ := s w
      obtain ⟨r, f⟩ := Polynomial.powAddExpansion (x a) (x' a - x a) p
      have : x' w - x w = (x' b - x b) * p + (x' a - x a) * (p * x a ^ (p - 1) + r * (x' a - x a)) := by
        rw [add_sub_cancel] at f
        rw [sub_eq_iff_eq_add.1 e]; simp only [map_add, map_mul, map_pow, map_natCast]
        linear_combination f
      rw [this, pow_succ]
      exact add_mem (Ideal.mul_mem_mul (ih b) u) (Ideal.mul_mem_mul (ih a) (add_mem (I.mul_mem_right _ u) (I.mul_mem_left _ (h a))))
  exact RingHom.ext fun w => sub_eq_zero.1 (eq_zero_of_mem_all_ideal_powers (I := I) fun k => Ideal.pow_le_pow_right k.le_succ (this k w))
theorem exists_pow_congruent_mod_prime (w : FourierJacobiConditions p W) (c : W) : ∃ a, (p : W) ∣ c - a ^ p := by
  have := Ideal.Quotient.nontrivial_iff.2 w.2.2.1.ne_top
  have := (Ideal.Quotient.mk (differential_lie_comparison_reindex p W)).domain_nontrivial
  obtain ⟨a, e⟩ := w.2.2.2 _ (Polynomial.monic_X_pow_sub_C c w.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C w.1.pos]; exact_mod_cast w.1.pos)
  exact ⟨a, dvd_sub_comm.1 (by simpa using e)⟩
theorem exists_bounded_projective_scaling (h : Lie.ProductFieldAutomorphism H.L g) : valuation_transform_condition H ⊤ g := ⟨h, fun _ _ _ => trivial⟩
theorem norm_kronecker_eq_mul : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) g ↔ valuation_transform_condition H ⊤ g ∧ RingBifiltration H μ g ∧ RingBifiltration H (-μ) g := by
  have z : ∀ i j, H.wt i - H.wt j ∈ growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ ↔ H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := fun i j => by
    simp [growth_subalgebra.homogeneous_pullback_vanishing, sub_eq_zero]
  simp only [valuation_transform_condition, RingBifiltration, z, dotProduct_neg]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ _ => trivial⟩, fun i j c => by_contra fun e => c.ne (h.2 i j e), fun i j c =>
    by_contra fun e => c.ne (by rw [h.2 i j e])⟩, fun h => ⟨h.1.1, fun i j e => by
      have := mt (h.2.1 i j) e; have := mt (h.2.2 i j) e; omega⟩⟩
theorem commutes_with_bilinear_operator (h : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) g) : g * bounded_bilinear_relation_complexity p H μ A = bounded_bilinear_relation_complexity p H μ A * g := by
  ext i j
  rw [bounded_bilinear_relation_complexity, mul_diagonal, diagonal_mul, mul_comm]
  by_cases e : g i j = 0
  · rw [e, mul_zero, mul_zero]
  · have := mt ((norm_kronecker_eq_mul.1 h).2.1 i j) e
    have := mt ((norm_kronecker_eq_mul.1 h).2.2 i j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    rw [show H.wt j ⬝ᵥ μ = H.wt i ⬝ᵥ μ by omega]
theorem ring_bifiltration_diagonal_1 (d : Fin n → A) : RingBifiltration H μ (diagonal d) := complex_eigenspace_factorization.2 (diagonal_germ_bound (localized_indicator_weight_sub_eq μ).zero_mem d)
theorem ex_conjugation (h : g * ad H.L A Z = ad H.L A Z' * g) : g * ex H Z = ex H Z' * g := by
  rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sq, sq, ← mul_assoc, h,
    mul_assoc, h, mul_assoc]

namespace PrimeAdicLiftingHypotheses
variable (K : PrimeAdicLiftingHypotheses p H μ) (ok : a.AffineRelationSystem p H μ Λ) (P : comm_ring_condition p A)
include K ok P
theorem exists_unique_self_adjoint_projection (h : dist_le_of_observable_family_close (differential_lie_comparison_reindex p A) x x') : ∃! Y, SelfAdjointLieProjection H a (differential_lie_comparison_reindex p A) x x' Y := (local_condition_of_mem_1 ok).exists_unique_self_adjoint_projection K.hp (bounded_matrix_comparison_of_odd_prime K.hp K.o P) h
theorem automorphy_factor_action {x'' Y'} (t : SelfAdjointLieProjection H a (differential_lie_comparison_reindex p A) x x' Y) (t' : SelfAdjointLieProjection H a (differential_lie_comparison_reindex p A) x' x'' Y') : SelfAdjointLieProjection H a (differential_lie_comparison_reindex p A) x x'' (Y' * Y) :=
  (local_condition_of_mem_1 ok).lie_projection_comp K.hp (bounded_matrix_comparison_of_odd_prime K.hp K.o P) t.1 t t'.1 t'
theorem projection_congruent_one (t : SelfAdjointLieProjection H a (differential_lie_comparison_reindex p A) x x' Y) : valuation_transform_condition H Λ Y ∧ ∀ i j, (p : A) ∣ (Y - 1) i j :=
  (local_condition_of_mem_1 ok).projection_congruent_one K.hp (bounded_matrix_comparison_of_odd_prime K.hp K.o P) t.1 t
theorem self_adjoint_projection_refl (x : R →+* A) : SelfAdjointLieProjection H a (differential_lie_comparison_reindex p A) x x 1 := by
  obtain ⟨Y, t, u⟩ := K.exists_unique_self_adjoint_projection ok P (x := x) fun f => (sub_self (x f)).symm ▸ zero_mem _
  exact (K.projection_congruent_one ok P t).1.1.1.mul_eq_left.1 (u _ (K.automorphy_factor_action ok P t t)) ▸ t
theorem exists_unique_controlled_fiber_map (affine_lie_morphism_of_torsion_fixed : Lift p φ) (x : R →+* A) : ∃! G, ControlledFiberMap p H a φ x G := by
  obtain ⟨Y, t, u⟩ := K.exists_unique_self_adjoint_projection ok P (frobenius_lifts_congruent (x := x) affine_lie_morphism_of_torsion_fixed ok.pad.2)
  exact ⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => u Y' t' ▸ e⟩
theorem controlled_fiber_map_of_commutes (e : φ.comp x = x.comp a.φ) : ControlledFiberMap p H a φ x (a.G.map x) := ⟨1, e ▸ K.self_adjoint_projection_refl ok P _, (one_mul _).symm⟩
theorem controlled_fiber_map_comparison_1 (h_loc_15063 : b.AffineRelationSystem p H μ Λ') {η : R' →+* R} {Γ G₀ : transform_compatible n R} (fl : ∀ i, differential_transform_compatible H a b (a.d i) (.id R) η Γ)
    (f : ControlledFiberMap p H b a.φ η G₀) (c : com_120 a.φ a.G G₀ Γ) (f1 : ControlledFiberMap p H a φ x G) (f2 : ControlledFiberMap p H b φ (x.comp η) G') :
    com_120 φ G G' (Γ.map x) := by
  obtain ⟨pol_105, t0, rfl⟩ := f
  obtain ⟨AnalyticPolynomials_1, t1, rfl⟩ := f1
  obtain ⟨DedekindArithmetic_10, t2, rfl⟩ := f2
  obtain ⟨Y, t, -⟩ := K.exists_unique_self_adjoint_projection h_loc_15063 P (x := (x.comp a.φ).comp η) (x' := (φ.comp x).comp η) fun f => t1.1 (η f)
  have spe_100 : pol_105.map x * b.G.map (x.comp η) * Γ.map x = Γ.map (x.comp a.φ) * a.G.map x := by
    have := congrArg (·.map x) c
    simp only [Matrix.map_mul] at this
    exact this
  rw [com_120, (K.exists_unique_self_adjoint_projection h_loc_15063 P t2.1).unique t2 (K.automorphy_factor_action h_loc_15063 P (self_adjoint_lie_projection_map_1 x (witt_lift_of_coordinate_congruence x) t0) t), mul_assoc Y, mul_assoc Y, spe_100, ← mul_assoc,
    (local_condition_of_mem_1 ok).projection_intertwines_base_change K.hp (bounded_matrix_comparison_of_odd_prime K.hp K.o P) t1.1 t1 (local_condition_of_mem_1 h_loc_15063) fl t, mul_assoc]
  rfl
end PrimeAdicLiftingHypotheses
theorem controlled_fiber_map_comparison_1 : integral_evaluation_condition_1 := uniform_paired_coordinate_condition_of_lifting fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ h_loc_15063 fl f c _ _ _ _ P _ => K.controlled_fiber_map_comparison_1 ok P h_loc_15063 fl f c

end finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
