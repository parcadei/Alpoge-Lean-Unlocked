import P.ExistsQuarticDuplicationMatrix_M53412
import P.ExistsBoundedCounterexampleCondition_M04601

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open Matrix BoundedLieFiltration Filter
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l m m' p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : ScaledLaurentMonomialData n m R} {a' : ScaledLaurentMonomialData n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : transform_compatible n A} {π : A}

theorem analytic_matrix_bounds_refl (x : R →+* A) : dist_le_of_observable_family_close I x x := fun _ => (sub_self (x _)).symm ▸ I.zero_mem
theorem analytic_matrix_bounds_symm (h : dist_le_of_observable_family_close I x x') : dist_le_of_observable_family_close I x' x := fun f => neg_sub (x' f) _ ▸ I.neg_mem (h f)
theorem weighted_partial_coeff_matrix (h : dist_le_of_observable_family_close I x x') (k : dist_le_of_observable_family_close I x' x'') : dist_le_of_observable_family_close I x x'' := fun f => sub_add_sub_cancel (x'' f) (x' f) _ ▸ I.add_mem (k f) (h f)
theorem self_adjoint_projection_of_pow_le (h : SelfAdjointLieProjection H a I x x' Y) (m : dist_le_of_observable_family_close J x x') {k : ℕ} (e : I ^ k ≤ J) : SelfAdjointLieProjection H a J x x' Y :=
  ⟨m, h.2.imp fun _ c => ⟨c.1, fun j => (c.2 (k * j)).mono fun _ c i i' => Ideal.pow_right_mono e j (pow_mul I k j ▸ c i i')⟩⟩
theorem self_adjoint_lie_projection_map {J : Ideal B} (τ : A →+* B) (h : SelfAdjointLieProjection H a I x x' Y) (e : I.map τ ≤ J) : SelfAdjointLieProjection H a J (τ.comp x) (τ.comp x') (Y.map τ) := by
  obtain ⟨h, q, c, d⟩ := h
  refine ⟨fun f => e (map_sub τ (x' f) _ ▸ Ideal.mem_map_of_mem τ (h f) :), τ ∘ q, fun K => by simpa using congrArg τ (c K),
    fun k => (d k).mono fun N c i j => ?_⟩
  have := Ideal.pow_right_mono e k (Ideal.map_pow τ I k ▸ Ideal.mem_map_of_mem τ (c i j))
  simpa [Matrix.sum_apply] using this
theorem map_span_nat_cast_le (τ : A →+* B) : (Ideal.span {(p : A)}).map τ ≤ Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
theorem self_adjoint_projection_replace (h : SelfAdjointLieProjection H a I x x' Y) (φ G) : SelfAdjointLieProjection H ⟨a.t, a.d, a.A, φ, G⟩ I x x' Y := by
  have : exists_glued_residue_data H ⟨a.t, a.d, a.A, φ, G⟩ = exists_glued_residue_data H a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [exists_glued_residue_data, ih]
  unfold SelfAdjointLieProjection
  rw [this]
  exact h
theorem adic_complete_of_pow_le (h : IsAdicComplete J A) (l : J ≤ I) {k : ℕ} (e : I ^ k ≤ J) : IsAdicComplete I A := by
  have e' : ∀ j, I ^ ((k + 1) * j) ≤ J ^ j := fun j => pow_mul I _ j ▸ Ideal.pow_right_mono
    ((Ideal.pow_le_pow_right k.le_succ).trans e) j
  have : IsHausdorff I A := ⟨fun x c => h.haus x fun j => (c _).mono (Submodule.smul_mono_left (e' j))⟩
  have : IsPrecomplete I A := ⟨fun f c => (h.prec (f := fun j => f ((k + 1) * j)) fun u =>
    (c (Nat.mul_le_mul_left _ u)).mono (Submodule.smul_mono_left (e' _))).imp fun L u j =>
      (c (Nat.le_mul_of_pos_left j k.succ_pos)).trans ((u j).mono (Submodule.smul_mono_left (Ideal.pow_right_mono l j)))⟩
  constructor
theorem eq_zero_of_forall_pow_dvd (h : IsAdicComplete I A) {z : A} (e : ∀ k, z ∈ I ^ k) : z = 0 := h.haus z fun k => by simpa [SModEq.zero] using e k
theorem determinant_valuation_le (h : IsAdicComplete I A) {z : A} (e : z - 1 ∈ I) : IsUnit z := by
  simpa using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I e) 1
theorem bounded_matrix_of_power_factorization (hp : p.Prime) (r : IsRegular (p : A)) (r' : IsRegular π) (h : IsAdicComplete I A) (m : (p : A) ∈ I) (m' : π ∈ I)
    (e : ∀ j v, (p - 1) * v ≤ j → ∃ c ∈ I ^ ((j + 1) / 2), π ^ j = p ^ v * c) : BoundedMatrixComparison p I π := by
  have : ∀ j, ∃ q ∈ I ^ ((j + 1) / 2), (j + 1).factorial • q = π ^ j := fun j => by
    have := Fact.mk hp
    obtain ⟨c, c1, c2⟩ := e j _ (Nat.le_of_lt_succ (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p j.succ_ne_zero))
    obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (Nat.coprime_ordCompl hp (Nat.factorial_ne_zero (j + 1)))).intCast (R := A)
    obtain ⟨u, hu⟩ := (isUnit_of_mul_isUnit_right (determinant_valuation_le h (z := t * _) (by
      rw [← st, sub_add_cancel_right, Int.cast_natCast]; exact I.neg_mem (I.mul_mem_left s m)))).exists_right_inv
    refine ⟨u * c, Ideal.mul_mem_left _ u c1, ?_⟩
    rw [c2, nsmul_eq_mul, ← Nat.factorization_def _ hp]
    nth_rw 1 [← Nat.ordProj_mul_ordCompl_eq_self (j + 1).factorial p]
    rw [Int.cast_natCast] at hu
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc _ u, hu, one_mul]
  choose q h1 h2 using this
  exact ⟨r, r', h, m, m', q, h2, fun j => Ideal.pow_le_self (by omega) (h1 _), fun k => eventually_atTop.2 ⟨2 * k, fun j e =>
    Ideal.pow_le_pow_right (by omega) (h1 j)⟩⟩
theorem exists_adic_divided_powers (hp : p.Prime) (h3 : 3 < p) (h : comm_ring_condition p A) : BoundedMatrixComparison p (Ideal.span {(p : A)}) p :=
  have m := Ideal.mem_span_singleton_self (p : A)
  bounded_matrix_of_power_factorization hp h.1 h.1 h.2 m m fun j v e => have : 2 * v ≤ j := (Nat.mul_le_mul_right v (by omega)).trans e
    ⟨p ^ (j - v), Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow m _), by rw [← pow_add, Nat.add_sub_cancel' (by omega)]⟩
theorem analytic_matrix_bounds_of_lifts {φ : R →+* R} {ψ : A →+* A} (h : Lift p φ) (k : Lift p ψ) : dist_le_of_observable_family_close (Ideal.span {(p : A)}) (x.comp φ) (ψ.comp x) := fun f => by
  have := sub_mem (k (x f)) (map_span_nat_cast_le x (Ideal.mem_map_of_mem x (h f)))
  rwa [map_sub, map_pow, sub_sub_sub_cancel_right] at this
theorem definable_of_prime_presentations (o : a.AffineRelationSystem p H μ Λ) (m : (p : A) ∈ I) (h : dist_le_of_observable_family_close I x x') {k : ℕ} (e : I ^ k ≤ Ideal.span {π ^ 2})
    (d : ∀ i, π ∣ x' (a.t i) - x (a.t i)) (f : R) : π ^ 2 ∣ x' f - (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i))) := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ 2})
  let y : R →+* A ⧸ Ideal.span {π ^ 2} :=
    { toFun f := q (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i)))
      map_one' := by simp
      map_zero' := by simp
      map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' f g := (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by
        convert sq π ▸ mul_dvd_mul (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i f)))
          (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i g))) using 1
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring))).symm }
  have c : ∀ z ∈ I, q z ∈ I.map q := fun _ => Ideal.mem_map_of_mem q
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun ((o.exists_unique_adic_variable_lift _ (I.map q) (adic_complete_of_pow_le (J := ⊥) (k := k)
    inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (e.trans Ideal.mk_ker.ge)))
    (map_natCast q p ▸ c _ m) (q.comp x) (fun i => q (x' (a.t i))) fun i => c _ (h _)).unique (y₁ := q.comp x') (y₂ := y)
      ⟨fun f => c _ (h f), fun _ => rfl⟩ ⟨fun f => c (x f + _ - x f) (by
        rw [add_sub_cancel_left]; exact I.sum_mem fun i _ => I.mul_mem_left _ (h _)), fun j => congrArg q (by simp [o.dt])⟩) f))

variable (p H μ Λ) in
structure PrimeAdicLiftingHypotheses : Prop where
  hp : p.Prime ∧ 3 < p
  g_of_lefschetz_and_symmetric_operators : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → PairedRepresentationBounds H μ A
  ty : ∀ m (R : Type) [CommRing R] (a : ScaledLaurentMonomialData n m R), a.AffineRelationSystem p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x x', BoundedMatrixComparison p I π →
    dist_le_of_observable_family_close (Ideal.span {π}) x x' → (∃! Y, SelfAdjointLieProjection H a I x x' Y) ∧ ∀ Y, SelfAdjointLieProjection H a I x x' Y → valuation_transform_condition H Λ Y ∧ growth_subalgebra.coordinate_integrality_condition_1 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', valuation_transform_condition H Λ Y' ∧ Y * bounded_bilinear_relation_complexity p H μ A = bounded_bilinear_relation_complexity p H μ A * Y') ∧
    ∀ x'' Y', dist_le_of_observable_family_close (Ideal.span {π}) x' x'' → SelfAdjointLieProjection H a I x' x'' Y' → SelfAdjointLieProjection H a I x x'' (Y' * Y)
  nat : ∀ m (R : Type) [CommRing R] (a : ScaledLaurentMonomialData n m R), a.AffineRelationSystem p H μ Λ → ∀ (A : Type) [CommRing A] m' (R' : Type) [CommRing R']
    (a' : ScaledLaurentMonomialData _ m' R') Λ' (η : R' →+* R) Γ, a'.AffineRelationSystem p H μ Λ' → (∀ i, differential_transform_compatible H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y',
    BoundedMatrixComparison p I π → dist_le_of_observable_family_close (Ideal.span {π}) x x' → SelfAdjointLieProjection H a I x x' Y → SelfAdjointLieProjection H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
  exists_congruent_lift_of_small_coordinates : ∀ m (R : Type) [CommRing R] (a : ScaledLaurentMonomialData n m R), a.AffineRelationSystem p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x, BoundedMatrixComparison p I π →
    (∀ Z, wit_100 H μ Λ Z → ∃! x', dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ ∃ Y, SelfAdjointLieProjection H a I x x' Y ∧ RingBifiltration H μ (Y * ex H (π • Z))) ∧
    ∀ g : transform_compatible _ A, valuation_transform_condition H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) → ∃! Z, wit_100 H μ Λ Z ∧ RingBifiltration H μ (g * ex H (π • Z))
theorem exists_adic_lifting_threshold (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) : uniform_paired_coordinate_condition fun p _ _ H μ Λ _ => PrimeAdicLiftingHypotheses p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := lie_word_functional_of_index_bounds s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, h3⟩ := exists_congruent_lift_of_small_coordinates n l H s
  exact ⟨c0 + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩

theorem ring_bifiltration_one : RingBifiltration H μ (1 : transform_compatible n A) := fun _ _ h => one_apply_ne fun e => h.ne (by rw [e])
variable (K : PrimeAdicLiftingHypotheses p H μ Λ) (o : a.AffineRelationSystem p H μ Λ) (d : BoundedMatrixComparison p I π)
include K o d
theorem PrimeAdicLiftingHypotheses.tendsto_of_flat_valuation_transfer (x : R →+* A) : SelfAdjointLieProjection H a I x x 1 := by
  obtain ⟨⟨Y, h, u⟩, c⟩ := K.ty _ _ a o A I π x x d (analytic_matrix_bounds_refl x)
  rwa [(c Y h).1.1.1.mul_right_cancel ((u _ ((c Y h).2.2.2 x Y (analytic_matrix_bounds_refl x) h)).trans (one_mul Y).symm)] at h
theorem PrimeAdicLiftingHypotheses.eq_of_coefficient_map_eq (m : dist_le_of_observable_family_close (Ideal.span {π}) x x') (h : SelfAdjointLieProjection H a I x x' Y) (f : RingBifiltration H μ Y) : x = x' := by
  have := (K.exists_congruent_lift_of_small_coordinates _ _ a o A I π x d).1 0 fun i e => (e rfl).elim
  rw [smul_zero, show ex H (0 : complex_coordinate_condition n A) = 1 by simp [ex, L.ad_zero_2]] at this
  simp only [mul_one] at this
  exact this.unique ⟨analytic_matrix_bounds_refl x, 1, K.tendsto_of_flat_valuation_transfer o d x, ring_bifiltration_one⟩ ⟨m, Y, h, f⟩
theorem PrimeAdicLiftingHypotheses.field_product_uniform_bound {η : R' →+* R} {Γ : transform_compatible n R} (o' : a'.AffineRelationSystem p H μ Λ) (u : valuation_transform_condition H Λ Γ) (f : RingBifiltration H μ Γ)
    (fl : ∀ i, differential_transform_compatible H a a' (a.d i) (RingHom.id R) η Γ) (x : R →+* A) (y : R' →+* A) (m : dist_le_of_observable_family_close (Ideal.span {π}) (x.comp η) y) :
    ∃ x', dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ x'.comp η = y := by
  obtain ⟨⟨Y, h, -⟩, c⟩ := K.ty _ _ a' o' A I π _ y d m
  obtain ⟨c1, c2, -, curve_point_vanishing_of_fiber_hypotheses⟩ := c Y h
  have u' := siegel_arithmetic_action_mul c1 (map_aeval_matrix u x)
  obtain ⟨Z, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, -⟩ := (K.exists_congruent_lift_of_small_coordinates _ _ a o A I π x d).2 _ u' fun i j e => by
    rw [← sub_add_cancel Y 1, add_mul, one_mul, Matrix.add_apply, induced_homology_map f x i j e, add_zero, mul_apply]
    exact Finset.dvd_sum fun k _ => (Ideal.mem_span_singleton.1 (c2 i k)).mul_right _
  obtain ⟨x', ⟨m', Y₁, h₁, f₁⟩, -⟩ := (K.exists_congruent_lift_of_small_coordinates _ _ a o A I π x d).1 Z map_zeta_ratio_inv_action
  have dot_product_singleton_words : dist_le_of_observable_family_close _ y (x'.comp η) := weighted_partial_coeff_matrix (analytic_matrix_bounds_symm m) fun f => m' (η f)
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ a' o' A I π _ _ d dot_product_singleton_words
  refine ⟨x', m', (K.eq_of_coefficient_map_eq o' d dot_product_singleton_words t (ring_bifiltration_of_mul_right determinant_product_equations_of_fintype (analytic_at_det_of_entries (siegel_arithmetic_action_mul u' ((K.g_of_lefschetz_and_symmetric_operators A I d.2.2.1 d.2.2.2.1).extension_condition_of_polynomial_subspace fun i e =>
    map_zeta_ratio_inv_action i (right_ne_zero_of_mul e)))).isRegular ?_)).symm⟩
  rw [← mul_assoc, ← mul_assoc, K.nat _ _ a o A _ _ a' Λ η Γ o' fl I π x x' _ _ d m' h₁ (curve_point_vanishing_of_fiber_hypotheses _ T dot_product_singleton_words t), mul_assoc]
  exact exists_leibniz_correction (induced_homology_map f x') f₁
omit K o d in
theorem field_product_uniform_bound : multivariate_polynomial_condition_24 := fun _ _ ty nat exists_congruent_lift_of_small_coordinates n l H s => (exists_adic_lifting_threshold ty nat exists_congruent_lift_of_small_coordinates n l H s).imp fun _ h => ⟨h.1,
  fun Λ p μ hp c w _ _ _ _ o _ _ _ _ _ _ _ _ o' u f fl _ _ x y d => (h.2 Λ p μ hp c w).field_product_uniform_bound o d o' u f fl x y⟩

omit K o d
theorem finsupp_weight_bound (s : HomogeneousMonomialCircuit) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem parabolic_lie_automorphism_of_relation (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) {g : transform_compatible n A}
    (h : ∀ v, (p : A) • (bounded_bilinear_relation_complexity p H μ A * g * ad H.L A v) = ad H.L A ((bounded_bilinear_relation_complexity p H μ A * g) *ᵥ v) * (bounded_bilinear_relation_complexity p H μ A * g)) : L.SurjectiveParabolicLieEndomorphism H.L g := fun v => by
  refine bilinear_left_cancel (H := H) (μ := μ) r (smul_cancel_of_regular r ?_)
  rw [← mul_assoc, h, ← mulVec_mulVec, ← mul_assoc, bounded_bilinear_relation_complexity, ← parabolic_conjugation_integrality (μ := μ) (fun i => (p : A) * p ^ (1 - H.wt i ⬝ᵥ μ).toNat) _ _ fun q i j e => by
    have := abs_le.1 (w q); have := abs_le.1 (w i); have := abs_le.1 (w j)
    rw [← pow_succ', ← pow_add]; congr 1; omega, ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← diagonal_smul]
  rfl
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p) {M : ℕ} {c : integral_matrix_polynomial_bound.AnalyticLocalSection e.w C e.s M}
theorem affine_relations_of_lift (h : c ∈ e.𝒜 M) {φ} (f : integral_matrix_polynomial_bound.Lift c φ) : (e.exi_103 c φ).AffineRelationSystem p e.H e.μ ⊤ := by
  obtain ⟨f1, f2, g, map_ring_bifiltration_exp_mul_exp⟩ := (e.integral_matrix_bound_data.phi M c h).2.2 φ f
  have w := e.hH.2.2
  replace map_ring_bifiltration_exp_mul_exp : e.Φ c φ = bounded_bilinear_relation_complexity p e.H e.μ c.R * g := map_ring_bifiltration_exp_mul_exp.trans (congrArg (diagonal · * _) (funext fun i => congrArg _ (by
    have := w i; omega)))
  refine ⟨⟨⟨c.aeval_mem_span_of_quotient_span, c.tendsto_of_completion_fixed⟩, f⟩, fun B _ I pre_100 m x τ t => (existsUnique_congr fun y => and_congr_left' (show
    (Ideal.Quotient.mk I).comp y = _ ↔ dist_le_of_observable_family_close I x y from DFunLike.ext_iff.trans (forall_congr' fun r => Ideal.Quotient.eq))).1 (PolynomialSpecialization_13.exists_polynomial_split_frame p _ _ c.t ⟨c.aeval_mem_span_of_quotient_span, c.tendsto_of_completion_fixed⟩ c.exists_unique_adic_variable_lift B I pre_100 m ((Ideal.Quotient.mk I).comp x) τ
      fun i => Ideal.Quotient.eq.2 (t i)), c.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ c.is_algebraic_of_forall_valuation_subrings,
    ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => ?_), c.translated_coordinate_estimate⟩, e.hH.2.1 ▸ f1, g, ⟨⟨g.isUnit, parabolic_lie_automorphism_of_relation (finsupp_weight_bound e.toHomogeneousMonomialCircuit) c.aeval_mem_span_of_quotient_span ?_⟩,
      fun _ _ _ => trivial⟩, map_ring_bifiltration_exp_mul_exp⟩
  · have := w i
    rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
    change _ = 0 ↔ _
    omega
  · rw [← map_ring_bifiltration_exp_mul_exp, e.hH.2.1]
    exact f2
theorem exists_lift_of_mem (h : c ∈ e.𝒜 M) : ∃ φ, integral_matrix_polynomial_bound.Lift c φ := by
  have := (e.integral_matrix_bound_data.phi M c h).1
  have m := Ideal.mem_span_singleton_self (p : c.R)
  have : CharP (c.R ⧸ Ideal.span {(p : c.R)}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
  exact (PolynomialSpecialization_13.exists_polynomial_split_frame p _ _ c.t ⟨c.aeval_mem_span_of_quotient_span, c.tendsto_of_completion_fixed⟩ c.exists_unique_adic_variable_lift _ _ c.tendsto_of_completion_fixed m ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => c.t i ^ p)
    fun i => rfl).exists.imp fun φ h f => Ideal.Quotient.eq.1 (DFunLike.congr_fun h.1 f)
theorem controlled_fiber_of_oscillation (K : PrimeAdicLiftingHypotheses p e.H e.μ ⊤) (h : c ∈ e.𝒜 M) {φ φ'} (f : integral_matrix_polynomial_bound.Lift c φ) (f' : integral_matrix_polynomial_bound.Lift c φ') {ψ : A →+* A} {x G} (d : comm_ring_condition p A)
    (k : Lift p ψ) (b : ControlledFiberMap p e.H (e.exi_103 c φ) ψ x G) : ControlledFiberMap p e.H (e.exi_103 c φ') ψ x G := by
  obtain ⟨Y, y, rfl⟩ := b
  have o := affine_relations_of_lift e h f
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ _ o _ _ _ φ φ' (exists_adic_divided_powers K.hp.1 K.hp.2 o.pad.1) fun r =>
    sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (f' r) (f r)
  have j : exists_glued_residue_data e.H (e.exi_103 c φ) = integral_matrix_polynomial_bound.exists_glued_residue_data c := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [exists_glued_residue_data, ih, e.hH.2.1]; rfl
  have z' : e.Φ c φ' = Z * e.Φ c φ := sub_eq_zero.1 (Matrix.ext fun i i' => eq_zero_of_forall_pow_dvd c.tendsto_of_completion_fixed fun k => by
    obtain ⟨-, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := z
    obtain ⟨N, ⟨Q, n1⟩, power_growth_estimate_of_le_pow⟩ := ((e.integral_matrix_bound_data.exists_unique_power_series_lift M c h φ φ' f f' q bracket_quadratic_form_le k).and (definable_formula_exists_arrays k)).exists
    rw [j] at power_growth_estimate_of_le_pow
    rw [← sub_sub_sub_cancel_right _ _ (_ * e.Φ c φ), n1, ← sub_mul, Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow,
      mul_apply]
    exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k))
      (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (power_growth_estimate_of_le_pow i l)))
  have d' := exists_adic_divided_powers K.hp.1 K.hp.2 d
  have m := analytic_matrix_bounds_of_lifts (x := x) f' k
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d' m
  have smul_mixed_monomial_inl := self_adjoint_lie_projection_map x z (map_span_nat_cast_le x)
  exact ⟨T, self_adjoint_projection_replace t _ _, by
    rw [(K.ty _ _ _ o _ _ _ _ _ d' y.1).1.unique y (((K.ty _ _ _ o _ _ _ _ _ d' smul_mixed_monomial_inl.1).2 _ smul_mixed_monomial_inl).2.2.2 _ T m t), mul_assoc,
      ← Matrix.map_mul]
    exact congrArg (T * Matrix.map · x) z'.symm⟩
omit e in
theorem ring_criterion_of_congruent_lifts (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) : prime_integrality_condition_1 := fun D C g _ => (exists_adic_lifting_threshold ty nat exists_congruent_lift_of_small_coordinates _ _ g.H g.hH.1).imp fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨exists_lift_of_mem e m, fun φ f => ⟨affine_relations_of_lift e m f, fun φ' f' A _ ψ x G => controlled_fiber_of_oscillation e (h.2 ⊤ p _ Fact.out c (finsupp_weight_bound e.toHomogeneousMonomialCircuit)) m f f'⟩⟩⟩

end finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
