import P.IntegralFieldRealizationNormOfCoords_M33291
import P.CoordinateMapMulVec_M48485
import P.ConjugateProjectorIntertwining_M42012
import P.TranscendenceBasisSpecializationStep_M12206
import P.AevalPreservesCongruence_M95820

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.admissible_weight
open finite_scale_index.fib_100 hiding k
open Matrix finite_scale_index.L finite_scale_index.fib_100.int_102 finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open finite_scale_index.integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials filtered_action_condition)
open finite_scale_index.fib_100.descends_to_subfield (ratio_eq_of_homogeneous_elimination_1)
variable {D D' E : IsHypersurfacePresentation} {α : InvolutionPreservingRepresentation D'.n D.n ℚ} {β : InvolutionPreservingRepresentation D.n D'.n ℚ} {d M N Q p : ℕ} {y y' : complex_coordinate_condition D.n ℝ} {γ : matrix_transformation_group D.n}

theorem action_iff_mul_action (β : InvolutionPreservingRepresentation E.n D'.n ℚ) (α : InvolutionPreservingRepresentation D'.n D.n ℚ) (y : complex_coordinate_condition D.n ℝ) : trdeg_of_independent_coordinate_polynomials (β * α) y = trdeg_of_independent_coordinate_polynomials β (trdeg_of_independent_coordinate_polynomials α y) :=
  (congrArg (· *ᵥ y) (matrix_transform_mul_1 β α)).trans (mulVec_mulVec _ _ _).symm
theorem trace_one_ne_zero_of_finite_extension (y : complex_coordinate_condition D.n ℝ) : trdeg_of_independent_coordinate_polynomials (D' := D) 1 y = y := (congrArg (· *ᵥ y) trace_ratio_one).trans (one_mulVec y)
theorem matrix_action_eq_arithmetic_action (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : trdeg_of_independent_coordinate_polynomials (D' := D) (pairing_condition_of_abs_det_le γ.1) y = arithmeticAction_1 γ y := congrFun (local_approximation_bound.action_matrix_mul_vec γ) y
theorem homogenize_mul_2 {β : InvolutionPreservingRepresentation E.n D'.n ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨height_prod_le_add h.1 h'.1, fun y m => (action_iff_mul_action β α y).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem projection_denominator_iff {m n : ℕ} {A : InvolutionPreservingRepresentation m n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B, pairing_condition_of_abs_det_le B = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => by rw [show d * A i j = B i j from (congrFun₂ e i j).symm, Rat.den_intCast]⟩
theorem denominator_dvd_support_gap {x : ℚ} (h : (d * x).den = 1) (c : d ∣ N) : (N * x).den = 1 := by
  obtain ⟨c, rfl⟩ := c
  rw [Nat.cast_mul, mul_right_comm, ← Rat.coe_int_num_of_den_eq_one h, ← Int.cast_natCast c, ← Int.cast_mul, Rat.den_intCast]
theorem weighted_pullback_of_dvd (h : WeightedPullbackData D D' d α) (p : 0 < N) (c : d ∣ N) : WeightedPullbackData D D' N α :=
  ⟨p, h.2.1, h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨a, b, e, fun i j => ⟨denominator_dvd_support_gap (f i j).1 c, denominator_dvd_support_gap (f i j).2 c⟩⟩⟩
theorem exists_weighted_pullback_of_iso (h : D.Hom D' α) (h' : D'.Hom D β) (a : β * α = 1) (b : α * β = 1) : ∃ d, WeightedPullbackData D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := exists_common_positive_denominator α βᵀ
  ⟨d, p, h, β, h', a, b, fun i j => ⟨projection_denominator_iff.2 ⟨A, e⟩ i j, projection_denominator_iff.2 ⟨B, e'⟩ i j⟩⟩
theorem exists_inverse_pullback (h : WeightedPullbackData D D' d α) : ∃ β, WeightedPullbackData D' D d β ∧ β * α = 1 ∧ α * β = 1 :=
  h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨⟨h.1, a, α, h.2.1, e, b, fun i j => (f j i).symm⟩, b, e⟩
theorem cartier_of_prime_power_pullback (h : WeightedPullbackData D D' d α) : ∃ A, pairing_condition_of_abs_det_le A = (d : ℚ) • α := projection_denominator_iff.1 fun i j => (h.2.2.choose_spec.2.2.2 i j).1
theorem weighted_pullback_comp {β : InvolutionPreservingRepresentation E.n D'.n ℚ} (h : WeightedPullbackData D D' d α) (h' : WeightedPullbackData D' E N β) : ∃ d, WeightedPullbackData D E d (β * α) :=
  let ⟨α', a, b, c⟩ := exists_inverse_pullback h; let ⟨β', a', b', c'⟩ := exists_inverse_pullback h'
  exists_weighted_pullback_of_iso (homogenize_mul_2 h.2.1 h'.2.1) (homogenize_mul_2 a'.2.1 a.2.1) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', b', Matrix.one_mul, b])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc α, c, Matrix.one_mul, c'])
theorem ordered_family_iso_of_weighted_pullback (h : WeightedPullbackData D D' d α) : D.OrderedFamilyIso D' α := by
  obtain ⟨β, -, a, b⟩ := exists_inverse_pullback h
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [a, rank_one, Fintype.card_fin] at e
  rw [b, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.2.1⟩
theorem exists_weighted_pullback_of_ordered_iso (h : D.OrderedFamilyIso D' α) : ∃ d, WeightedPullbackData D D' d α := by
  obtain ⟨β, a, b⟩ := exists_inverse_with_denominator_1 h.1 h.2.1
  refine exists_weighted_pullback_of_iso h.2.2 ⟨matrix_condition_inverse_2 h.2.2.1 a b, fun y m => ?_⟩ b a
  obtain ⟨x, k, rfl⟩ := (bijective_mul_vec_and_image_cover h).2 m
  exact ((action_iff_mul_action β α x).symm.trans (by rw [b, trace_one_ne_zero_of_finite_extension])).symm.subst (motive := (· ∈ D.X)) k
theorem rational_matrix_int_smul_1 {n : ℕ} (c : ℤ) (A : transform_compatible n ℤ) : pairing_condition_of_abs_det_le (c • A) = (c : ℚ) • pairing_condition_of_abs_det_le A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem determinant_bound_add {n : ℕ} (A B : transform_compatible n ℤ) : pairing_condition_of_abs_det_le (A + B) = pairing_condition_of_abs_det_le A + pairing_condition_of_abs_det_le B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem rational_matrix_one {n : ℕ} : pairing_condition_of_abs_det_le (1 : transform_compatible n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem product_eq_denominator_sq_smul_one {A : InvolutionPreservingRepresentation D'.n D.n ℤ} {B : InvolutionPreservingRepresentation D.n D'.n ℤ} (a : pairing_condition_of_abs_det_le A = (d : ℚ) • α) (b : pairing_condition_of_abs_det_le B = (d : ℚ) • β) (e : α * β = 1) :
    A * B = ((d ^ 2 : ℕ) : ℤ) • (1 : transform_compatible D'.n ℤ) := representation_ext (by
  rw [coordinate_map_mul_vec, a, b, Matrix.smul_mul, Matrix.mul_smul, e, rational_matrix_int_smul_1, rational_matrix_one, smul_smul, Int.cast_natCast, pow_two, Nat.cast_mul])
theorem exists_entry_sub_one_eq_mul (h : γ ∈ D.norm_kronecker_eq_mul M) : ConjugatePeriodLattice M γ.1 1 := (((canonical_heights D M).1 γ).1 h).2
theorem determinant_fiber_bound_1 (h : γ ∈ D.norm_kronecker_eq_mul N) (c : ConjugatePeriodLattice M γ.1 1) : γ ∈ D.norm_kronecker_eq_mul M := Subgroup.subset_closure ⟨(((canonical_heights D N).1 γ).1 h).1, c⟩
theorem exists_weighted_pullback_2 (h : γ ∈ D.norm_kronecker_eq_mul M) : ∃ d, WeightedPullbackData D D d (pairing_condition_of_abs_det_le γ.1) := exists_weighted_pullback_of_ordered_iso ((canonical_heights D M).2 γ (((canonical_heights D M).1 γ).1 h).1)
theorem exists_witness_of_equiv_pullbacks {B : transform_compatible D.n ℤ} (h : D.OrderedFamilyIso D (pairing_condition_of_abs_det_le B)) (c : ConjugatePeriodLattice M B 1) : ∃ γ ∈ D.norm_kronecker_eq_mul M, γ.1 = B := by
  obtain ⟨β, a, -⟩ := exists_inverse_with_denominator_1 h.1 rfl
  have k := congrArg det (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration h.2.2.1 a)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem), ← Int.cast_det, ← Int.cast_mul] at k
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 (.of_mul_eq_one _ (Int.cast_eq_one.1 k))
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => representation_ext ?_, ?_⟩, c⟩, rfl⟩
  · rw [coordinate_map_mul_vec, coordinate_map_mul_vec, map_ad_int_rat, map_ad_int_rat, int_mul_vec_cast_rat]; exact h.2.2.1 _
  · rw [← local_approximation_bound.action_matrix_mul_vec]; exact (commute_local_parameter_pow D D _ h).1
theorem period_lattice_conjugate {n : ℕ} {A B U : transform_compatible n ℤ} (e : A * B = 1) (c : ConjugatePeriodLattice M U 1) : ConjugatePeriodLattice M (A * (U * B)) 1 := by
  simpa [e] using conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := A)) (conjugate_period_lattice_mul c (conjugate_period_lattice_refl (A := B)))
theorem conjugate_period_lattice_pow {n : ℕ} {A : transform_compatible n ℤ} (c : ConjugatePeriodLattice M A 1) (e : ℕ) : ConjugatePeriodLattice M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact conjugate_period_lattice_refl
  | succ e a => simpa [pow_succ] using conjugate_period_lattice_mul a c
theorem period_lattice_of_mul_left {n : ℕ} {A B : transform_compatible n ℤ} (a : ConjugatePeriodLattice M A 1) (c : ConjugatePeriodLattice M (A * B) 1) : ConjugatePeriodLattice M B 1 := by
  simpa using conjugate_period_lattice_trans (is_symm_congr (conjugate_period_lattice_mul a (conjugate_period_lattice_refl (A := B)))) c
theorem dependent_mul {n : ℕ} (a : M ∈ filtered_action_condition n p) (b : N ∈ filtered_action_condition n p) : M * N ∈ filtered_action_condition n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem is_dependent_over_set_pow {n : ℕ} (a : M ∈ filtered_action_condition n p) (j : ℕ) : M ^ j ∈ filtered_action_condition n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem eventually_mem_of_pos (n : ℕ) (h : 0 < Q) : eventual_valuation_property fun p _ => Q ∈ filtered_action_condition n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem valuation_pow_degree_le_of_total_degree_le {n : ℕ} (hp : p.Prime) (a : M ∈ filtered_action_condition n p) {A B : transform_compatible n ℤ} (c : ConjugatePeriodLattice M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ ConjugatePeriodLattice M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) c)
    have c' := local_conjugacy_of_period_lattice.1 (conjugate_period_lattice_of_dvd_1 (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have spe_100 : ConjugatePeriodLattice l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := local_conjugacy_of_period_lattice.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => conjugate_period_lattice_pow (conjugate_period_lattice_of_dvd_1 q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : transform_compatible n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact conjugate_period_lattice_pow spe_100 e i j)
        (by rw [pow_mul]; exact conjugate_period_lattice_pow e2 _ i j)
theorem dvd_of_common_eval_zero {x : ℤ} (d : ℕ) : 0 < d → (M : ℤ) ^ (d + 1) ∣ d * x → (M : ℤ) ∣ x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p h
    by_cases c : M.Coprime d
    · exact (Nat.isCoprime_iff_coprime.2 c).dvd_of_dvd_mul_left ((dvd_pow_self _ d.succ_ne_zero).trans h)
    obtain ⟨l, lp, a, e, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.1 c
    have e0 := Nat.pos_of_mul_pos_left p
    have lt : e < l * e := (Nat.lt_mul_iff_one_lt_left e0).2 lp.one_lt
    refine ih e lt e0 ((pow_dvd_pow _ lt).trans ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 lp.ne_zero)).1 ?_))
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (pow_succ' (M : ℤ) _ ▸ mul_dvd_mul_right (Int.natCast_dvd_natCast.2 a) _).trans h

variable {C : D.LevelIndexedCoordinateFamily} {C' : D'.LevelIndexedCoordinateFamily} {σ : ℂ ≃+* ℂ} {u u' : ℕ → transform_compatible D.n ℤ}
theorem cyclotomic_exponents_compatible (m : C.GaloisLevelCompatibility σ y y' u) : representation_sequence_condition u := (C.wf _ _ _ _ m).2.2.2.1
theorem pullback_matrix_congruence {n : ℕ} {u : ℕ → transform_compatible n ℤ} (c : representation_sequence_condition u) (p : 0 < N) (d : M ∣ N) : ConjugatePeriodLattice M (u M) 1 ↔ ConjugatePeriodLattice M (u N) 1 :=
  ⟨conjugate_period_lattice_trans (is_symm_congr (c M N p d)), conjugate_period_lattice_trans (c M N p d)⟩
theorem galois_level_compatibility_left_mul (m : C.GaloisLevelCompatibility σ y y' u) (h : γ ∈ D.norm_kronecker_eq_mul 3) : C.GaloisLevelCompatibility σ y (arithmeticAction_1 γ y') fun N => γ.1 * u N := ((local_matrix_mul_vec_mem D (graded_matrix_ring C) σ y y' u m).2.2.1 γ h).1
theorem exists_action_and_conjugate_lattices {z : complex_coordinate_condition D.n ℝ} (m : C.GaloisLevelCompatibility σ y y' u) (m' : C.GaloisLevelCompatibility σ y z u') :
    ∃ β ∈ D.norm_kronecker_eq_mul 3, z = arithmeticAction_1 β y' ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u' N) (β.1 * u N) := by
  simpa using (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ y y' u m).2.1 1 (one_mem _) z u' ((local_approximation_bound.one_matrix_action y).symm ▸ m')
theorem conjugate_period_lattice_of_compatible_1 (f : residue_condition_at_prime) (m : C.GaloisLevelCompatibility σ y y' u) (m' : C.GaloisLevelCompatibility σ y y' u') (p : 0 < N) : ConjugatePeriodLattice N (u' N) (u N) := by
  obtain ⟨β, a, b, c⟩ := exists_action_and_conjugate_lattices m m'
  simpa [f D β a _ (C.wf _ _ _ _ m).2.1 b.symm] using c N p
theorem galois_theta_div (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.GaloisLevelCompatibility σ y y' u) (c : ConjugatePeriodLattice M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (ratio_eq_of_homogeneous_elimination_1 ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem exists_conjugate_period_lattice_2 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.GaloisLevelCompatibility σ y y u ∧ ConjugatePeriodLattice M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (galois_theta_div p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using galois_level_compatibility_left_mul m (generated_le_of_subset d a), by simpa using conjugate_period_lattice_mul (exists_entry_sub_one_eq_mul a) c⟩
theorem is_algebraic_of_mul_le_span_pow (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) {x : ℂ} {S : Set ℂ} (c : S.Countable) (h : ∀ σ : ℂ ≃+* ℂ, (∀ a, IsAlgebraic ℚ a → σ a = a) → σ x ∈ S) :
    IsAlgebraic ℚ x := IsAlgebraic.restrictScalars ℚ (show IsAlgebraic Alg_100 x from (weighted_projectors_mul_inverse SiegelGeometry.F.Alg_100 ((Algebraic.countable ℚ ℂ).mono fun _ a =>
  mem_algebraicClosure_iff.1 a).to_subtype).2.1 x (c.mono fun _ ⟨σ, s, e⟩ => e ▸ h σ fun a k => s a (mem_algebraicClosure_iff.2 k)))
theorem theta_ratio_is_algebraic (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (p : 0 < M) (d : 3 ∣ M) (h : NaturalScalarFamilyCondition C y) (i j) : IsAlgebraic ℚ (C.θ M y i / C.θ M y j) :=
  haveI : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
  is_algebraic_of_mul_le_span_pow weighted_projectors_mul_inverse (Set.countable_range fun γ : matrix_transformation_group D.n => C.θ M (arithmeticAction_1 γ y) i / C.θ M (arithmeticAction_1 γ y) j) fun σ s => by
    obtain ⟨u, m, -⟩ := exists_conjugate_period_lattice_2 three_pos dvd_rfl (s _ (C.base 3 three_pos dvd_rfl).2) h.1 fun i j => s _ (h.2 i j)
    obtain ⟨y', v, m', c⟩ := (C.ex M σ p d (s _ (C.base M p d).2)).1 y h.1
    obtain ⟨β, -, rfl, -⟩ := exists_action_and_conjugate_lattices m m'
    exact ⟨β, (galois_theta_div p d (s _ (C.base M p d).2) m' c i j).symm⟩

theorem aeval_preserves_congruence (fn : galois_level_hom_compatibility) {α₁ : InvolutionPreservingRepresentation D'.n D.n ℚ} {u₀ : ℕ → transform_compatible D.n ℤ} {v v₀ v₁ : ℕ → transform_compatible D'.n ℤ} {z : complex_coordinate_condition D'.n ℝ} (h : WeightedPullbackData D D' d α)
    (h₁ : WeightedPullbackData D D' N α₁) (p : 0 < M) (t : 3 ∣ M) (c₀ : representation_sequence_condition u₀) (c₁ : representation_sequence_condition v₁) (i : rational_matrix_bound_base v₀ * rational_matrix_bound_base v₁ = 1) (l : rational_matrix_bound_base v₀ * map_mod_principal α = map_mod_principal α₁ * rational_matrix_bound_base u₀)
    (m : C.GaloisLevelCompatibility σ y y' u) (m' : C'.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) z v) (a : ConjugatePeriodLattice (M * d ^ 2) (u (M * d ^ 2)) (u₀ (M * d ^ 2))) (b : ConjugatePeriodLattice M (v M * v₁ M) 1) :
    ∃ w, C'.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials α₁ y') w ∧ ScaledFiltrationCompatibility u w α α₁ ∧ ConjugatePeriodLattice M (w M) (v M) := by
  obtain ⟨β, hb, li, rfl⟩ := fn D D' C C' σ α y y' z u v h.2.1 m m'
  obtain ⟨u', w, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u m).1
  obtain ⟨v', w', -⟩ := (local_matrix_mul_vec_mem D' (graded_matrix_ring C') σ _ _ v m').1
  obtain ⟨α', k, -, mul_106⟩ := exists_inverse_pullback h
  obtain ⟨β₁, j, derivation_coordinate_eq_sum, -⟩ := exists_inverse_pullback h₁
  obtain ⟨A, eA⟩ := cartier_of_prime_power_pullback h
  obtain ⟨B, eB⟩ := cartier_of_prime_power_pullback k
  obtain ⟨_, hc⟩ := weighted_pullback_comp j (exists_weighted_pullback_of_ordered_iso ⟨((conjugate_witt_matrix_relation D D' u u' v v' α w w').1 β li).1.trans (ordered_family_iso_of_weighted_pullback h).1, (ordered_family_iso_of_weighted_pullback h).2.1, hb⟩).choose_spec
  rw [scaled_compatibility_iff_intertwines w.c w'.c] at li
  have q := Nat.mul_pos p (pow_pos h.1 2)
  have co := (w'.c.mul (((representation_sequence_condition.const A).mul (w.symm.c.mul c₀)).mul (.const B))).mul c₁
  have e1 : map_mod_principal β = rational_matrix_bound_base v * (map_mod_principal α * rational_matrix_bound_base u') := by rw [← Matrix.mul_assoc, li, Matrix.mul_assoc, w.i, Matrix.mul_one]
  have e2 : map_mod_principal β₁ = rational_matrix_bound_base u₀ * (map_mod_principal α' * rational_matrix_bound_base v₁) := by
    rw [← Matrix.one_mul (rational_matrix_bound_base u₀), ← map_rat_matrix_one, ← derivation_coordinate_eq_sum, map_mod_principal_mul, Matrix.mul_assoc (map_mod_principal β₁), ← l, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (map_mod_principal α), ← map_mod_principal_mul, mul_106, map_rat_matrix_one, Matrix.one_mul, i, Matrix.mul_one]
  have spe_100 : rational_matrix_bound_base (fun N => v N * (A * (u' N * u₀ N) * B) * v₁ N) = map_mod_principal (((d ^ 2 : ℕ) : ℚ) • (β * β₁)) := by
    simp only [surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, eA, eB, map_smul, map_mod_principal_mul, e1, e2, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two,
      Nat.cast_mul]
  obtain ⟨G, h_loc_16674⟩ := exists_integral_matrix_lift co spe_100
  have norm_bound_operator_action : A * (1 : transform_compatible D.n ℤ) * B = ((d ^ 2 : ℕ) : ℤ) • (1 : transform_compatible D'.n ℤ) := by rw [Matrix.mul_one, product_eq_denominator_sq_smul_one eA eB mul_106]
  have g := conjugate_period_lattice_trans (is_symm_congr ((conjugate_period_lattice_iff_local co (.const G)).2 (by rw [spe_100, h_loc_16674, parabolic_lie_automorphism_transform]) _ q)) (conjugate_period_lattice_mul (conjugate_period_lattice_mul conjugate_period_lattice_refl (conjugate_period_lattice_mul (conjugate_period_lattice_mul conjugate_period_lattice_refl
    (conjugate_period_lattice_trans (conjugate_period_lattice_mul conjugate_period_lattice_refl (is_symm_congr a)) (w.inv _ q).1)) conjugate_period_lattice_refl)) conjugate_period_lattice_refl)
  rw [norm_bound_operator_action, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at g
  choose Z int_109 using g
  have finite_prime_condition_of_max_valuation_diff : pairing_condition_of_abs_det_le (v (M * d ^ 2) * v₁ (M * d ^ 2) + (M : ℤ) • of Z) = β * β₁ := (analytic_growth_of_local_bounds (pow_pos h.1 2)).1 (by
    rw [h_loc_16674]; ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (int_109 i j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.add_apply, of_apply] at this ⊢
    push_cast at this ⊢; linear_combination -this)
  obtain ⟨γ, g1, g2⟩ := exists_witness_of_equiv_pullbacks (M := M) (finite_prime_condition_of_max_valuation_diff ▸ ordered_family_iso_of_weighted_pullback hc) (conjugate_period_lattice_trans (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl)
    (conjugate_period_lattice_trans (is_symm_congr ((w'.c.mul c₁) M _ q (Dvd.intro _ rfl))) b))
  have integral_polynomial_hypothesis_of_aux_conditions : pairing_condition_of_abs_det_le γ⁻¹.1 * β = α₁ := by
    rw [← Matrix.mul_one β, ← derivation_coordinate_eq_sum, ← Matrix.mul_assoc β, ← finite_prime_condition_of_max_valuation_diff, ← g2, ← Matrix.mul_assoc, (lift_mul_inv_and_inv_mul γ).2, Matrix.one_mul]
  have n := galois_level_compatibility_left_mul m' (inv_mem (generated_le_of_subset t g1))
  rw [← matrix_action_eq_arithmetic_action] at n
  refine ⟨_, (integral_polynomial_hypothesis_of_aux_conditions ▸ action_iff_mul_action _ β y' :).symm ▸ n, (scaled_compatibility_iff_intertwines w.c (cyclotomic_exponents_compatible n)).2 ?_, by simpa using conjugate_period_lattice_mul (exists_entry_sub_one_eq_mul (inv_mem g1)) conjugate_period_lattice_refl⟩
  rw [surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, Matrix.mul_assoc, li, ← Matrix.mul_assoc, ← map_mod_principal_mul, integral_polynomial_hypothesis_of_aux_conditions]
theorem move (fn : galois_level_hom_compatibility) : valuation_subring_extension_condition := by
  intro D D' C C' σ d α y y' u h z m c
  obtain ⟨_, v, m', c'⟩ := (C'.ex 3 σ three_pos dvd_rfl z).1 _ (h.2.1.2 y (C.wf _ _ _ _ m).1)
  obtain ⟨w, a, l, -⟩ := aeval_preserves_congruence fn (v₀ := fun _ => 1) h h three_pos dvd_rfl (.const 1) (.const 1) (by simp [assemble_one_eq_one]) (by simp [assemble_one_eq_one]) m m' c
    (by simpa using c')
  refine ⟨w, a, l, fun Q q k j => ?_⟩
  obtain ⟨β, b, -, blm_100⟩ := exists_inverse_pullback h
  obtain ⟨A, eA⟩ := cartier_of_prime_power_pullback h
  obtain ⟨B, eB⟩ := cartier_of_prime_power_pullback b
  rw [scaled_compatibility_iff_intertwines (cyclotomic_exponents_compatible m) (cyclotomic_exponents_compatible a)] at l
  have t := pow_pos q (j * (d ^ 2 + 1))
  have e := conjugate_period_lattice_trans ((lattice_congruence_iff_reduction_eq (cyclotomic_exponents_compatible m) (cyclotomic_exponents_compatible a)).2 (by rw [eA, map_smul, Matrix.mul_smul, Matrix.smul_mul, l]) _ t) (conjugate_period_lattice_mul conjugate_period_lattice_refl (k _))
  refine (pullback_matrix_congruence (cyclotomic_exponents_compatible a) t (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))).2 fun r s => dvd_of_common_eval_zero _ (pow_pos h.1 2) ?_
  have := conjugate_period_lattice_mul e (conjugate_period_lattice_refl (A := B)) r s
  rwa [Matrix.mul_one, Matrix.mul_assoc, ← sub_one_mul, product_eq_denominator_sq_smul_one eA eB blm_100,
    Matrix.mul_smul, Matrix.mul_one, Nat.cast_pow, pow_mul, ← Nat.cast_pow] at this

variable {V : ValuationSubring ℂ} {s : Finset ℂ}
theorem first_factor_comparison {s' : Finset ℂ} (l : s ⊆ s') (h : PeriodIsogenyData V C Q s y) : PeriodIsogenyData V C Q s' y := ⟨h.1, fun σ i k => h.2 σ i fun a m => k a (l m)⟩
theorem galois_compatibility_prime_tower (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (local_congruence_of_intertwining : valuation_subring_extension_condition) (h : WeightedPullbackData D D' d α) (q : 0 < Q) (z : C'.ζ 3 ∈ s) (n : PeriodIsogenyData V C Q s y)
    (k : ∀ σ u, (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → C.GaloisLevelCompatibility σ y y u → (∀ j, ConjugatePeriodLattice (Q ^ j) (u (Q ^ j)) 1) → ConjugatePeriodLattice (3 * d ^ 2) (u (3 * d ^ 2)) 1) :
    PeriodIsogenyData V C' Q s (trdeg_of_independent_coordinate_polynomials α y) := by
  have p := Nat.mul_pos three_pos (pow_pos h.1 2)
  have z' := (C'.base 3 three_pos dvd_rfl).2
  refine ⟨⟨h.2.1.2 y n.1.1, fun i j => is_algebraic_of_mul_le_span_pow weighted_projectors_mul_inverse (Set.countable_singleton (C'.θ 3 (trdeg_of_independent_coordinate_polynomials α y) i / C'.θ 3 (trdeg_of_independent_coordinate_polynomials α y) j)) fun σ f => ?_⟩, fun σ i f => ?_⟩
  · obtain ⟨u, m, c⟩ := exists_conjugate_period_lattice_2 p (Dvd.intro _ rfl) (f _ (C.base _ p (Dvd.intro _ rfl)).2) n.1.1 fun i j =>
      f _ (theta_ratio_is_algebraic weighted_projectors_mul_inverse p (Dvd.intro _ rfl) n.1 i j)
    obtain ⟨v, m', -⟩ := local_congruence_of_intertwining D D' C C' σ d α y y u h (f _ z') m c
    exact galois_theta_div three_pos dvd_rfl (f _ z') m' (C'.wf _ _ _ _ m').2.2.1 i j
  · obtain ⟨u, m, c⟩ := n.2 σ i f
    obtain ⟨v, m', -, e⟩ := local_congruence_of_intertwining D D' C C' σ d α y y u h (f _ z z') m (k σ u f m c)
    exact ⟨v, m', e Q q c⟩
open Classical in
def scale_separation_estimates_1 (C : D.LevelIndexedCoordinateFamily) (M : ℕ) (y : complex_coordinate_condition D.n ℝ) : Finset ℂ :=
  insert (C.ζ M) (Finset.univ.image fun a : _ × _ => C.θ M y a.1 / C.θ M y a.2)
theorem exists_galois_compatible_lattice (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (p : 0 < M) (d : 3 ∣ M) (h : NaturalScalarFamilyCondition C y) (f : ∀ a ∈ scale_separation_estimates_1 C M y, IsAlgebraic ℚ a → σ a = a) :
    ∃ u, C.GaloisLevelCompatibility σ y y u ∧ ConjugatePeriodLattice M (u M) 1 := by
  classical
  exact exists_conjugate_period_lattice_2 p d (f _ (by simp [scale_separation_estimates_1]) (C.base M p d).2) h.1 fun i j => f _ (by simp [scale_separation_estimates_1]) (theta_ratio_is_algebraic weighted_projectors_mul_inverse p d h i j)

end finite_scale_index.admissible_weight
