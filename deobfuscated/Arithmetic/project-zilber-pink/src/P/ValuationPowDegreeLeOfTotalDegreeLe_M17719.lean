import P.BoundedLatticePairs_M92253
import P.CoordinateMapMulVec_M48485
import P.ConjugateProjectorIntertwining_M42012
import P.TranscendenceBasisSpecializationStep_M12206
import P.AevalPreservesCongruence_M95820

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.Q
open Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.int_102 finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open finite_scale_index.integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials filtered_action_condition)
open finite_scale_index.fib_100.descends_to_subfield (ratio_eq_of_homogeneous_elimination_1)
variable {D D' E : IsHypersurfacePresentation} {α : InvolutionPreservingRepresentation D'.n D.n ℚ} {β : InvolutionPreservingRepresentation D.n D'.n ℚ} {d M N Q p : ℕ} {y y' : complex_coordinate_condition D.n ℝ} {γ : matrix_transformation_group D.n}

def residue_condition_at_prime : Prop := ∀ (D : IsHypersurfacePresentation), ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X, arithmeticAction_1 γ y = y → γ = 1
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
end finite_scale_index.ValuationLinearAlgebra.Q
