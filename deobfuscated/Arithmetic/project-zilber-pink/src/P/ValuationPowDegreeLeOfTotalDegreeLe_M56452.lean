import P.BoundedLatticePairs_M92253
import P.CurvePointVanishingOfFiberHypotheses_M69088
import P.ConjugateProjectorIntertwining_M42012
import P.AevalPreservesCongruence_M95820
import P.PeriodGrowthBounds_M84981

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition)
open fib_100 (local_conjugacy_of_period_lattice conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring local_matrix_mul_vec_mem)
open fib_100.descends_to_subfield (ratio_eq_of_homogeneous_elimination_1)
open RankedValueSpace.K (weighted_pullback_self_iff mul_inv_eq_one_of_weighted_pullback inv_mul_of_weighted_pullback exists_left_inverse_pullback mem_congruence_image_iff generated_le_of_subset exists_conjugate_of_deeper_level)
variable {D : IsHypersurfacePresentation} {n d M N Q p j : ℕ} {α β β' : transform_compatible D.n ℚ} {γ δ : matrix_transformation_group D.n} {y y' : complex_coordinate_condition D.n ℝ} {V : ValuationSubring ℂ} {v : PadicComplexValuation p}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem valuation_prime_mono (h : eventual_valuation_property P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : eventual_valuation_property Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem eventual_valuation_of_forall (k : ∀ p V, P p V) : eventual_valuation_property P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem valuation_property_and (h : eventual_valuation_property P) (k : eventual_valuation_property Q) : eventual_valuation_property fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem eventual_valuation_forall_1 {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, eventual_valuation_property (P i)) : eventual_valuation_property fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
end
theorem exists_adjoin_coeffs_of_valuation_cover (l : V.valuation p < 1) (c : d.Coprime p) : V.valuation d = 1 := by
  refine ((V.valuation_le_one_iff _).2 (natCast_mem V d)).eq_of_not_lt fun k => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 c
  have i : ∀ (a : ℤ) (x : ℂ), V.valuation x < 1 → V.valuation (a * x) < 1 := fun a x h => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (intCast_mem V a))).trans_lt h
  have := V.valuation.map_add_lt (i a _ k) (i b _ l)
  rw [show (a * d + b * p : ℂ) = 1 by exact_mod_cast e, map_one] at this
  exact lt_irrefl _ this
theorem normalized_relation_descent {u x : ℂ} (h : V.valuation u = 1) (a : u * x ∈ V) : x ∈ V := by
  rwa [← V.valuation_le_one_iff, map_mul, h, one_mul, V.valuation_le_one_iff] at a
theorem eventually_coprime_primes (h : 0 < d) : eventual_valuation_property fun p _ => d.Coprime p := ⟨d, h, fun _ a b _ _ => (a.coprime_iff_not_dvd.2 b).symm⟩
theorem algebraic_eventually_mem_valuation_ring {c : ℂ} (h : IsAlgebraic ℚ c) : eventual_valuation_property fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine valuation_prime_mono (eventually_coprime_primes (Int.natAbs_pos.2 d0)) fun p V _ l a => normalized_relation_descent (exists_adjoin_coeffs_of_valuation_cover l a) ?_
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i.smul d.sign).tower_top (A := V))
  rw [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, Int.cast_natCast] at e
  exact e ▸ w.2
theorem exists_entry_sub_one_eq_mul (h : γ ∈ D.norm_kronecker_eq_mul M) : ConjugatePeriodLattice M γ.1 1 := (mem_congruence_image_iff.1 h).2
theorem determinant_fiber_bound_1 (h : γ ∈ D.norm_kronecker_eq_mul N) (c : ConjugatePeriodLattice M γ.1 1) : γ ∈ D.norm_kronecker_eq_mul M := mem_congruence_image_iff.2 ⟨(mem_congruence_image_iff.1 h).1, c⟩
theorem conjugate_period_lattice_pow {n : ℕ} {A : transform_compatible n ℤ} (c : ConjugatePeriodLattice M A 1) (e : ℕ) : ConjugatePeriodLattice M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact conjugate_period_lattice_refl
  | succ e a => simpa [pow_succ] using conjugate_period_lattice_mul a c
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
section
variable {C : D.LevelIndexedCoordinateFamily} {σ : ℂ ≃+* ℂ} {u u' : ℕ → transform_compatible D.n ℤ}
theorem galois_level_compatibility_left_mul (m : C.GaloisLevelCompatibility σ y y' u) (h : γ ∈ D.norm_kronecker_eq_mul 3) : C.GaloisLevelCompatibility σ y (arithmeticAction_1 γ y') fun N => γ.1 * u N := ((local_matrix_mul_vec_mem D (graded_matrix_ring C) σ y y' u m).2.2.1 γ h).1
theorem exists_action_and_conjugate_lattices {z : complex_coordinate_condition D.n ℝ} (m : C.GaloisLevelCompatibility σ y y' u) (m' : C.GaloisLevelCompatibility σ y z u') :
    ∃ β ∈ D.norm_kronecker_eq_mul 3, z = arithmeticAction_1 β y' ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u' N) (β.1 * u N) := by
  simpa using (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ y y' u m).2.1 1 (one_mem _) z u' ((local_approximation_bound.one_matrix_action y).symm ▸ m')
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
end
theorem sub_one_annihilates_and_commutes_ad (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (c2 : F.card_common_zeros_le_of_not_dvd) : parametrization_local_field_condition := fun D C c M cm p d => by
  let S : Set ℂ := {C.ζ 3, C.ζ M} ∪ .range fun q : _ × _ => C.θ M c q.1 / C.θ M c q.2
  have := ((Set.toFinite _).union (Set.finite_range _) : S.Finite).to_subtype
  refine ⟨.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ h => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨q, rfl⟩)
    exacts [(C.base 3 three_pos dvd_rfl).2.isIntegral, (C.base M p d).2.isIntegral,
      (mem_algebraicClosure_iff.1 (fib_100.int_102.theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C p d cm _ _)).isIntegral]
  replace h := fun a m => h a (IntermediateField.subset_adjoin ℚ S m)
  obtain ⟨u, m, k⟩ := exists_conjugate_period_lattice_2 p d (h _ (.inl (.inr rfl))) cm.1 fun i j => h _ (.inr ⟨(i, j), rfl⟩)
  refine ⟨h _ (.inl (.inl rfl)), ⟨u, m⟩, fun u' m' => conjugate_period_lattice_trans ?_ k⟩
  obtain ⟨β, a, b, e⟩ := exists_action_and_conjugate_lattices m m'
  simpa [analytic_matrix_data.PolynomialMatrixReduction.exists_embedding_transcendental_image c2 a cm.1 b.symm] using e M p

def Isr_100 (V : ValuationSubring ℂ) (r : ℂ) : AddSubgroup ℂ where
  carrier := {z | ∃ w ∈ V, z = r * w}
  add_mem' := by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (mul_add _ _ _).symm⟩
  zero_mem' := ⟨0, zero_mem _, (mul_zero _).symm⟩
  neg_mem' := by rintro _ ⟨a, h, rfl⟩; exact ⟨_, neg_mem h, (mul_neg _ _).symm⟩
abbrev exists_ring_realization_of_stabilizer : transform_compatible n ℚ →+* transform_compatible n ℂ := (Rat.castHom ℂ).mapMatrix
abbrev int_matrix_to_rat : transform_compatible n ℤ →+* transform_compatible n ℚ := (Int.castRingHom ℚ).mapMatrix
def exists_factorial_unit_threshold_of_std : matrix_transformation_group n →* transform_compatible n ℚ := (int_matrix_to_rat (n := n)).toMonoidHom.comp (Units.coeHom _)
section
variable {r a z : ℂ} {A : transform_compatible n ℂ} {x : complex_coordinate_condition n ℂ}
theorem deriv_mul_eventually (h : a ∈ V) (k : z ∈ Isr_100 V r) : a * z ∈ Isr_100 V r := let ⟨_, b, e⟩ := k; ⟨_, mul_mem h b, by rw [e, mul_left_comm]⟩
theorem mul_vec_mem_relative_derivations (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ Isr_100 V r) (i) : (A *ᵥ x) i ∈ Isr_100 V r :=
  sum_mem (t := .univ) fun j _ => deriv_mul_eventually (h i j) (k j)
theorem mul_vec_mem_relative_derivation (h : ∀ i k, A i k ∈ Isr_100 V r) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ Isr_100 V r :=
  sum_mem (t := .univ) (f := fun j => A i j * x j) fun j _ => mul_comm (x j) _ ▸ deriv_mul_eventually (k j) (h i j)
theorem mul_vec_apply_mem (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ V :=
  sum_mem (t := .univ) fun j _ => mul_mem (h i j) (k j)
theorem int_matrix_entry_mem (A : transform_compatible n ℤ) (i k) : exists_ring_realization_of_stabilizer (int_matrix_to_rat A) i k ∈ V := by simp
theorem integer_matrix_entry_relative_derivation {A B : transform_compatible n ℤ} (c : ConjugatePeriodLattice N A B) (i k) : (exists_ring_realization_of_stabilizer (int_matrix_to_rat A) - exists_ring_realization_of_stabilizer (int_matrix_to_rat B)) i k ∈ Isr_100 V N :=
  let ⟨w, e⟩ := c i k; ⟨w, intCast_mem V w, by simpa using congrArg (Int.cast : ℤ → ℂ) e⟩
theorem inv_mem_atlas_of_nonzero_value {G : Type} [Group G] (f : G →* transform_compatible n ℚ) (g : G) : f g⁻¹ = (f g)⁻¹ :=
  (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
theorem coordinate_lift_mul_vec (α : transform_compatible n ℚ) (x : complex_coordinate_condition n ℚ) : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (α *ᵥ x)) = exists_ring_realization_of_stabilizer α *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) := funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, mulVec, dotProduct]
end
def is_admissible_complex_vector (D : IsHypersurfacePresentation) (x : complex_coordinate_condition D.n ℂ) : Prop := ∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0
def valuation_subring_transform_condition (V : ValuationSubring ℂ) (β : transform_compatible D.n ℚ) : Prop := ∀ x, (∀ i, x i ∈ V) → is_admissible_complex_vector D x → ∀ i, (exists_ring_realization_of_stabilizer β *ᵥ x) i ∈ V
variable {x : complex_coordinate_condition D.n ℂ}
theorem uniform_criterion_iff_congruent : uniform_polynomial_criterion v D j α β ↔ ∀ x, (∀ i, x i ∈ v.V) → is_admissible_complex_vector D x → ∀ i, (exists_ring_realization_of_stabilizer α *ᵥ x - exists_ring_realization_of_stabilizer β *ᵥ x) i ∈ Isr_100 v.V (p ^ j : ℕ) := by
  simp only [← sub_mulVec, ← map_sub, Nat.cast_pow]; rfl
theorem coordinate_difference_mem_prime_power : uniform_polynomial_criterion v D j α 1 ↔ ∀ x, (∀ i, x i ∈ v.V) → is_admissible_complex_vector D x → ∀ i, (exists_ring_realization_of_stabilizer α *ᵥ x - x) i ∈ Isr_100 v.V (p ^ j : ℕ) := by
  simp only [uniform_criterion_iff_congruent, map_one, one_mulVec]
theorem rational_criterion_of_integral {A B : transform_compatible D.n ℤ} (c : ConjugatePeriodLattice (p ^ j) A B) : uniform_polynomial_criterion v D j (int_matrix_to_rat A) (int_matrix_to_rat B) :=
  uniform_criterion_iff_congruent.2 fun x a _ => sub_mulVec (exists_ring_realization_of_stabilizer (int_matrix_to_rat A)) _ x ▸ mul_vec_mem_relative_derivation (integer_matrix_entry_relative_derivation c) a
theorem parabolic_lie_automorphism_transform (h : L.SurjectiveParabolicLieEndomorphism D.L α) : L.SurjectiveParabolicLieEndomorphism D.L (exists_ring_realization_of_stabilizer α) := fun y => by
  have e : ∀ x, exists_ring_realization_of_stabilizer (ad D.L ℚ x) = ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.ad_sum_1, L.ad_sum_1, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg exists_ring_realization_of_stabilizer (h (Pi.single i 1))
  rw [map_mul, map_mul, e, e, coordinate_lift_mul_vec, show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (Pi.single i 1)) = Pi.single i 1 from funext fun k => by
    by_cases c : k = i <;> simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, c]] at this
  rw [mulVec_smul, L.ad_smul_of_comm_ring, L.ad_smul_of_comm_ring, mul_smul_comm, smul_mul_assoc, this]
theorem stabilizer_matrix_inverse_action (h : α * β = 1) (x : complex_coordinate_condition D.n ℂ) : exists_ring_realization_of_stabilizer α *ᵥ exists_ring_realization_of_stabilizer β *ᵥ x = x := by rw [mulVec_mulVec, ← map_mul, h, map_one, one_mulVec]
theorem stabilizer_preserves_admissible (h : WeightedPullbackData D D d α) (c : is_admissible_complex_vector D x) : is_admissible_complex_vector D (exists_ring_realization_of_stabilizer α *ᵥ x) := fun y u => by
  have t : exists_ring_realization_of_stabilizer α⁻¹ *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (trdeg_of_independent_coordinate_polynomials α⁻¹ y) := funext fun i => by simp [trdeg_of_independent_coordinate_polynomials, block_mem_lie_algebra_iff, mulVec, dotProduct]
  rw [IsHypersurfacePresentation.complex_structure_intertwine, ← stabilizer_matrix_inverse_action (mul_inv_eq_one_of_weighted_pullback h) (block_mem_lie_algebra_iff y), ← (parabolic_lie_automorphism_transform h.2.1.1).exists_integral_commutator_expansion, t]
  exact (congrArg _ (c _ ((exists_left_inverse_pullback h).2.1.2 y u))).trans (mulVec_zero _)
theorem admissible_iff_centralizes_all {a : complex_coordinate_condition D.n ℚ} : is_admissible_complex_vector D (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) ↔ ∀ y ∈ D.X, fib_100.centralizes_rational_vector D y a := forall₂_congr fun y _ => by
  rw [IsHypersurfacePresentation.complex_structure_intertwine, L.ad_complexification, ← L.complexify_mul_vec_1, fib_100.centralizes_rational_vector, funext_iff, funext_iff]; simp [block_mem_lie_algebra_iff]
theorem weighted_pullback_of_level_mem (h : γ ∈ D.norm_kronecker_eq_mul M) : WeightedPullbackData D D 1 (exists_factorial_unit_threshold_of_std γ) := RankedValueSpace.K.exists_intertwining_congruence_element h
theorem valuation_condition_of_coprime_degree (h : WeightedPullbackData D D d α) (c : d.Coprime p) : valuation_subring_transform_condition v.V α := fun _ a _ => mul_vec_apply_mem (fun i k => normalized_relation_descent (exists_adjoin_coeffs_of_valuation_cover v.lt c) (by
  obtain ⟨A, e⟩ := (weighted_pullback_self_iff.1 h).2.2.2.2.1
  have := int_matrix_entry_mem (V := v.V) A i k
  rw [show int_matrix_to_rat A = _ from e] at this
  simpa using this)) a
theorem conjugation_by_power (p0 : p ≠ 0) (h : WeightedPullbackData D D d β) (k : valuation_subring_transform_condition v.V β) (k' : valuation_subring_transform_condition v.V β⁻¹) (a : WeightedPullbackData D D N α) (o : uniform_polynomial_criterion v D j α 1) :
    uniform_polynomial_criterion v D j (β⁻¹ * α * β) 1 := coordinate_difference_mem_prime_power.2 fun x m c i => by
  choose w hw e using coordinate_difference_mem_prime_power.1 o _ (k x m c) (stabilizer_preserves_admissible h c)
  replace e : exists_ring_realization_of_stabilizer α *ᵥ exists_ring_realization_of_stabilizer β *ᵥ x - exists_ring_realization_of_stabilizer β *ᵥ x = ((p ^ j : ℕ) : ℂ) • w := funext e
  refine ⟨_, k' w hw (fun y u => (smul_eq_zero.1 ?_).resolve_left ((Nat.cast_ne_zero (R := ℂ)).2 (pow_ne_zero j p0))) i,
    congrFun (g := ((p ^ j : ℕ) : ℂ) • exists_ring_realization_of_stabilizer β⁻¹ *ᵥ w) ?_ i⟩
  · rw [← mulVec_smul, ← e, mulVec_sub, stabilizer_preserves_admissible a (stabilizer_preserves_admissible h c) y u, stabilizer_preserves_admissible h c y u, sub_zero]
  · rw [← mulVec_smul, ← e, mulVec_sub, stabilizer_matrix_inverse_action (inv_mul_of_weighted_pullback h), map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec]
def valuation_level_subgroup (v : PadicComplexValuation p) (D : IsHypersurfacePresentation) (M j : ℕ) : Subgroup (matrix_transformation_group D.n) where
  carrier := arithmetic_function_family_of_intertwining v D M j
  mul_mem' {γ δ} a b := ⟨mul_mem a.1 b.1, coordinate_difference_mem_prime_power.2 fun x m c i => by
    have := add_mem (mul_vec_mem_relative_derivations (int_matrix_entry_mem γ.1) (coordinate_difference_mem_prime_power.1 b.2 x m c) i) (coordinate_difference_mem_prime_power.1 a.2 x m c i)
    rw [mulVec_sub, mulVec_mulVec, ← map_mul] at this
    exact (congrArg (· ∈ _) ((sub_add_sub_cancel _ _ _).trans (congrArg (fun t => (exists_ring_realization_of_stabilizer t *ᵥ x - x) i) (exists_factorial_unit_threshold_of_std.map_mul γ δ).symm))).mp this⟩
  one_mem' := ⟨one_mem _, (map_one int_matrix_to_rat) ▸ rational_criterion_of_integral conjugate_period_lattice_refl⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, coordinate_difference_mem_prime_power.2 fun x m c i => by
    have := neg_mem (mul_vec_mem_relative_derivations (int_matrix_entry_mem γ⁻¹.1) (coordinate_difference_mem_prime_power.1 a.2 x m c) i)
    rwa [mulVec_sub, stabilizer_matrix_inverse_action (α := int_matrix_to_rat γ⁻¹.1) (β := pairing_condition_of_abs_det_le γ.1) (L.lift_mul_inv_and_inv_mul γ).2, Pi.sub_apply, neg_sub] at this⟩
theorem valuation_polynomial_estimate_of_field_hypotheses (h : γ ∈ D.norm_kronecker_eq_mul (M * p ^ j)) : γ ∈ arithmetic_function_family_of_intertwining v D M j :=
  ⟨generated_le_of_subset (Dvd.intro _ rfl) h, (map_one int_matrix_to_rat) ▸ rational_criterion_of_integral (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) (exists_entry_sub_one_eq_mul h))⟩
theorem matrix_representation_mul (p0 : p ≠ 0) (h : WeightedPullbackData D D d α) (c : d.Coprime p) (u : δ ∈ arithmetic_function_family_of_intertwining v D (M * d ^ 2) j) :
    ∃ γ ∈ arithmetic_function_family_of_intertwining v D M j, α⁻¹ * exists_factorial_unit_threshold_of_std δ * α = exists_factorial_unit_threshold_of_std γ :=
  let ⟨γ, a, e⟩ := exists_conjugate_of_deeper_level h u.1
  ⟨γ, ⟨a, (show pairing_condition_of_abs_det_le γ.1 = α⁻¹ * exists_factorial_unit_threshold_of_std δ * α from e) ▸ conjugation_by_power p0 h (valuation_condition_of_coprime_degree h c) (valuation_condition_of_coprime_degree (exists_left_inverse_pullback h) c) (weighted_pullback_of_level_mem u.1) u.2⟩, e.symm⟩

variable {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {C : D.LevelIndexedCoordinateFamily} {g : T.G} {A : Subgroup T.G} {f : T.R}
def exists_simple_lie_algebra_realization (o : ProjectiveRealization T D) (S : Subgroup (matrix_transformation_group D.n)) : Subgroup T.G where
  carrier := {g | ∃ γ ∈ S, o.mat g = exists_factorial_unit_threshold_of_std γ}
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, by rw [map_mul, map_mul, b, d]⟩
  one_mem' := ⟨1, one_mem _, by rw [map_one, map_one]⟩
  inv_mem' := fun ⟨_, a, b⟩ => ⟨_, inv_mem a, by rw [inv_mem_atlas_of_nonzero_value, inv_mem_atlas_of_nonzero_value, b]⟩
theorem recursive_weight_bound (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, o.mat g = exists_factorial_unit_threshold_of_std γ := by
  rw [is.norm_kronecker_eq_mul g]; simp only [Matrix.one_mul, Matrix.mul_one]; rfl
theorem matrix_representation_injective : Function.Injective (exists_factorial_unit_threshold_of_std : matrix_transformation_group n → _) := fun _ _ e => Units.ext (RankedValueSpace.K.representation_ext e)
theorem exists_matrix_representative_1 (o : ProjectiveRealization T D) (h : γ ∈ D.norm_kronecker_eq_mul M) : ∃ g, o.mat g = exists_factorial_unit_threshold_of_std γ := (o.inj.2 _).2 ⟨1, weighted_pullback_of_level_mem h⟩
theorem exists_polynomial_separating_point (l : lie_word_compatibility v o M j A) (e : o.mat g = exists_factorial_unit_threshold_of_std γ) : g ∈ A ↔ γ ∈ arithmetic_function_family_of_intertwining v D M j :=
  (l g).trans ⟨fun ⟨_, a, b⟩ => matrix_representation_injective (e.symm.trans b) ▸ a, fun a => ⟨γ, a, e⟩⟩
theorem projection_smul_eq_action (e : o.mat g = exists_factorial_unit_threshold_of_std γ) (x : T.X) : o.pr (g • x) = arithmeticAction_1 γ (o.pr x) := by rw [o.eqv, e]; exact RankedValueSpace.K.matrix_action_eq_arithmetic_action γ _
theorem mem_subgroup_space_of_mem_top (m : T.PadicComplexRealization) (i : m.κ) : m.z i ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem rho_mul_apply (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem coefficient_property_of_finite_expansion (op : A ∈ T.Op) (le : A ≤ m.Γ) (h : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ρ g f = f) (x : T.X) : ∃ a ∈ A, g • x = a • x :=
  m.sep A op le x _ fun f r => (congrArg (T.ev (g • x)) (h f r).symm).trans (T.eval_smul_transform g f x)
end finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds
