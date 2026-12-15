import P.ValuationPowDegreeLeOfTotalDegreeLe_M17719
import P.ExistsMonicDivisionDegreeBound_M57049
import P.ExistsIntegralTupleNonvanishing_M09199
import P.IntegralLieMatrixRealization_M70006

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.Q
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec representation_ext)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le map_ad_integral_lie_bracket conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring local_matrix_mul_vec_mem generated_le_of_subset)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 ContainsSpecialLinear_1 intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition admissible_real_coordinates GermExpressionBound)
variable {D : IsHypersurfacePresentation} {p d M N j n : ℕ} {v : PadicComplexValuation p} {V : ValuationSubring ℂ}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, PadicComplexValuation p → Prop}
theorem valuation_prime_mono (h : eventual_valuation_property P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : eventual_valuation_property Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem eventually_ring_hom_of_prime_condition (h : eventual_valuation_property P) : EventuallyRingHom fun p v => P p v.V := valuation_prime_mono h fun _ _ _ _ a _ => a
theorem eventually_ring_hom_mono_1 (h : EventuallyRingHom R) (k : ∀ p v, p.Prime → R p v → R' p v) : EventuallyRingHom R' := valuation_prime_mono h fun p _ a _ b l => k p _ a (b l)
theorem valuation_condition_and (h : EventuallyRingHom R) (k : EventuallyRingHom R') : EventuallyRingHom fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem eventually_ring_hom_forall {ι : Type} [Finite ι] {R : ι → ∀ p, PadicComplexValuation p → Prop} (h : ∀ i, EventuallyRingHom (R i)) : EventuallyRingHom fun p v => ∀ i, R i p v := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem coprime_subgroup_coefficient_ring (h : 0 < N) : EventuallyRingHom fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem valuation_eq_one_of_coprime (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.valuation_nat_cast_eq_one_of_not_dvd v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem eventually_mem_of_is_algebraic {c : ℂ} (h : IsAlgebraic ℚ c) : EventuallyRingHom fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine eventually_ring_hom_mono_1 (coprime_subgroup_coefficient_ring (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuation_eq_one_of_coprime a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem analytic_parametrization_of_finite_data (h : EventuallyRingHom R) : holds_after_finite_extension R := ⟨⊥, inferInstance, eventually_ring_hom_mono_1 h fun _ _ _ a _ => a⟩
theorem holds_after_finite_extension_mono (h : holds_after_finite_extension R) (k : ∀ p v, p.Prime → R p v → R' p v) : holds_after_finite_extension R' :=
  h.imp fun _ a => ⟨a.1, eventually_ring_hom_mono_1 a.2 fun p v b c s => k p v b (c s)⟩
theorem analytic_parametrization_and (h : holds_after_finite_extension R) (k : holds_after_finite_extension R') : holds_after_finite_extension fun p v => R p v ∧ R' p v := by
  obtain ⟨K, _, a⟩ := h
  obtain ⟨L, _, b⟩ := k
  exact ⟨K ⊔ L, inferInstance, eventually_ring_hom_mono_1 (valuation_condition_and a b) fun p v _ c s =>
    ⟨c.1 fun x t => s x (le_sup_left (b := L) t), c.2 fun x t => s x (le_sup_right (a := K) t)⟩⟩
theorem weight_splitting_after_extension (K : BoundedLieFiltration) [f : FiniteDimensional ℚ K] : holds_after_finite_extension fun p v => WeightFiltrationSplitting K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
end

section
variable {l : ℕ} {α β γ : transform_compatible n ℚ} {A B : transform_compatible n ℤ}
def TupleClosureAxioms (l : ℕ) (α : transform_compatible n ℚ) : Prop := ∃ (k : ℕ) (A : transform_compatible n ℤ), pairing_condition_of_abs_det_le A = (l : ℚ) ^ k • α
theorem integer_matrix_tuple_closure (A : transform_compatible n ℤ) : TupleClosureAxioms l (pairing_condition_of_abs_det_le A) := ⟨0, A, by simp⟩
theorem tuple_closure_of_weighted_pullback {α : transform_compatible D.n ℚ} (h : WeightedPullbackData D D (l ^ j) α) : TupleClosureAxioms l α := ⟨j, by simpa using cartier_of_prime_power_pullback h⟩
theorem valuation_transfer_equiv_refl : Eqv l M α α := ⟨0, 0, by simp⟩
theorem eqv_symm (h : Eqv l M α β) : Eqv l M β α := let ⟨k, A, e⟩ := h
  ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (Matrix.map_neg _ Int.cast_neg A).symm⟩
theorem eqv_trans (h : Eqv l M α β) (h' : Eqv l M β γ) : Eqv l M α γ := let ⟨k, A, e⟩ := h; let ⟨k', B, e'⟩ := h'
  ⟨k + k', (l : ℤ) ^ k' • A + (l : ℤ) ^ k • B, Matrix.ext fun i j => by
    have a := congrFun₂ e i j
    have b := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at a b ⊢
    push_cast
    linear_combination l ^ k' * a + l ^ k * b⟩
theorem equiv_mul_both {δ δ' : transform_compatible n ℚ} (a : TupleClosureAxioms l δ) (b : TupleClosureAxioms l δ') (h : Eqv l M α β) : Eqv l M (δ * α * δ') (δ * β * δ') :=
  let ⟨k, A, e⟩ := h; let ⟨i, B, f⟩ := a; let ⟨i', B', f'⟩ := b
  ⟨i + k + i', B * A * B', by
    change _ = (M : ℚ) • pairing_condition_of_abs_det_le _
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec, ← smul_mul_assoc, ← mul_smul_comm, show (M : ℚ) • pairing_condition_of_abs_det_le A = _ from e.symm, f, f', smul_mul_smul_comm,
      smul_mul_smul_comm, pow_add, pow_add, mul_sub, sub_mul]⟩
theorem det_bound_one : pairing_condition_of_abs_det_le (1 : transform_compatible n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem eqv_mul_left {δ : transform_compatible n ℚ} (a : TupleClosureAxioms l δ) (h : Eqv l M α β) : Eqv l M (δ * α) (δ * β) := by
  simpa only [det_bound_one, mul_one] using equiv_mul_both a (integer_matrix_tuple_closure 1) h
theorem equiv_mul_right_1 {δ : transform_compatible n ℚ} (a : TupleClosureAxioms l δ) (h : Eqv l M α β) : Eqv l M (α * δ) (β * δ) := by
  simpa only [det_bound_one, one_mul] using equiv_mul_both (integer_matrix_tuple_closure 1) a h
theorem equivalence_of_level_dvd (c : M ∣ N) (h : Eqv l N α β) : Eqv l M α β := let ⟨k, A, e⟩ := h; let ⟨c, f⟩ := c
  ⟨k, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [f, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩
theorem exists_matrix_difference_multiple (h : ConjugatePeriodLattice M A B) : ∃ W, pairing_condition_of_abs_det_le A - pairing_condition_of_abs_det_le B = (M : ℚ) • pairing_condition_of_abs_det_le W := by
  choose w e using h
  exact ⟨of w, Matrix.ext fun i j => by simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)⟩
theorem equivalent_of_conjugate_lattices (h : ConjugatePeriodLattice M A B) : Eqv l M (pairing_condition_of_abs_det_le A) (pairing_condition_of_abs_det_le B) := let ⟨W, e⟩ := exists_matrix_difference_multiple h; ⟨0, W, by rw [pow_zero, one_smul]; exact e⟩
theorem conjugate_period_lattice_of_equiv (c : M.Coprime l) (h : Eqv l M (pairing_condition_of_abs_det_le A) (pairing_condition_of_abs_det_le B)) : ConjugatePeriodLattice M A B := fun i j => let ⟨k, W, e⟩ := h
  (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨W i j, Int.cast_injective (α := ℚ) (by simpa using congrFun₂ e i j)⟩
end

def valuation_matrix_subring (V : ValuationSubring ℂ) (n : ℕ) : Subring (transform_compatible n ℂ) := V.subtype.mapMatrix.range
theorem mem_valuation_matrix_iff {A : transform_compatible n ℂ} : A ∈ valuation_matrix_subring V n ↔ ∀ i j, A i j ∈ V :=
  ⟨fun ⟨B, e⟩ i j => e ▸ (B i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem matrix_mem_valuation_subring (A : transform_compatible n ℤ) : intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le A) ∈ valuation_matrix_subring V n := mem_valuation_matrix_iff.2 fun i j => by simp
theorem matrix_lift_mul_2 (A B : transform_compatible n ℚ) : intermediate_field_of_polynomial_hypotheses (A * B) = intermediate_field_of_polynomial_hypotheses A * intermediate_field_of_polynomial_hypotheses B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_map_sub (A B : transform_compatible n ℚ) : intermediate_field_of_polynomial_hypotheses (A - B) = intermediate_field_of_polynomial_hypotheses A - intermediate_field_of_polynomial_hypotheses B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem transform_single_one : intermediate_field_of_polynomial_hypotheses (1 : transform_compatible n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem complexify_matrix_rat_smul (c : ℕ) (A : transform_compatible n ℚ) : intermediate_field_of_polynomial_hypotheses ((c : ℚ) • A) = (c : ℂ) • intermediate_field_of_polynomial_hypotheses A := Matrix.ext fun i j => by simp
theorem polynomial_matrix_mem_valuation_subring {α : transform_compatible D.n ℚ} (hp : p.Prime) (c : d.Coprime p) (h : WeightedPullbackData D D d α) : intermediate_field_of_polynomial_hypotheses α ∈ valuation_matrix_subring v.V D.n := mem_valuation_matrix_iff.2 fun i j => by
  obtain ⟨A, e⟩ := cartier_of_prime_power_pullback h
  have := (v.V.valuation_le_one_iff _).2 (mem_valuation_matrix_iff.1 (matrix_mem_valuation_subring A) i j)
  rwa [e, complexify_matrix_rat_smul, Matrix.smul_apply, smul_eq_mul, map_mul, valuation_eq_one_of_coprime hp c, one_mul, v.V.valuation_le_one_iff] at this
def auxiliary_matrix_minor (v : PadicComplexValuation p) (j : ℕ) (A : transform_compatible n ℂ) : Prop := ∃ W ∈ valuation_matrix_subring v.V n, A = (p : ℂ) ^ j • W
section
variable {A B : transform_compatible n ℂ}
theorem auxiliary_matrix_minor.add (h : auxiliary_matrix_minor v j A) (k : auxiliary_matrix_minor v j B) : auxiliary_matrix_minor v j (A + B) :=
  let ⟨_, a, e⟩ := h; let ⟨_, b, f⟩ := k; ⟨_, add_mem a b, by rw [e, f, smul_add]⟩
theorem auxiliary_matrix_minor.matrix_evaluations_eq_on_domain (h : auxiliary_matrix_minor v j A) (k : B ∈ valuation_matrix_subring v.V n) : auxiliary_matrix_minor v j (B * A) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem k a, by rw [e, mul_smul_comm]⟩
theorem auxiliary_matrix_minor.r (h : auxiliary_matrix_minor v j A) (k : B ∈ valuation_matrix_subring v.V n) : auxiliary_matrix_minor v j (A * B) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem a k, by rw [e, smul_mul_assoc]⟩
theorem auxiliary_matrix_minor.exi_106 (h : auxiliary_matrix_minor v j A) : auxiliary_matrix_minor v j (-A) := by simpa using h.matrix_evaluations_eq_on_domain (neg_mem (one_mem _))
theorem auxiliary_matrix_minor.reindex_bounded_family (h : auxiliary_matrix_minor v j A) (e : B = A) : auxiliary_matrix_minor v j B := e ▸ h
theorem auxiliary_minor_zero : auxiliary_matrix_minor v j (0 : transform_compatible n ℂ) := ⟨0, zero_mem _, by simp⟩
theorem character_difference_bound {A B : transform_compatible n ℤ} (h : ConjugatePeriodLattice (p ^ j) A B) : auxiliary_matrix_minor v j (intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le A) - intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le B)) := let ⟨W, e⟩ := exists_matrix_difference_multiple h
  ⟨_, matrix_mem_valuation_subring W, by rw [← matrix_map_sub, e, complexify_matrix_rat_smul, Nat.cast_pow]⟩
end
def weighted_integrality_condition (D : IsHypersurfacePresentation) (x : complex_coordinate_condition D.n ℂ) : Prop := ∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0
structure IsScaledOrthogonalProjection (D : IsHypersurfacePresentation) (E : transform_compatible D.n ℂ) : Prop where
  kl : ∀ x, weighted_integrality_condition D x ↔ E *ᵥ x = x
  sq : E * E = E
  hk : ∀ d α, WeightedPullbackData D D d α → intermediate_field_of_polynomial_hypotheses α * E = E * intermediate_field_of_polynomial_hypotheses α
def analytic_ideal_condition_1 (v : PadicComplexValuation p) (E : transform_compatible D.n ℂ) : Prop := E ∈ valuation_matrix_subring v.V D.n ∧ ∀ (C : D.LevelIndexedCoordinateFamily) σ y y' u j N, C.GaloisLevelCompatibility σ y y' u → 0 < N → p ^ j ∣ N →
  auxiliary_matrix_minor v j (intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u N)) * E - E * intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u N)))
theorem map_ad_intertwining {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : transform_compatible D.n R} (h : SurjectiveParabolicLieEndomorphism D.L g) : SurjectiveParabolicLieEndomorphism D.L (g.map f) :=
  LinearMap.congr_fun ((Pi.basisFun S _).ext (f₁ := LinearMap.mulLeft S (g.map f) ∘ₗ matrix_to_derivation_polynomial D.L S)
    (f₂ := LinearMap.mulRight S (g.map f) ∘ₗ matrix_to_derivation_polynomial D.L S ∘ₗ (g.map f).mulVecLin) fun i => by
      have := congrArg (·.map f) (h (Pi.single i 1))
      have e : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun s => by simp [Pi.single_apply, apply_ite f]
      have e' : f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ Pi.single i 1 := funext fun s => by simp
      simp only [Matrix.map_mul, map_ad_integral_lie_bracket, e, e'] at this
      rw [Pi.basisFun_apply]; exact this)
theorem scalar_tower_polynomial_comparison {ι : Type} [Finite ι] (x : ι → ℂ) (al : ∀ s, IsAlgebraic ℚ (x s)) : ∃ (k : ℕ) (b : Fin k → ℂ) (φ : Fin k → ℂ →ₗ[ℚ] ℚ),
    (∀ i, IsAlgebraic ℚ (b i)) ∧ ∀ s, x s = ∑ i, b i * φ i (x s) := by
  obtain ⟨W, f, m, l⟩ : ∃ W : Submodule ℚ ℂ, FiniteDimensional ℚ W ∧ (∀ s, x s ∈ W) ∧ ∀ y ∈ W, IsIntegral ℚ y :=
    ⟨.span ℚ (Set.range x), .span_of_finite ℚ (Set.finite_range _), fun s => Submodule.subset_span ⟨s, rfl⟩, fun y h => by
      induction h using Submodule.span_induction with
      | mem _ h => obtain ⟨s, rfl⟩ := h; exact (al s).isIntegral
      | zero => exact isIntegral_zero
      | add _ _ _ _ a b => exact a.add b
      | smul c _ _ a => exact a.smul c⟩
  have b := Module.finBasis ℚ W
  choose φ hφ using fun i => (b.coord i).exists_extend
  refine ⟨_, fun i => b i, φ, fun i => (l _ (b i).2).isAlgebraic, fun s =>
    (congrArg W.subtype (b.sum_repr ⟨x s, m s⟩)).symm.trans ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Rat.smul_def, mul_comm, show φ i (x s) = b.repr ⟨x s, m s⟩ i from LinearMap.congr_fun (hφ i) ⟨x s, m s⟩]
  rfl
theorem exists_approx_of_decomposition_invariant {e : transform_compatible D.n ℂ} (al : ∀ i j, IsAlgebraic ℚ (e i j)) (complex_linear_part_basis : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) :
    ∃ (k : ℕ) (a : Fin k → ℂ) (Z : Fin k → transform_compatible D.n ℤ), (∀ i, IsAlgebraic ℚ (a i)) ∧
      (∀ i x, Z i * ad D.L ℤ x = ad D.L ℤ x * Z i) ∧ e = ∑ i, a i • intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (Z i)) := by
  obtain ⟨k, b, φ, norm_bound_operator_action, hb⟩ := scalar_tower_polynomial_comparison (fun i : Fin D.n × Fin D.n => e i.1 i.2) fun i => al i.1 i.2
  choose d Z _ d0 int_109 _ using fun i => fib_100.exists_common_positive_denominator (e.map (φ i)) (e.map (φ i))
  refine ⟨k, fun i => b i / d i, Z, fun i => mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (norm_bound_operator_action i)) (natCast_mem _ _)),
    fun i x => representation_ext ?_, Matrix.ext fun s t => (hb (s, t)).trans ?_⟩
  · have c := complex_linear_part_basis fun i => x i
    rw [show ad D.L ℂ (fun i => x i) = (ad D.L ℤ x).map Int.cast from (map_ad_integral_lie_bracket D.L (Int.castRingHom ℂ) x).symm] at c
    generalize ad D.L ℤ x = A at c ⊢
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec, int_109, smul_mul_assoc, mul_smul_comm]
    refine congrArg (_ • ·) (Matrix.ext fun s t => ?_)
    have u : ∀ (z : ℤ) y, φ i (z * y) = z * φ i y := fun z y => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := congrArg (φ i) (congrFun₂ c s t)
    simp only [Matrix.mul_apply, map_apply, map_sum, mul_comm (e s _), u] at this
    simpa only [Matrix.mul_apply, map_apply, mul_comm (φ i (e s _))] using this
  · rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [int_109, complexify_matrix_rat_smul, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 i).ne')]
    rfl
theorem proj_comp_smul_add (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (D : IsHypersurfacePresentation) : ∃ E, IsScaledOrthogonalProjection D E ∧ EventuallyRingHom fun _ v => analytic_ideal_condition_1 v E := by
  obtain ⟨e, contract_wedge, al, cm, -⟩ := f670928 D
  obtain ⟨sq, complex_linear_part_basis, -⟩ := e2 D e contract_wedge
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have aeval_tower_eq_eval_map : ∀ y, r e *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace complex_linear_part_basis : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := complex_linear_part_basis
  obtain ⟨k, a, Z, a1, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_approx_of_decomposition_invariant (e := r e) (fun i j => (al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))
    fun x => (complex_linear_part_basis x).1.trans (complex_linear_part_basis x).2.symm
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    eventually_ring_hom_mono_1 (eventually_ring_hom_forall fun i => eventually_mem_of_is_algebraic (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [determinant_product_equations_of_fintype]; exact sum_mem fun i _ => mem_valuation_matrix_iff.2 fun s t => mul_mem (h i) (mem_valuation_matrix_iff.1 (matrix_mem_valuation_subring _) s t)), fun C σ y y' u j N m is_compatible_lie_extension c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => eq_zero_of_ad_eq_zero D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [IsHypersurfacePresentation.complex_structure_intertwine, ← contract_wedge.1 y t, ← aeval_tower_eq_eval_map, ← (complex_linear_part_basis _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (complex_linear_part_basis x).2, ← mulVec_mulVec, show (Pi.single i 1 : complex_coordinate_condition D.n ℂ) = block_mem_lie_algebra_iff (Pi.single i 1) from
      funext fun s => by simp [block_mem_lie_algebra_iff, Pi.single_apply, apply_ite], aeval_tower_eq_eval_map, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ block_mem_lie_algebra_iff w = 0) (fun y t => by rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]; exact h y t)
      (by rw [show block_mem_lie_algebra_iff 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show block_mem_lie_algebra_iff (w + w') = block_mem_lie_algebra_iff w + block_mem_lie_algebra_iff w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show block_mem_lie_algebra_iff (c • w) = (c : ℂ) • block_mem_lie_algebra_iff w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (contract_wedge.2 _).1
  · obtain ⟨β, -, -, b⟩ := exists_inverse_pullback h
    have := congrArg r (cm (exists_positive_trace_ratio α) ⟨⟨isUnit_det_of_right_inverse ((matrix_transform_mul_1 α β).symm.trans (by rw [b]; exact trace_ratio_one)),
      map_ad_intertwining (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (exists_positive_trace_ratio α) = intermediate_field_of_polynomial_hypotheses α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, determinant_product_equations_of_fintype, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (auxiliary_matrix_minor v j) (fun _ _ => auxiliary_matrix_minor.add) auxiliary_minor_zero fun i _ => ((character_difference_bound (conjugate_period_lattice_of_dvd_1 c (is_symm_congr
      (tendsto_padic_of_pow_dvd_sub D C σ y y' u m _ (map_zeta_ratio_inv_action i) N is_compatible_lie_extension)))).matrix_evaluations_eq_on_domain (B := a i • 1) (mem_valuation_matrix_iff.2 fun s t => mul_mem (h i) (mem_valuation_matrix_iff.1 (one_mem _) s t))).reindex_bounded_family ?_
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec, matrix_lift_mul_2, matrix_lift_mul_2, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
variable {E : transform_compatible D.n ℂ} (P : IsScaledOrthogonalProjection D E) (i : analytic_ideal_condition_1 v E) {α β γ : transform_compatible D.n ℚ} {A B U : transform_compatible D.n ℤ}
include P i
theorem uniform_criterion_iff_congruent : uniform_polynomial_criterion v D j α β ↔ auxiliary_matrix_minor v j ((intermediate_field_of_polynomial_hypotheses α - intermediate_field_of_polynomial_hypotheses β) * E) := by
  rw [← matrix_map_sub]
  refine ⟨fun h => ?_, fun ⟨W, a, e⟩ x b c s => ⟨(W *ᵥ x) s, show ∑ t, W s t * x t ∈ v.V from sum_mem fun t _ => mul_mem (mem_valuation_matrix_iff.1 a s t) (b t), by
    rw [← congrArg (_ *ᵥ ·) ((P.kl x).1 c), mulVec_mulVec, e, smul_mulVec]; rfl⟩⟩
  choose w a b using fun t => h (E · t) (fun s => mem_valuation_matrix_iff.1 i.1 s t) ((P.kl _).2 (funext fun s => congrFun₂ P.sq s t))
  exact ⟨of fun s t => w t s, mem_valuation_matrix_iff.2 fun s t => a t s, Matrix.ext fun s t => b t s⟩
theorem characters_agree_symm (h : characters_agree_on_domain v N j α β) : characters_agree_on_domain v N j β α :=
  ⟨eqv_symm h.1, (uniform_criterion_iff_congruent P i).2 (((uniform_criterion_iff_congruent P i).1 h.2).exi_106.reindex_bounded_family (by noncomm_ring))⟩
theorem characters_agree_trans (h : characters_agree_on_domain v N j α β) (k : characters_agree_on_domain v N j β γ) : characters_agree_on_domain v N j α γ :=
  ⟨eqv_trans h.1 k.1, (uniform_criterion_iff_congruent P i).2 ((((uniform_criterion_iff_congruent P i).1 h.2).add ((uniform_criterion_iff_congruent P i).1 k.2)).reindex_bounded_family (by noncomm_ring))⟩
theorem characters_agree_of_congruence (h : ConjugatePeriodLattice (N * p ^ j) A B) : characters_agree_on_domain v N j (pairing_condition_of_abs_det_le A) (pairing_condition_of_abs_det_le B) :=
  ⟨equivalent_of_conjugate_lattices (conjugate_period_lattice_of_dvd_1 (Dvd.intro _ rfl) h), (uniform_criterion_iff_congruent P i).2 ((character_difference_bound (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) h)).r i.1)⟩
theorem characters_agree_mul_left (U : transform_compatible D.n ℤ) (h : characters_agree_on_domain v N j α β) : characters_agree_on_domain v N j (pairing_condition_of_abs_det_le U * α) (pairing_condition_of_abs_det_le U * β) :=
  ⟨eqv_mul_left (integer_matrix_tuple_closure U) h.1, (uniform_criterion_iff_congruent P i).2 ((((uniform_criterion_iff_congruent P i).1 h.2).matrix_evaluations_eq_on_domain (matrix_mem_valuation_subring U)).reindex_bounded_family (by rw [matrix_lift_mul_2, matrix_lift_mul_2]; noncomm_ring))⟩
theorem character_agreement_mul_right (g : matrix_transformation_group D.n) (k : g ∈ D.norm_kronecker_eq_mul M) (h : characters_agree_on_domain v N j α β) : characters_agree_on_domain v N j (α * pairing_condition_of_abs_det_le g.1) (β * pairing_condition_of_abs_det_le g.1) :=
  ⟨equiv_mul_right_1 (integer_matrix_tuple_closure _) h.1, (uniform_criterion_iff_congruent P i).2 ((((uniform_criterion_iff_congruent P i).1 h.2).r (matrix_mem_valuation_subring g.1)).reindex_bounded_family (by
    rw [matrix_lift_mul_2, matrix_lift_mul_2, ← sub_mul, mul_assoc, P.hk _ _ (exists_weighted_pullback_2 k).choose_spec, mul_assoc]))⟩
theorem characters_agree_mul_right (c : auxiliary_matrix_minor v j (intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le U) * E - E * intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le U))) (h : characters_agree_on_domain v N j (pairing_condition_of_abs_det_le A) (pairing_condition_of_abs_det_le B)) : characters_agree_on_domain v N j (pairing_condition_of_abs_det_le (A * U)) (pairing_condition_of_abs_det_le (B * U)) := by
  rw [coordinate_map_mul_vec, coordinate_map_mul_vec]
  exact ⟨equiv_mul_right_1 (integer_matrix_tuple_closure _) h.1, (uniform_criterion_iff_congruent P i).2 (((((uniform_criterion_iff_congruent P i).1 h.2).r (matrix_mem_valuation_subring U)).add (c.matrix_evaluations_eq_on_domain (sub_mem (matrix_mem_valuation_subring A) (matrix_mem_valuation_subring B)))).reindex_bounded_family (by
    rw [matrix_lift_mul_2, matrix_lift_mul_2]; noncomm_ring))⟩
theorem uniform_polynomial_criterion_zero : uniform_polynomial_criterion v D 0 (pairing_condition_of_abs_det_le A) (pairing_condition_of_abs_det_le B) := (uniform_criterion_iff_congruent P i).2 ⟨_, mul_mem (sub_mem (matrix_mem_valuation_subring A) (matrix_mem_valuation_subring B)) i.1, by simp⟩
omit P i
theorem characters_agree_mono (c : M ∣ N) (h : characters_agree_on_domain v N j α β) : characters_agree_on_domain v M j α β := ⟨equivalence_of_level_dvd c h.1, h.2⟩
theorem characters_agree_with_identity {g : matrix_transformation_group D.n} (h : g ∈ arithmetic_function_family_of_intertwining v D N j) : characters_agree_on_domain v N j (pairing_condition_of_abs_det_le g.1) (pairing_condition_of_abs_det_le 1) := ⟨equivalent_of_conjugate_lattices (exists_entry_sub_one_eq_mul h.1), det_bound_one (n := D.n) ▸ h.2⟩
theorem mem_transport_of_characters_agree {g : matrix_transformation_group D.n} (c : N.Coprime p) (k : g ∈ D.norm_kronecker_eq_mul M) (h : characters_agree_on_domain v N j (pairing_condition_of_abs_det_le g.1) (pairing_condition_of_abs_det_le 1)) : g ∈ arithmetic_function_family_of_intertwining v D N j :=
  ⟨determinant_fiber_bound_1 k (conjugate_period_lattice_of_equiv c h.1), det_bound_one (n := D.n) ▸ h.2⟩

end finite_scale_index.ValuationLinearAlgebra.Q
