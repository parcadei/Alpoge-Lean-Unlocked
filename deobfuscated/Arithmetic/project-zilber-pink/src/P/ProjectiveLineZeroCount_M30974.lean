import P.ValuationPowDegreeLeOfTotalDegreeLe_M56452
import P.ScaledMulMemFiltration_M84421

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining)
open fib_100 (local_conjugacy_of_period_lattice conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring local_matrix_mul_vec_mem)
open RankedValueSpace.K (generated_le_of_subset)
variable {D : IsHypersurfacePresentation} {n M N Q R p j : ℕ} {γ β : matrix_transformation_group D.n} {v : PadicComplexValuation p} {V : ValuationSubring ℂ} {U U' : transform_compatible D.n ℤ}

def FiniteReductionBounds (N : ℕ) (U : transform_compatible D.n ℤ) : Prop := ∀ z : transform_compatible D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → ConjugatePeriodLattice N (U * z) (z * U)
theorem integral_matrix_realization {z : transform_compatible D.n ℂ} (a : ∀ i j, IsAlgebraic ℚ (z i j)) (c : analytic_matrix_data.MatrixNorms.ind_102 D z) :
    eventual_valuation_property fun _ V => ∀ N (U : transform_compatible D.n ℤ), FiniteReductionBounds N U → ∀ i j, (exists_ring_realization_of_stabilizer (int_matrix_to_rat U) * z - z * exists_ring_realization_of_stabilizer (int_matrix_to_rat U) : transform_compatible D.n ℂ) i j ∈ Isr_100 V N := by
  let W := Submodule.span ℚ (Set.range fun q : _ × _ => z q.1 q.2)
  have : FiniteDimensional ℚ W := .span_of_finite ℚ (Set.finite_range _)
  let b := Module.finBasis ℚ W
  choose φ hφ using fun k => LinearMap.exists_extend (b.coord k)
  choose d w _ d0 hw _ using fun k => fib_100.exists_common_positive_denominator (z.map (φ k)) (z.map (φ k))
  have d1 : ∀ k, (d k : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.2 (d0 k).ne'
  have e : z = ∑ k, ((b k).1 / d k) • exists_ring_realization_of_stabilizer (int_matrix_to_rat (w k)) := Matrix.ext fun i j => by
    have := congrArg Subtype.val (b.sum_repr ⟨z i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    rw [Matrix.sum_apply]
    refine this.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [show int_matrix_to_rat (w k) = _ from hw k, ← b.coord_apply, ← show φ k (z i j) = _ from LinearMap.congr_fun (hφ k) ⟨z i j, _⟩]
    simp [Rat.smul_def]; field_simp [d1 k]
  have bounded_weighted_family_estimate : ∀ k x, w k * ad D.L ℤ x = ad D.L ℤ x * w k := fun k x => RankedValueSpace.K.representation_ext (show int_matrix_to_rat _ = int_matrix_to_rat _ by
    have := c (Int.cast ∘ x)
    rw [show ad D.L ℂ (Int.cast ∘ x) = (ad D.L ℤ x).map Int.cast from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]] at this
    rw [map_mul, map_mul, show int_matrix_to_rat (w k) = _ from hw k, smul_mul_assoc, mul_smul_comm]
    refine congrArg _ (Matrix.ext fun i j => ?_)
    have := congrArg (fun A => φ k (A i j)) this
    simp only [mul_apply, map_apply, mul_comm (z _ _), ← zsmul_eq_mul, map_sum, map_zsmul] at this
    simpa [mul_apply, mul_comm] using this.symm)
  refine valuation_prime_mono (eventual_valuation_forall_1 fun k => algebraic_eventually_mem_valuation_ring (c := (b k).1 / d k) (mem_algebraicClosure_iff.1 (div_mem ((Submodule.span_le
    (p := Alg_100.toSubalgebra.toSubmodule)).2 (by rintro _ ⟨q, rfl⟩; exact mem_algebraicClosure_iff.2 (a _ _)) (b k).2)
      (natCast_mem _ _)))) fun p V _ _ h N U k i j => ?_
  rw [e, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact deriv_mul_eventually (h t) (integer_matrix_entry_relative_derivation (k _ (bounded_weighted_family_estimate t)) i j)
def FilteredCoefficientConditions (V : ValuationSubring ℂ) (N : ℕ) (U : transform_compatible D.n ℤ) : Prop := ∀ x, (∀ i, x i ∈ V) → is_admissible_complex_vector D x → ∃ x', (∀ i, x' i ∈ V) ∧ is_admissible_complex_vector D x' ∧
  ∀ i, (exists_ring_realization_of_stabilizer (int_matrix_to_rat U) *ᵥ x - x') i ∈ Isr_100 V N
theorem smooth_mollifier_commutator_deriv_bound (f670928 : analytic_matrix_data.idempotent_component_hom) (D : IsHypersurfacePresentation) : eventual_valuation_property fun _ V => ∀ N (U : transform_compatible D.n ℤ), FiniteReductionBounds N U → FilteredCoefficientConditions V N U := by
  obtain ⟨e, contract_wedge, al, -⟩ := f670928 D
  have ce := (analytic_matrix_data.MatrixNorms.conjugate_commutation_criterion contract_wedge).map Complex.ofRealHom
  replace al : ∀ i j, IsAlgebraic ℚ (e.map Complex.ofRealHom i j) := fun i j => (al i j).algebraMap
  refine valuation_prime_mono (valuation_property_and (integral_matrix_realization al ce) (eventual_valuation_forall_1 fun q : _ × _ => algebraic_eventually_mem_valuation_ring (al q.1 q.2))) fun p V _ _ ⟨a, b⟩ N U c x summand_witt_lift dot_product_ad_eq => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.eq_zero_of_ad_eq_zero D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ block_mem_lie_algebra_iff (e.col k)) (g := 0) ?_ i
    rw [L.ad_mul_vec_eq_neg_swap, neg_eq_zero, ← mulVec_single_one]
    have := (contract_wedge.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact dot_product_ad_eq y h
    | zero => rw [show block_mem_lie_algebra_iff (0 : complex_coordinate_condition D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.ad_zero_2, zero_mulVec]
    | add s t _ _ h h' => rw [show block_mem_lie_algebra_iff (s + t) = block_mem_lie_algebra_iff s + block_mem_lie_algebra_iff t from funext fun _ => Complex.ofReal_add _ _, L.ad_add_3, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show block_mem_lie_algebra_iff (s • t) = (s : ℂ) • block_mem_lie_algebra_iff t from funext fun _ => Complex.ofReal_mul _ _, L.ad_smul_of_comm_ring, smul_mulVec, h, smul_zero])
  have mem_of_differential_valuation := mul_vec_apply_mem (int_matrix_entry_mem U) summand_witt_lift
  refine ⟨exists_ring_realization_of_stabilizer (int_matrix_to_rat U) *ᵥ x - e.map Complex.ofRealHom *ᵥ exists_ring_realization_of_stabilizer (int_matrix_to_rat U) *ᵥ x, fun i => sub_mem (mem_of_differential_valuation i) (mul_vec_apply_mem (fun i k => b (i, k)) mem_of_differential_valuation i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), IsHypersurfacePresentation.complex_structure_intertwine, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y from
      (L.complexify_mul_vec_1 e y).symm.trans (congrArg block_mem_lie_algebra_iff (contract_wedge.1 y h)), sub_self]
  · have := neg_mem (mul_vec_mem_relative_derivation (a N U c) summand_witt_lift i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (exists_ring_realization_of_stabilizer (int_matrix_to_rat U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem polynomial_criterion_of_matrix_action (c : FilteredCoefficientConditions v.V (p ^ j) U) (A : transform_compatible D.n ℤ) (h : uniform_polynomial_criterion v D j (int_matrix_to_rat γ.1) 1) : uniform_polynomial_criterion v D j (int_matrix_to_rat (A * γ.1 * U)) (int_matrix_to_rat (A * U)) :=
  uniform_criterion_iff_congruent.2 fun x summand_witt_lift dot_product_ad_eq => by
    obtain ⟨x', a, b, e⟩ := c x summand_witt_lift dot_product_ad_eq
    have := mul_vec_mem_relative_derivations (int_matrix_entry_mem A) fun i => add_mem (sub_mem (mul_vec_mem_relative_derivations (int_matrix_entry_mem γ.1) e i) (e i)) (coordinate_difference_mem_prime_power.1 h x' a b i)
    convert this using 3
    simp only [map_mul, ← mulVec_mulVec, ← mulVec_sub]
    congr 1; ext i; simp only [mulVec_sub, Pi.sub_apply]; ring
theorem uniform_polynomial_criterion_transfer {α β δ : transform_compatible D.n ℚ} (a : uniform_polynomial_criterion v D j α β) (b : uniform_polynomial_criterion v D j β δ) : uniform_polynomial_criterion v D j α δ := uniform_criterion_iff_congruent.2 fun x m c i => by
  simpa using add_mem (uniform_criterion_iff_congruent.1 a x m c i) (uniform_criterion_iff_congruent.1 b x m c i)
abbrev projective_line_zero_count (N : ℕ) : transform_compatible n ℤ →+* transform_compatible n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem period_congruence_iff_map_matrix_eq {A B : transform_compatible n ℤ} : ConjugatePeriodLattice N A B ↔ projective_line_zero_count N A = projective_line_zero_count N B := local_conjugacy_of_period_lattice
theorem conjugate_period_lattice_of_intertwining {A B U U' : transform_compatible n ℤ} (i : ConjugatePeriodLattice N (U * U') 1) (c : ConjugatePeriodLattice N (U * A) (B * U)) : ConjugatePeriodLattice N B (U * A * U') := by
  rw [period_congruence_iff_map_matrix_eq] at *
  rw [map_mul, c, ← map_mul, mul_assoc, map_mul, i, map_one, mul_one]
theorem period_congruence_reverse {A B U U' : transform_compatible n ℤ} (i : ConjugatePeriodLattice N (U * U') 1) (i' : ConjugatePeriodLattice N (U' * U) 1) (c : ConjugatePeriodLattice N (U * A) (B * U)) : ConjugatePeriodLattice N (U' * B) (A * U') := by
  have := conjugate_period_lattice_of_intertwining i c
  rw [period_congruence_iff_map_matrix_eq] at *
  rw [map_mul, this, ← map_mul, mul_assoc, ← mul_assoc U', map_mul, i', map_one, one_mul]
theorem congruent_one_of_intertwining {A B U U' : transform_compatible n ℤ} (i : ConjugatePeriodLattice N (U * U') 1) (c : ConjugatePeriodLattice N (U * A) (B * U)) (a : ConjugatePeriodLattice N A 1) : ConjugatePeriodLattice N B 1 :=
  conjugate_period_lattice_trans (conjugate_period_lattice_of_intertwining i c) (conjugate_period_lattice_trans (by simpa using conjugate_period_lattice_mul (conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := U)) a) (conjugate_period_lattice_refl (A := U'))) i)
theorem mem_transport_of_congruent (d : N * p ^ j ∣ R) (i : ConjugatePeriodLattice R (U * U') 1) (c : ConjugatePeriodLattice R (U * γ.1) (β.1 * U)) (k : FilteredCoefficientConditions v.V (p ^ j) U') (b : β ∈ D.norm_kronecker_eq_mul M)
    (a : γ ∈ arithmetic_function_family_of_intertwining v D N j) : β ∈ arithmetic_function_family_of_intertwining v D N j :=
  have d₁ := (Dvd.intro _ rfl).trans d; have d₂ := (Dvd.intro_left _ rfl).trans d
  ⟨determinant_fiber_bound_1 b (congruent_one_of_intertwining (conjugate_period_lattice_of_dvd_1 d₁ i) (conjugate_period_lattice_of_dvd_1 d₁ c) (exists_entry_sub_one_eq_mul a.1)),
    uniform_polynomial_criterion_transfer (rational_criterion_of_integral (conjugate_period_lattice_of_dvd_1 d₂ (conjugate_period_lattice_of_intertwining i c))) (uniform_polynomial_criterion_transfer (polynomial_criterion_of_matrix_action k U a.2) (map_one int_matrix_to_rat ▸ rational_criterion_of_integral (conjugate_period_lattice_of_dvd_1 d₂ i)))⟩

variable {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {C : D.LevelIndexedCoordinateFamily} {g g' : T.G} {A : Subgroup T.G} {f : T.R} {σ : ℂ ≃+* ℂ} {y y' : complex_coordinate_condition D.n ℝ}
  {u : ℕ → transform_compatible D.n ℤ} {Ψ : T.R ≃+* T.R}
theorem exists_conjugate_period_lattice (k : C.GaloisLevelCompatibility σ y y' u) (local_pair_relation : 0 < R) (lie_word_functional_list : 3 ∣ M) (d : M ∣ R) (h : γ ∈ D.norm_kronecker_eq_mul M) :
    ∃ β ∈ D.norm_kronecker_eq_mul M, ConjugatePeriodLattice R (u R * γ.1) (β.1 * u R) := by
  obtain ⟨⟨u', wf, -⟩, w, l, -⟩ := local_matrix_mul_vec_mem D (graded_matrix_ring C) σ y y' u k
  obtain ⟨z, v, n, c⟩ := (graded_matrix_ring C).tot R σ y y' u local_pair_relation (lie_word_functional_list.trans d) k _ (C.wf _ _ _ _ (l γ (generated_le_of_subset lie_word_functional_list h)).2).1
  obtain ⟨β, b, -, e⟩ := w γ (generated_le_of_subset lie_word_functional_list h) z v n
  have := conjugate_period_lattice_trans (conjugate_period_lattice_mul (is_symm_congr c) conjugate_period_lattice_refl) (e R local_pair_relation)
  exact ⟨β, determinant_fiber_bound_1 b (congruent_one_of_intertwining (conjugate_period_lattice_of_dvd_1 d (wf.inv R local_pair_relation).2) (conjugate_period_lattice_of_dvd_1 d this) (exists_entry_sub_one_eq_mul h)), this⟩
theorem addition_formula_derivatives (g_of_lefschetz_and_symmetric_operators : exists_adjoint_weight_projector) (is : Is o 1 C M m) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (k : C.GaloisLevelCompatibility σ y y' u) (a : AdmissibleSubobjectAction C o m M σ u Ψ) (q : 0 < Q)
    (hA : ∀ g, ∀ γ ∈ D.norm_kronecker_eq_mul Q, o.mat g = pairing_condition_of_abs_det_le γ.1 → g ∈ A) (le : A ≤ m.Γ) (hγ : γ ∈ D.norm_kronecker_eq_mul M) (hβ : β ∈ D.norm_kronecker_eq_mul M) (e : o.mat g = exists_factorial_unit_threshold_of_std γ)
    (e' : o.mat g' = exists_factorial_unit_threshold_of_std β) (c : ConjugatePeriodLattice (M * Q) (u (M * Q) * γ.1) (β.1 * u (M * Q))) (r : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (r' : T.ρ g f ∈ T.exists_base_coordinates_of_galois_stable_line A) :
    Ψ (T.ρ g f) = T.ρ g' (Ψ f) := by
  have mv := a.2.2 Q A q hA
  have eval_sum_smul_basis : ∀ (t : ℂˣ) x i, T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := fun t x i => (m.map_zeta_ratio_inv_action i t x).trans (by rw [pow_one])
  have adjoint_conjugate_bracket_coordinates : ∀ {x x'}, T.orbit_approximation σ Ψ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => mem_subgroup_space_of_mem_top m i g (le a), a.2.1]
  have com_109 : ∀ x x' w, C.GaloisLevelCompatibility σ (o.pr x) (o.pr x') w → ConjugatePeriodLattice (M * Q) (w (M * Q)) (u (M * Q)) →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.orbit_approximation σ Ψ A x x' := fun x x' w a b e => by
    obtain ⟨s, q⟩ := mv x x' w a b
    obtain ⟨I, n, -⟩ := m.scalar_eq_zero_of_tangent_relation x'
    obtain rfl : s = 1 := Units.ext ((mul_eq_right₀ (left_ne_zero_of_mul (map_mul (T.ev x') _ _ ▸ n))).1
      ((eval_sum_smul_basis s x' _).symm.trans ((adjoint_conjugate_bracket_coordinates q _).trans (e _).symm)))
    rwa [one_smul] at q
  have eg : ∀ g ∈ m.Γ, ∀ x i, T.ev (g • x) (m.z i) = T.ev x (m.z i) := fun g a x i => by rw [← T.eval_smul_transform g (m.z i) x, mem_subgroup_space_of_mem_top m i g a]
  refine sub_eq_zero.1 ((g_of_lefschetz_and_symmetric_operators T).1 _ fun x' => ?_)
  obtain ⟨x', rfl⟩ := MulAction.surjective g' x'
  obtain ⟨_, w, n, b⟩ := fib_100.int_102.exists_conjugate_orbit_preimage local_matrix_mul_vec_mem (T := graded_matrix_ring C) k (Nat.mul_pos M0 q) (lie_word_functional_list.mul_right _) _ (o.im.1.le ⟨x', rfl⟩)
  obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' w n b
  have map_zeta_ratio_inv_action : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [eval_sum_smul_basis, ← adjoint_conjugate_bracket_coordinates q i]
  rw [(o.im.2 x _).2 ⟨Units.map σ.symm.toMonoidHom s⁻¹, rfl⟩] at n
  generalize Units.map σ.symm.toMonoidHom s⁻¹ • x = x at n map_zeta_ratio_inv_action
  rw [map_sub, T.eval_smul_transform, com_109 _ _ w n b map_zeta_ratio_inv_action f r, com_109 (g • x) _ _ (by
    rw [projection_smul_eq_action e, projection_smul_eq_action e']; exact galois_level_compatibility_left_mul ((local_matrix_mul_vec_mem _ (graded_matrix_ring C) _ _ _ _ n).2.2.1 γ (generated_le_of_subset lie_word_functional_list hγ)).2 (generated_le_of_subset lie_word_functional_list hβ)) (by
      rw [period_congruence_iff_map_matrix_eq] at b c ⊢
      rw [map_mul, map_mul, b, ← mul_assoc, ← map_mul, ← c, ← map_mul, mul_assoc, γ.mul_inv, mul_one]) (fun i => by
    rw [eg _ ((recursive_weight_bound is).2 ⟨_, hγ, e⟩), eg _ ((recursive_weight_bound is).2 ⟨_, hβ, e'⟩), map_zeta_ratio_inv_action]) _ r', T.eval_smul_transform, sub_self]

theorem polynomial_valuation_reduction_2 (f670928 : analytic_matrix_data.idempotent_component_hom) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (g_of_lefschetz_and_symmetric_operators : exists_adjoint_weight_projector) (eta_100 : kernel_vector_polynomial_valuation_condition) : valuative_polynomial_bound_1 := fun D C M T o m M0 lie_word_functional_list is => by
  refine valuation_prime_mono (valuation_property_and (smooth_mollifier_commutator_deriv_bound f670928 D) (eta_100 D C M T o m M0 lie_word_functional_list is).2.1) fun p V hp _ ⟨cm, eta_100⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', legendre_parameter, -⟩ := eta_100 lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ y y' u k).1
  have is_compatible_lie_extension := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have entry_condition : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 is_compatible_lie_extension
  have local_pair_relation := Nat.mul_pos M0 entry_condition
  have eventually_one_le_weighted_norm_sq : ∀ {σ y y' u} R, C.GaloisLevelCompatibility σ y y' u → 0 < R → p ^ j ∣ R → FilteredCoefficientConditions V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => conjugate_period_lattice_of_dvd_1 d (tendsto_padic_of_pow_dvd_sub D C _ _ _ _ k z c R r)
  have eventually_residue_span_bound := fun {γ β g g' f} => addition_formula_derivatives (γ := γ) (β := β) (g := g) (g' := g') (f := f) g_of_lefschetz_and_symmetric_operators is M0 lie_word_functional_list k a entry_condition
    (fun g γ h e => (l g).2 ⟨γ, valuation_polynomial_estimate_of_field_hypotheses h, e⟩) legendre_parameter.2.1
  have fx : ∀ f, Ψ f ∈ T.exists_base_coordinates_of_galois_stable_line A ↔ f ∈ T.exists_base_coordinates_of_galois_stable_line A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (recursive_weight_bound is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (recursive_weight_bound is).1 hg'
    obtain ⟨β, hβ, c⟩ := exists_conjugate_period_lattice k local_pair_relation lie_word_functional_list (Dvd.intro _ rfl) hγ
    obtain ⟨b, antilinear_part_eq⟩ := exists_matrix_representative_1 o hβ
    have definable_vector_combination := mul_mem (inv_mem hg') ((recursive_weight_bound is).2 ⟨β, hβ, antilinear_part_eq⟩)
    obtain ⟨s, coordinate_row_pairing, w⟩ := coefficient_property_of_finite_expansion (g := g'⁻¹ * b) legendre_parameter.1 legendre_parameter.2.1 (fun f r => by
      obtain ⟨f, rfl⟩ := Ψ.surjective f
      replace r := (fx f).1 r
      rw [rho_mul_apply, ← eventually_residue_span_bound hγ hβ e antilinear_part_eq c r fun s a => by
        rw [← rho_mul_apply, show s * g = g * (g⁻¹ * s * g) by group, rho_mul_apply, r (g⁻¹ * s * g) (legendre_parameter.2.2.conj_mem' ⟨s, legendre_parameter.2.1 a⟩ a ⟨g, hg⟩)],
        h f r, ← rho_mul_apply, inv_mul_cancel, map_one]; rfl) (o.sec y)
    obtain rfl := inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem (legendre_parameter.2.1 coordinate_row_pairing)) definable_vector_combination) (o.sec y) 1 (by rw [mul_smul, w, inv_smul_smul, one_smul]))
    obtain ⟨t, rfl⟩ : ∃ t, β = γ' * t := ⟨γ'⁻¹ * β, by group⟩
    replace coordinate_row_pairing := (exists_polynomial_separating_point (γ := t) l (by rw [map_mul, antilinear_part_eq, inv_mem_atlas_of_nonzero_value, e', ← inv_mem_atlas_of_nonzero_value, ← map_mul, inv_mul_cancel_left])).1 coordinate_row_pairing
    have d : N * p ^ j ∣ M * (M * N * p ^ j) := ⟨M * M, by ring⟩
    have co := (wf.cyclotomic_exponents_compatible _ _ local_pair_relation d).1
    replace c := conjugate_period_lattice_trans (conjugate_period_lattice_mul co conjugate_period_lattice_refl) (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 d c) (conjugate_period_lattice_mul conjugate_period_lattice_refl (is_symm_congr co)))
    rw [e, e', show pairing_condition_of_abs_det_le _ * exists_factorial_unit_threshold_of_std γ = int_matrix_to_rat _ from (map_mul int_matrix_to_rat _ _).symm, show exists_factorial_unit_threshold_of_std γ' * pairing_condition_of_abs_det_le _ = int_matrix_to_rat _ from (map_mul int_matrix_to_rat _ _).symm]
    refine ⟨?_, uniform_polynomial_criterion_transfer (rational_criterion_of_integral (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) c)) (polynomial_criterion_of_matrix_action (eventually_one_le_weighted_norm_sq _ k is_compatible_lie_extension (Dvd.intro_left _ rfl)) γ'.1 coordinate_row_pairing.2)⟩
    choose Z int_109 using conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 (Dvd.intro _ rfl) c) (conjugate_period_lattice_mul (conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := γ'.1))
      (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) (exists_entry_sub_one_eq_mul coordinate_row_pairing.1))) conjugate_period_lattice_refl)
    exact ⟨0, of Z, Matrix.ext fun s t => by simpa using congrArg (Int.cast : ℤ → ℚ) (int_109 s t)⟩
  · obtain ⟨γ, hγ, e⟩ := (l g).1 h
    obtain ⟨A₁, o₁, f₁⟩ := T.exists_finite_valuation_neighborhood f
    obtain ⟨A₂, o₂, f₂⟩ := T.exists_finite_valuation_neighborhood (T.ρ g f)
    obtain ⟨Q, q, hQ⟩ := (o.op _).1 ((T.up _ m.op.1).2.1 _ ((T.up _ o₁).2.1 _ o₂))
    have q' := Nat.mul_pos q entry_condition
    have d : M * N * p ^ j ∣ M * (Q * (M * N * p ^ j)) := ⟨M * Q, by ring⟩
    have hM := generated_le_of_subset (Dvd.intro _ rfl) hγ.1
    obtain ⟨β, hβ, c⟩ := exists_conjugate_period_lattice k (Nat.mul_pos M0 q') lie_word_functional_list (Dvd.intro _ rfl) hM
    obtain ⟨b, antilinear_part_eq⟩ := exists_matrix_representative_1 o hβ
    exact Ψ.injective ((addition_formula_derivatives g_of_lefschetz_and_symmetric_operators is M0 lie_word_functional_list k a q' (fun g γ h => hQ g γ (generated_le_of_subset (Dvd.intro _ rfl) h)) inf_le_left hM hβ e antilinear_part_eq c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, mem_transport_of_congruent d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (eventually_one_le_weighted_norm_sq _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, antilinear_part_eq⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := generated_le_of_subset (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := exists_conjugate_period_lattice k' local_pair_relation lie_word_functional_list (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := exists_matrix_representative_1 o hγ
    have := r g ((l g).2 ⟨γ, mem_transport_of_congruent (Dvd.intro_left _ rfl) (wf.inv _ local_pair_relation).1 c (eventually_one_le_weighted_norm_sq _ k local_pair_relation ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← eventually_residue_span_bound hγ hM eg e (period_congruence_reverse (wf.inv _ local_pair_relation).1 (wf.inv _ local_pair_relation).2 c) r (this.symm ▸ r), this]
end finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds
