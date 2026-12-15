import P.ExistsSmulEqOfNeZero_M17088
import P.AuxiliarySubstitutionEq_M74774
import P.PolynomialExpressionBoundMapOfMonomial_M35008
import P.ProjCompSmulAdd_M88826
import P.OrbitApproximationOfOrderedFamilyIso_M30758
import P.AffineLieMorphism_M43739

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M L : Equ_100} [NumberField K] [NumberField M] [NumberField L] {A : Abe_100 K} {e : Alg_100 →+* ℂ}
  {ε : ℚ → Alg_100} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type (Fin g)}

theorem PeriodIsogenyData.exists_computable_theta_level (z : PeriodIsogenyData X π W φ l) :
    ∃ c θ, PadicComplexRealization e W c ε θ ∧ ∀ γ : compatible_group_actions K, AffineLieMorphism ε π φ γ → ∀ N : ℕ, N ≠ 0 → ∃ U, DualLieFrames.ContinuousAutomorphismLift ε θ γ.1 N U ∧
      ∀ a, N • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.definable_vector_combination
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ : ∃ (d : ℂ) (G : auxiliary_index_type n → Alg_100), ∀ a, EvenAutomorphicFunctionConditions W (chain_of_injective_reindexing a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.paired_frame_bound_of_det s X.dyadic_quadratic_valuation_bound
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := exists_nonzero_quadratic_slice ⟨s, X.dyadic_quadratic_valuation_bound.ex, y2⟩ 0
  have evr_100 := PolynomialSystems.smul_coordinate_mem two_ne_zero β
  generalize exists_coordinate_slice_degree_lt_three β = b at evr_100 hβ
  have symmetric_shear_conjugation : G b ≠ 0 := fun z => hβ (by simp [algebraic_coordinate_kernel, z])
  obtain ⟨c, θ, dyadic_quadratic_valuation_bound, h_le_4518⟩ : ∃ c θ, PadicComplexRealization e W c ε θ ∧ θ b = 1 := ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.dyadic_quadratic_valuation_bound.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ symmetric_shear_conjugation]⟩, div_self symmetric_shear_conjugation⟩
  have c0 := left_ne_zero_of_mul (exists_nonzero_quadratic_slice dyadic_quadratic_valuation_bound 0).choose_spec
  have t' : EvenThetaCharacter 2 ε θ := EvenThetaCharacter.matrix_bound_of_split_map e.injective (RingHom.id _) c0 (by
    convert automorphic_norm_of_orbit_approximation s two_ne_zero using 2
    exacts [dyadic_quadratic_valuation_bound.ex _, (dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing _).symm])
  obtain ⟨R, r₁, r₂⟩ := orbit_approximation_of_ordered_family_iso iso s X.dyadic_quadratic_valuation_bound.sg
  refine ⟨c, θ, dyadic_quadratic_valuation_bound, fun γ ⟨f, k, com_109, hk⟩ N is_compatible_lie_extension => ?_⟩
  have : Countable Alg_100 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ Alg_100).trans (by simp))
  obtain ⟨σ, hσ⟩ := ComplexArithmetic.K.exists_action_comp_embedding e (e.comp (γ.1 : Alg_100 →+* Alg_100))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.exists_nonarchimedean_approximation f
  have analytic_at_of_local_condition := iso.ne
  obtain ⟨J, blo_104⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [blo_104]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, U' a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have eval_sum_smul_basis := theta_character_sum t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → ∀ a', J • a' ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → γ.1 (ε (auxiliary_polynomial_substitution_1 a a')) = ε (auxiliary_polynomial_substitution_1 (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), eval_sum_smul_basis, eval_sum_smul_basis, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := exists_continuous_linear_extension U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have partial_derivative_relations : ∀ x, ∃ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n, chain_of_injective_reindexing a = exists_kernel_vector_or_bounded_multiplier x := fun x =>
    (IntegralPolynomials_4.exists_preimage_of_is_rat (AdjointGeneratingTriple.is_rat_lattice_embedding x)).imp fun a k => ⟨IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨x, k⟩, k⟩
  have lift_residue_coordinates_2 : 16 * l ∣ J := blo_104 ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := LieDirectSumDecomposition.exists_quartic_duplication_matrix (σ := σ) (m := 16 * l) s s ⟨8 * l, by ring⟩ (r₂ _ X.dyadic_quadratic_valuation_bound.sg.integral_of_derivation_valuation_bounds).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := exists_nonzero_quadratic_slice X.dyadic_quadratic_valuation_bound 0
      obtain ⟨a, ha⟩ := z.exists_theta_mem_mul_with_smul_identity fun _ => exists_coordinate_slice_degree_lt_three β
      refine Function.ne_iff.2 ⟨chain_of_injective_reindexing a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing]
      intro o
      refine k ?_
      rw [algebraic_coordinate_kernel, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := partial_derivative_relations x
      rw [← q, ← reindex_nsmul]
      refine (r₂ _ X.dyadic_quadratic_valuation_bound.sg.integral_of_derivation_valuation_bounds).2 _ fun i => ?_
      obtain ⟨y, p⟩ := IntegralPolynomials_4.mem_adjoint_representation_iff.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by ring, mul_smul, reindex_nsmul, mul_smul, p]
      exact valuation_bound_double_lattice X.dyadic_quadratic_valuation_bound.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := partial_derivative_relations x
      rw [← q, ← reindex_nsmul]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((is_dependent_over_set.NondegenerateAdjointRepresentation _).comap (nsmulAddMonoidHom J)).map polynomial_vector_map.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := partial_derivative_relations x
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_ne_zero two_ne_zero a
      obtain ⟨y, p⟩ := IntegralPolynomials_4.mem_adjoint_representation_iff.1 (fx a (PolynomialSystems.up (by decide) m))
      refine ⟨y, ?_⟩
      rw [AdjointGeneratingTriple.weierstrass_p_add, AdjointGeneratingTriple.period_pair_smul_1, ← p, ← q, Int.cast_ofNat, ← Nat.cast_ofNat (R := ℝ), ← reindex_nsmul,
        ← reindex_add_1, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := partial_derivative_relations x
      obtain ⟨a', m', q'⟩ := partial_derivative_relations x'
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_ne_zero m0 a
      rw [← q, ← q', ← reindex_nsmul] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (IntegralPolynomials_4.chain_reindex_injective ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ := IntegralPolynomials_4.mem_adjoint_representation_iff.1 (mem_adjoint_representation_of_integral_pairing (a := a) fun w n => by
        obtain ⟨j, hj⟩ := PolynomialSystems.auxiliary_substitution_mem m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (PolynomialSystems.up lift_residue_coordinates_2 m) w (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), MonomialExpansion.character_double_eq_one t', map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := exists_int_of_ex_two_mul_eq_one (r := (auxiliary_polynomial_substitution_1 a w : ℚ)) (by
          rw [← map_one e, ← u, dyadic_quadratic_valuation_bound.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, reindex_nsmul, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, EvenAutomorphicFunctionConditions X.Ω (R i (chain_of_injective_reindexing a))) = _ * ∏ i, F (R i (V' (chain_of_injective_reindexing a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (ex (sym (chain_of_injective_reindexing a) (chain_of_injective_reindexing a'))) = ex (sym (V' (chain_of_injective_reindexing a)) (V' (chain_of_injective_reindexing a')))
      rw [hV, hV, substitution_reindex, substitution_reindex, Complex.ofReal_ratCast, Complex.ofReal_ratCast, ← dyadic_quadratic_valuation_bound.ex, ← dyadic_quadratic_valuation_bound.ex,
        hσ, sg a m a' m'])
    (fun x => (partial_derivative_relations x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨exists_coordinate_slice_degree_lt_three β, PolynomialSystems.up lift_residue_coordinates_2 (PolynomialSystems.smul_coordinate_mem m0 β), quadratic_slice_chain β⟩
  have key : ∀ a, J • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) := fun a m => by
    have : σ (EvenAutomorphicFunctionConditions W (chain_of_injective_reindexing a)) = d' * EvenAutomorphicFunctionConditions W (V' (chain_of_injective_reindexing a)) := hd _ ⟨a, m, rfl⟩
    rwa [hV, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, map_mul, hσ, ← mul_assoc] at this
  have com_109 := key b (PolynomialSystems.up (Dvd.dvd.trans ⟨8 * l, by ring⟩ lift_residue_coordinates_2) evr_100)
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry⟩ := exists_adjoint_correction t' two_ne_zero fx evr_100
  rw [twm_100, t'.eve_101 b w tez_100, analytic_tensor_entry, h_le_4518, one_mul, map_one, map_one, mul_one, mul_one] at com_109
  have up : ∀ {a : auxiliary_index_type n}, N • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → J • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := PolynomialSystems.up (blo_104 ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), com_109]

end finite_place_sum.ControlledFiberMap

end
