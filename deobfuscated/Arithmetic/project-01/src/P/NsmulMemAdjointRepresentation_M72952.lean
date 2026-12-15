import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.ExistsAlgebraicLiftEx_M23316
import P.ActionTrivialOfFixesTorsion_M27904
import P.ExistsPolynomialRelationsOfIntegral_M24090
import P.ExistsComputableThetaLevel_M05392
import P.IntegralSeriesOfDerivativeUnit_M09020
import P.Alg_M77403
import P.ExistsPreimageOfAlgebraic_M04378
import P.ExNatMul_M73137

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData int_106
noncomputable section
namespace finite_place_sum.K

section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r N : ℕ} {E : ℚ → k} {θ : auxiliary_index_type n → k}
  {U : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n}

theorem nsmul_mem_adjoint_representation {a : auxiliary_index_type n} {m : ℕ} (d : m ∣ N) (h : m • a ∈ NondegenerateAdjointRepresentation n) : N • a ∈ NondegenerateAdjointRepresentation n := by
  obtain ⟨t, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem theta_level_four_galois_action (h : EvenThetaCharacter r E θ) (τ : RingAut k) (A : DualLieFrames.ContinuousAutomorphismLift E θ τ N U)
    (u : ∀ l ∈ NondegenerateAdjointRepresentation n, ∃ l' ∈ NondegenerateAdjointRepresentation n, U l = l + 32 • l') (d : 4 ∣ N) {a : auxiliary_index_type n} (ha : N • a ∈ NondegenerateAdjointRepresentation n)
    (b : FiniteRelationWitnesses n 4) : τ (exists_homogeneous_polynomial_over_algebra 4 E θ a b) = exists_homogeneous_polynomial_over_algebra 4 E θ (U a) b := by
  have m := MonomialExpansion.smul_coordinate_mem four_ne_zero b
  have m₁ : N • (4 • a) ∈ NondegenerateAdjointRepresentation n := by
    rw [smul_comm]
    exact nsmul_mem ha 4
  have m₂ := nsmul_mem_adjoint_representation d m
  obtain ⟨l, hl, e⟩ := u _ m
  have e' : U (exists_coordinate_slice_degree_lt_three b) = exists_coordinate_slice_degree_lt_three b + 8 • l := nsmul_right_injective four_ne_zero (by
    simp only [← map_nsmul, e, smul_add, smul_smul, Nat.reduceMul])
  obtain ⟨s, t, hs, ht⟩ := IntegralPolynomials_4.adjoint_pairings_integral m hl
  rw [exists_homogeneous_polynomial_over_algebra, exists_homogeneous_polynomial_over_algebra, map_mul, (A.2 _ m₂).2 _ m₁, (A.2 _ (by rw [smul_add]; exact add_mem m₁ m₂)).1, map_add,
    e', ← add_assoc, map_nsmul, h.eve_101 _ _ (nsmul_mem hl 8), ← mul_assoc, ← h.add,
    ← mul_one (E (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (4 • U a))), ← MonomialExpansion.character_double_eq_one h (32 * t + s), ← h.add]
  congr 2
  generalize U a = x, exists_coordinate_slice_degree_lt_three b = y at hs ⊢
  push_cast
  rw [← hs, ← ht]
  simp only [auxiliary_polynomial_substitution_1, ← Nat.cast_smul_eq_nsmul ℚ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm l.1 x.2, dotProduct_comm l.2 x.1]
  push_cast
  ring

theorem exists_theta_power_representative (h : EvenThetaCharacter r E θ) (z : N ≠ 0) {a : auxiliary_index_type n} (ha : N • a ∈ NondegenerateAdjointRepresentation n) :
    ∃ b : FiniteRelationWitnesses n N, θ a ^ (2 * N) = θ (exists_coordinate_slice_degree_lt_three b) ^ (2 * N) := by
  obtain ⟨b, hb⟩ := PolynomialSystems.exists_relation_mod_adjoint z ha
  obtain ⟨s, t, hs, ht⟩ := IntegralPolynomials_4.adjoint_pairings_integral (MonomialExpansion.smul_coordinate_mem z b) hb
  refine ⟨b, ?_⟩
  have := MonomialExpansion.prod_character_eq_character_sum_1 h (Finset.range (2 * N)) fun _ => (a - exists_coordinate_slice_degree_lt_three b).1 ⬝ᵥ (a - exists_coordinate_slice_degree_lt_three b).2 + auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (a - exists_coordinate_slice_degree_lt_three b)
  rw [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  conv_lhs => rw [← add_sub_cancel (exists_coordinate_slice_degree_lt_three b) a, h.eve_101 _ _ hb]
  rw [mul_pow, this]
  refine (congrArg (· * _) ((congrArg E ?_).trans (MonomialExpansion.character_double_eq_one h (N * t + s)))).trans (one_mul _)
  push_cast
  rw [← hs, ← ht, MonomialExpansion.auxiliary_substitution_eq_2 (N • exists_coordinate_slice_degree_lt_three b), map_nsmul, LinearMap.smul_apply, ← MonomialExpansion.auxiliary_substitution_eq_2, nsmul_eq_mul]
  ring

end

section
variable {g : ℕ} {e : Alg_100 →+* ℂ} {E : ℚ → Alg_100} {L : Equ_100} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : auxiliary_index_type (Fin g) → Alg_100}

theorem homogeneous_substitution_scaling (h : PadicComplexRealization e Ω c E θ) (a : auxiliary_index_type (Fin g)) (b : FiniteRelationWitnesses (Fin g) 4) :
    ComplexArithmetic.K.exi_110 4 Ω (chain_of_injective_reindexing a) b = c * e (exists_homogeneous_polynomial_over_algebra 4 E θ a b) := by
  rw [← DualLieFrames.T.SchemeDifferentials.reindex_reduction_eq, exists_homogeneous_polynomial_over_algebra, exists_homogeneous_polynomial_over_algebra, map_mul, h.ex, h.exists_rational_intertwiner_of_weight_vanishing, mul_left_comm]

theorem quotient_eq_of_theta_proportional (h : PadicComplexRealization e Ω c E θ) {a a' : auxiliary_index_type (Fin g)} {x : Alg_100}
    (p : exists_homogeneous_polynomial_over_algebra 4 E θ a = x • exists_homogeneous_polynomial_over_algebra 4 E θ a') : (a : auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g)) = a' := by
  obtain ⟨l, hl⟩ := DualLieFrames.T.SchemeDifferentials.inj h.sg (a := chain_of_injective_reindexing a) (a' := chain_of_injective_reindexing a') (c := e x) (funext fun b => by
    rw [Pi.smul_apply, homogeneous_substitution_scaling h, homogeneous_substitution_scaling h, p, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      mul_left_comm])
  refine QuotientAddGroup.eq_iff_sub_mem.2 (IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨l, ?_⟩)
  rw [← sub_eq_iff_eq_add'.2 hl]
  ext <;> simp [chain_of_injective_reindexing]

theorem exists_compatible_torsion_action (h : PadicComplexRealization e Ω c E θ) (k : ∀ (τ : compatible_group_actions L) (N : ℕ), N ≠ 0 → ∃ U, DualLieFrames.ContinuousAutomorphismLift E θ τ.1 N U ∧
    ∀ l ∈ NondegenerateAdjointRepresentation (Fin g), ∃ l' ∈ NondegenerateAdjointRepresentation (Fin g), U l = l + 32 • l') :
    ∃ Φ : AdmissibleSubobjectAction L (Fin g), J.CompatibleTorsionAction E θ Φ ∧ WeightedAutomorphyFactor E θ Φ := by
  have matrix_map_mul_1 := period_matrix_intertwining_2 h
  let P : compatible_group_actions L → auxiliary_index_type (Fin g) → auxiliary_index_type (Fin g) → Prop := fun τ a a' =>
    ∃ c : Alg_100, c ≠ 0 ∧ (fun b => τ.1 (exists_homogeneous_polynomial_over_algebra 4 E θ a b)) = c • exists_homogeneous_polynomial_over_algebra 4 E θ a'
  have one : ∀ τ a a' a'', P τ a a' → (P τ a a'' ↔ (a' : auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g)) = a'') := by
    rintro τ a a' a'' ⟨x, x0, p⟩
    refine ⟨fun ⟨y, _, q⟩ => quotient_eq_of_theta_proportional h (x := x⁻¹ * y) (by
      rw [mul_smul, ← q, p, inv_smul_smul₀ x0]), fun q => ?_⟩
    obtain ⟨y, frame_residual, q'⟩ := IntegralFieldRealization.eve_101 matrix_map_mul_1 matrix_map_mul_1 (a := a') (a' := a') (b := a') (b' := a'')
      ⟨1, one_ne_zero, (one_smul _ _).symm⟩ (by simp) (QuotientAddGroup.eq_iff_sub_mem.1 q.symm)
    exact ⟨x * y, mul_ne_zero x0 frame_residual, by rw [p, q', mul_smul]⟩
  have norm_kronecker_eq_mul : ∀ (τ : compatible_group_actions L) (N : ℕ), N ≠ 0 → ∃ U, DualLieFrames.ContinuousAutomorphismLift E θ τ.1 N U ∧
      ∀ a, N • a ∈ NondegenerateAdjointRepresentation _ → P τ a (U a) := fun τ N z => by
    obtain ⟨U, A, u⟩ := k τ (4 * N) (by omega)
    have up : ∀ {a : auxiliary_index_type (Fin g)}, N • a ∈ NondegenerateAdjointRepresentation _ → (4 * N) • a ∈ NondegenerateAdjointRepresentation _ := nsmul_mem_adjoint_representation (dvd_mul_left N 4)
    exact ⟨U, ⟨A.1, fun a ha => ⟨(A.2 a (up ha)).1, fun b hb => (A.2 a (up ha)).2 b (up hb)⟩⟩,
      fun a ha => ⟨1, one_ne_zero, funext fun b => by
        rw [one_smul]
        exact theta_level_four_galois_action matrix_map_mul_1.affine_map_intertwines τ.1 A u (dvd_mul_right 4 N) (up ha) b⟩⟩
  choose f hf using fun (τ : compatible_group_actions L) (a : auxiliary_index_type (Fin g)) => show ∃ a', P τ a a' by
    obtain ⟨m, m0, hm⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨U, -, u⟩ := norm_kronecker_eq_mul τ m m0
    exact ⟨_, u a hm⟩
  have ex : ∀ τ : compatible_group_actions L, ∃ ψ : AddMonoid.End (auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g)), ∀ a : auxiliary_index_type (Fin g),
      ψ a = f τ a := fun τ => by
    refine ⟨QuotientAddGroup.lift (NondegenerateAdjointRepresentation _) (AddMonoidHom.mk' (fun a => (f τ a : auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g)))
      fun a b => ?_) fun l hl => ?_, fun a => rfl⟩
    · obtain ⟨m, m0, hm⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
      obtain ⟨m', m1, hm'⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem b
      obtain ⟨U, -, u⟩ := norm_kronecker_eq_mul τ (m * m') (mul_ne_zero m0 m1)
      have ha := nsmul_mem_adjoint_representation (dvd_mul_right m m') hm
      have hb := nsmul_mem_adjoint_representation (dvd_mul_left m' m) hm'
      rw [(one _ _ _ _ (hf τ a)).1 (u a ha), (one _ _ _ _ (hf τ b)).1 (u b hb),
        (one _ _ _ _ (hf τ _)).1 (u (a + b) (by rw [smul_add]; exact add_mem ha hb)), map_add]
      rfl
    · obtain ⟨U, A, u⟩ := norm_kronecker_eq_mul τ 1 one_ne_zero
      exact ((one _ _ _ _ (hf τ l)).1 (u l (by rwa [one_smul]))).trans
        ((QuotientAddGroup.eq_zero_iff _).2 (A.1 l hl))
  choose ψ hψ using ex
  have key : ∀ τ (a b : auxiliary_index_type (Fin g)), ψ τ a = b ↔ P τ a b := fun τ a b => by
    rw [hψ, one _ _ _ _ (hf τ a)]
  let Φ : AdmissibleSubobjectAction L (Fin g) :=
    { toFun := ψ
      map_one' := AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact (key 1 a a).2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      map_mul' := fun g g' => AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ψ g' a)
        obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (ψ g b)
        obtain ⟨μ, mu_ne_zero, p⟩ := (key g' a b).1 hb.symm
        obtain ⟨ν, h_loc_2383, q⟩ := (key g b d).1 hd.symm
        refine ((key (g * g') a d).2 ⟨g.1 μ * ν, mul_ne_zero ((map_ne_zero g.1).2 mu_ne_zero) h_loc_2383,
          funext fun i => ?_⟩).trans (hd.trans (congrArg (ψ g) hb))
        change g.1 (g'.1 _) = _
        have p' := congrFun p i
        have q' := congrFun q i
        simp only [Pi.smul_apply, smul_eq_mul] at p' q' ⊢
        rw [p', map_mul, q', mul_assoc] }
  refine ⟨Φ, ⟨fun τ N z => (norm_kronecker_eq_mul τ N z).imp fun U u => ⟨u.1, fun a ha => (key τ _ _).2 (u.2 a ha)⟩,
    fun N z => ?_⟩, fun τ a a' p => (key τ a a').1 p⟩
  classical
  refine ⟨Finset.univ.image fun p : FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) 4 => exists_homogeneous_polynomial_over_algebra 4 E θ (exists_coordinate_slice_degree_lt_three p.1) p.2,
    fun τ t y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨b, hb⟩ := PolynomialSystems.exists_relation_mod_adjoint z (c := a) ((QuotientAddGroup.eq_zero_iff _).1 hy)
  rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
  exact (key τ _ _).2 ⟨1, one_ne_zero, funext fun i => by
    rw [one_smul]
    exact t _ (Finset.mem_image.2 ⟨(b, i), Finset.mem_univ _, rfl⟩)⟩

end

theorem exists_computable_level_dvd_by_eight : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (e : Alg_100 →+* ℂ) (E : ℚ → Alg_100) (L : Equ_100) [NumberField L] (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ)
    (y : FiniteRelationWitnesses (Fin g) (R g) → Alg_100), (∀ t, e (E t) = ex t) → E (1 / R g ^ 2) ∈ L → (∀ b, y b ∈ L) →
    Adj_101 Ω → (∀ b, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) = c * e (y b)) → ∃ (θ : auxiliary_index_type (Fin g) → Alg_100) (Φ : AdmissibleSubobjectAction L (Fin g)),
      TorsionActionCompatibility E θ Φ ∧ PadicComplexRealization e Ω c E θ ∧ WeightedAutomorphyFactor E θ Φ ∧ ∀ b, θ (exists_coordinate_slice_degree_lt_three b) = y b := by
  obtain ⟨R, nat_matrix_to_real, hR⟩ := exists_computable_theta_level
  refine ⟨R, nat_matrix_to_real, fun g => ⟨(hR g).1, (hR g).2.1, fun e E L _ Ω c y hE l₁ l₂ s hy => ?_⟩⟩
  obtain ⟨z, d, k⟩ := hR g
  have c0 : c ≠ 0 := fun c0 => s.reduction_ne_zero_of_even (m := R g) (even_iff_two_dvd.2 ((by decide : 2 ∣ 8).trans d)) z
    (chain_of_injective_reindexing 0) (funext fun b => by
      rw [← DualLieFrames.T.SchemeDifferentials.reindex_reduction_eq, exists_homogeneous_polynomial_over_algebra, smul_zero, zero_add, hy, c0, zero_mul, mul_zero, Pi.zero_apply])
  have hy' : ∀ b, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) / c = e (y b) := fun b => by rw [hy, mul_div_cancel_left₀ _ c0]
  have h₁ : e (E (1 / R g ^ 2)) = ex (1 / R g ^ 2) := by rw [hE]; simp
  have tt := automorphic_norm_of_orbit_approximation s one_ne_zero
  choose θ hθ using fun a : auxiliary_index_type (Fin g) => show ∃ w, e w = EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) / c by
    obtain ⟨m, m0, hm⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨w, hw⟩ : (EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) / c) ^ (2 * m) ∈ e.range := by
      refine mem_range_of_finite_automorphism_orbit ((Set.finite_range
        fun b : FiniteRelationWitnesses (Fin g) m => (EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) / c) ^ (2 * m)).subset ?_)
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨U, A, -⟩ := k Ω c σ s c0 (by rw [← h₁, hσ]) (fun b => by rw [hy', hσ]) m m0
      obtain ⟨b, hb⟩ := exists_theta_power_representative tt m0 (a := U a) (by rw [← map_nsmul]; exact A.1 _ hm)
      refine ⟨b, ?_⟩
      rw [map_pow, (A.2 a hm).1]
      simp only [div_pow, hb]
    refine exists_preimage_of_algebraic_2 e (IsAlgebraic.of_pow (n := 2 * m) (by omega) ?_)
    rw [← hw]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic w).algHom e.toRatAlgHom
  have dyadic_quadratic_valuation_bound : PadicComplexRealization e Ω c E θ := ⟨s, hE, fun a => by rw [hθ, mul_div_cancel₀ _ c0]⟩
  have specialize_coefficients : ∀ b, θ (exists_coordinate_slice_degree_lt_three b) = y b := fun b => e.injective (by rw [hθ, hy'])
  have : Countable Alg_100 := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Alg_100).mono fun x _ =>
    (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)
  obtain ⟨Φ, lc, co⟩ := exists_compatible_torsion_action (L := L) dyadic_quadratic_valuation_bound fun τ N is_compatible_lie_extension => by
    obtain ⟨σ, hσ⟩ := ComplexArithmetic.K.exists_action_comp_embedding e (e.comp τ.1.toRingHom)
    replace hσ : ∀ x, σ (e x) = e (τ.1 x) := hσ
    obtain ⟨U, A, u⟩ := k Ω c σ s c0 (by rw [← h₁, hσ, τ.2 _ l₁])
      (fun b => by rw [hy', hσ, τ.2 _ (l₂ b)]) N is_compatible_lie_extension
    exact ⟨U, ⟨A.1, fun a ha => ⟨e.injective (by rw [← hσ, hθ, hθ]; exact (A.2 a ha).1),
      fun b hb => e.injective (by rw [← hσ, hE, hE]; exact (A.2 a ha).2 b hb)⟩⟩, u⟩
  choose m hm using fun b => show ∃ m, ∀ (p : ℕ) [Fact p.Prime] (ε : Alg_100 →+* PadicAlgCl p), m < p →
      y b ≠ 0 → ‖ε (y b)‖ = 1 by
    by_cases frame_residual : y b = 0
    · exact ⟨0, fun _ _ _ _ n => absurd frame_residual n⟩
    obtain ⟨m, hm⟩ := LocalFieldValuations.eventually_prime_field_condition (M := L) (z := ⟨y b, l₂ b⟩) fun q => frame_residual (congrArg Subtype.val q)
    exact ⟨m, fun p _ ε l _ => hm p l (ε.comp (algebraMap L Alg_100))⟩
  refine ⟨θ, Φ, J.action_trivial_of_fixes_torsion dyadic_quadratic_valuation_bound c0 lc ⟨2 + ∑ b, m b, ?_⟩, dyadic_quadratic_valuation_bound, co, specialize_coefficients⟩
  rintro τ ⟨p, _, ε, l, f⟩ j x hx
  have u : ∀ b, y b ≠ 0 → ‖ε (y b)‖ = 1 := fun b => hm b p ε (by
    have := Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) (Finset.mem_univ b)
    omega)
  refine integral_series_of_derivative_unit (period_matrix_intertwining_2 dyadic_quadratic_valuation_bound) co (by omega) d z (fun b => ?_) f j x hx
  obtain ⟨b', q, n⟩ := (ProjectiveOrbitConditions.exists_polynomial_relations_of_integral h₁ d z ⟨c, Ω, c0, s, hy⟩ 0).1 b
  refine ⟨b', q, ?_⟩
  simp only [specialize_coefficients]
  refine ⟨n, fun b'' => ?_⟩
  rw [u _ n]
  by_cases frame_residual : y b'' = 0
  · simp [frame_residual]
  · exact (u _ frame_residual).le

end finite_place_sum.K

end
