import P.GaloisEquivariantOrbitData_M98976
import P.TenVariableDegreeInduction_M89297
import P.ExistsBihomogeneousCoordinates_M66894
import P.MemGeometricRelationIdealIff_M64859
import P.EquivariantAdditionCriterion_M74768
import P.ExistsLatticeReprOfMem_M83603
import P.PadicComplexRealization_M04784
import P.AdmissibleSubobjectAction_M57335
import P.CompatibleLatticeActionLift_M83169

set_option linter.unusedSectionVars false
namespace finite_place_sum.MatrixParameterBounds

open int_106 PairedCoreHypotheses is_dependent_over_set PlaneCurveParametrizationData ComplexArithmetic.K Matrix finite_place_sum.K
variable {g : ℕ} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {L : Equ_100} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : auxiliary_index_type (Fin g) → Alg_100} {Φ : AdmissibleSubobjectAction L (Fin g)}

noncomputable def period_lattice (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l)) fun l l' => by rw [AdjointGeneratingTriple.weierstrass_p_add, scale_estimate_add]).range

theorem reduction_eq_scaled_substitution (h : PadicComplexRealization e Ω c ε θ) (a : auxiliary_index_type (Fin g)) (b : FiniteRelationWitnesses (Fin g) 4) :
    ComplexArithmetic.K.exi_110 4 Ω (chain_of_injective_reindexing a) b = c * e (exists_homogeneous_polynomial_over_algebra 4 ε θ a b) := by
  rw [← DualLieFrames.T.SchemeDifferentials.reindex_reduction_eq, exists_homogeneous_polynomial_over_algebra, exists_homogeneous_polynomial_over_algebra, map_mul, h.ex, h.exists_rational_intertwiner_of_weight_vanishing, mul_left_comm]

theorem weierstrass_root_parameters_eq_ex_mul_theta_value (h : PadicComplexRealization e Ω c ε θ) (a : auxiliary_index_type (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    weierstrass_root_parameters 4 Ω (eve_101 Ω (chain_of_injective_reindexing a)) = t • fun b => e (exists_homogeneous_polynomial_over_algebra 4 ε θ a b) := by
  have k := h.sg.four_tuple_congr 4 (chain_of_injective_reindexing a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (ex_ne_zero_2 _)) fun z : c = 0 => h.sg.reduction_ne_zero_of_even (m := 4) (by decide)
    four_ne_zero (chain_of_injective_reindexing a) (funext fun b => by rw [reduction_eq_scaled_substitution h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (ex_ne_zero_2 _)).2 k.symm).trans (Eq.trans (congrArg _ ?_) (mul_smul _ _ _).symm)⟩
  exact funext (reduction_eq_scaled_substitution h a)

theorem exists_period_preimage (h : Adj_101 Ω) (z : Fin g → ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ period_lattice Ω) :
    ∃ a, eve_101 Ω (chain_of_injective_reindexing a) = z := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem tor (h : PadicComplexRealization e Ω c ε θ) : Gal_100 e (period_lattice Ω) (weierstrass_root_parameters 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.exists_continuous_linear_equiv_uniformization
  obtain ⟨Λ, m, k⟩ := DualLieFrames.T.projective_lattice_embedding_weierstrass h.sg
  obtain rfl : Λ = period_lattice Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((period_lattice Ω).comap (P : V (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.scalar_eq_zero_of_tangent_relation, k.exists_finite_valuation_cover_2, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := exists_period_preimage h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := weierstrass_root_parameters_eq_ex_mul_theta_value h a
  exact ⟨t, _, ht⟩

theorem exists_equivariant_frame_lift (h : PadicComplexRealization e Ω c ε θ) (co : WeightedAutomorphyFactor ε θ Φ) :
    ∃ (A : Abe_100 L) (d u : _) (π : auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g) →+ TranslatedThresholdFamily A),
      AbelianUniformization e A d (period_lattice Ω) (weierstrass_root_parameters 4 Ω) u ∧ (∀ a : auxiliary_index_type (Fin g), WittCoordinateLift.map A e rfl (π a) = u (eve_101 Ω (chain_of_injective_reindexing a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.exists_continuous_linear_equiv_uniformization
  refine compatible_lattice_action_lift (tor h) (.mk' (fun a => eve_101 Ω (chain_of_injective_reindexing a)) fun a b => by
    rw [← scale_estimate_add]
    refine congrArg (eve_101 Ω) ?_
    ext <;> simp [is_dependent_over_set.chain_of_injective_reindexing]) (fun a => ?_) (exists_period_preimage h.sg) IntegralPolynomials_4.exists_local_integral_of_valuation_mem Φ fun τ σ s a a' q => ?_
  · refine (exists_congr fun l => ?_).trans IntegralPolynomials_4.mem_adjoint_representation_iff.symm
    change eve_101 Ω _ = eve_101 Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := weierstrass_root_parameters_eq_ex_mul_theta_value h a
    obtain ⟨t', t0, ht'⟩ := weierstrass_root_parameters_eq_ex_mul_theta_value h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (weierstrass_root_parameters 4 Ω (eve_101 Ω (chain_of_injective_reindexing a)) b) = _ * weierstrass_root_parameters 4 Ω (eve_101 Ω (chain_of_injective_reindexing a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end finite_place_sum.MatrixParameterBounds
