import P.EncardGeOfShortVector_M94952
import P.MemLatticeIffExistsEmbedding_M39338
import P.ExistsNonzeroGenericPoint_M37638
import P.IntegralOfDerivationValuationBounds_M80050
import P.BoundedParameterExtension_M12610

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M : Equ_100} {A B C : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A}

variable (ε A) in
def ThetaLevelHypotheses (γ : compatible_group_actions K) : Prop := (∀ P : PairedCoreHypotheses.TranslatedThresholdFamily A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def FourierJacobiConditions (γ : compatible_group_actions K) : Prop := ∃ F, DifferentiablePointGerm X.Ω 1 F ∧ (∀ l, π l = 0 → trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (chain_of_injective_reindexing (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (auxiliary_polynomial_substitution_1 a b)) = ε (auxiliary_polynomial_substitution_1 (U a) (U b))

open CategoryTheory in
theorem TorsionUniformization_1.exists_nonarchimedean_approximation [NumberField K] (h : TorsionUniformization_1 A X π) {γ : compatible_group_actions K} (f : ThetaLevelHypotheses A ε γ) : FourierJacobiConditions X π γ := by
  obtain ⟨j, t, hπ⟩ := h.ana_103
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := PairedCoreHypotheses.WittCoordinateLift.map A (i := algebraMap K Alg_100) e rfl
  replace hπ : ∀ a, io (π a) = j (chain_of_injective_reindexing a) := hπ
  have inj : Function.Injective io := PairedCoreHypotheses.point_map_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : BoundedCoefficientFamily A e} (q : n • y = 0) : ∃ P, io P = y :=
    PairedCoreHypotheses.exists_lift_of_torsion (PairedCoreHypotheses.field_condition_of_nat_condition encard_ge_of_short_vector) rfl z q
  have fx (σ : int_106.bou_100 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : int_106.bou_100 (e '' K) →* Module.End ℤ (BoundedCoefficientFamily A e) :=
    { toFun σ := (exists_alg_equiv_of_fixed_values A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => PairedCoreHypotheses.WittCoordinateLift.ext (by
        change PairedCoreHypotheses.specMap_1 (RingHom.id ℂ) ≫ P.derivation_compatibility_of_realizations = _
        simp [PairedCoreHypotheses.specMap_1])
      map_mul' σ τ := LinearMap.ext fun P => PairedCoreHypotheses.WittCoordinateLift.ext (by
        change PairedCoreHypotheses.specMap_1 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.derivation_compatibility_of_realizations =
          PairedCoreHypotheses.specMap_1 (σ.1 : ℂ →+* ℂ) ≫ PairedCoreHypotheses.specMap_1 (τ.1 : ℂ →+* ℂ) ≫ P.derivation_compatibility_of_realizations
        simp [PairedCoreHypotheses.specMap_1]) }
  have admissible_polynomial_family_estimate (σ : int_106.bou_100 (e '' K)) (ν : compatible_group_actions K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := PairedCoreHypotheses.WittCoordinateLift.ext (by
    change PairedCoreHypotheses.specMap_1 (σ.1 : ℂ →+* ℂ) ≫ PairedCoreHypotheses.specMap_1 e ≫ _ =
      PairedCoreHypotheses.specMap_1 e ≫ PairedCoreHypotheses.specMap_1 (ν.1 : Alg_100 →+* Alg_100) ≫ _
    rw [← Category.assoc, ← Category.assoc, PairedCoreHypotheses.exists_dvd_of_box_dimension.spec_map_comp_2, PairedCoreHypotheses.exists_dvd_of_box_dimension.spec_map_comp_2]
    congr 2
    exact RingHom.ext q)
  have ga : J.EquivariantPeriodMap X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.exists_theta_mem_mul_with_smul_identity _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := PairedCoreHypotheses.exists_nonzero_generic_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_compatible_action_of_fixes e (fx σ)
      rw [admissible_polynomial_family_estimate σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.height_bound_of_local_estimates (fx σ)⟩
  obtain ⟨σ, hσ⟩ := exists_complex_aut_extension e γ.1
  have exists_valuation_comparison_family : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := bounded_parameter_extension ga ⟨σ, J.Dua_101.projection_sum_smul_eq_self exists_valuation_comparison_family⟩ (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, admissible_polynomial_family_estimate _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.dyadic_quadratic_valuation_bound.ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := J.Dua_101.conj ga exists_valuation_comparison_family
  obtain rfl := J.Dua_101.integral_realization_unique ga exists_valuation_comparison_family (J.Dua_101.integral_realization_of_pairing exists_valuation_comparison_family a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N is_compatible_lie_extension => ?_⟩
  · rw [reindexing_nsmul, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • chain_of_injective_reindexing a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← reindexing_nsmul, ← hπ, ha, map_zero]
  have exists_square_decomposition_of_quartic : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := exists_compatible_representation_maps (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (exists_square_decomposition_of_quartic _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, chain_of_injective_reindexing (((m : ℚ)⁻¹ • U₁) a) = U (chain_of_injective_reindexing a) := fun a => by
    rw [LinearMap.smul_apply, reindex_smul_2, v₁, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.dyadic_quadratic_valuation_bound.sg.automorphic_norm_ne_zero
    (X.dyadic_quadratic_valuation_bound.sg.integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound.ext_on dense_rat continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat hx
      exact (X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (chain_of_injective_reindexing a) (exists_square_decomposition_of_quartic _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← reindexing_nsmul, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (admissible_polynomial_family_estimate _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [GeometricMatrix.exists_subst_hom_preserving_constant, LinearMap.mk₂_apply] at this
    simp only [map_smul, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2] at this
    rw [← hσ, X.dyadic_quadratic_valuation_bound.ex, X.dyadic_quadratic_valuation_bound.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← sym_chain_eq_substitution,
      ← sym_chain_eq_substitution, v, v]
    convert this using 3 <;> push_cast <;> ring

end finite_place_sum.ControlledFiberMap

end
