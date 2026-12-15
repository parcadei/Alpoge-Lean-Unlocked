import P.MemAndValuationLtOneOfSpecialization_M09867
import P.MemPeriodLatticeIff_M92043
import P.AnalyticImmersionAlgebraicDependence_M86822
import P.MemAdjointIffLatticePair_M02552

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71

open ComplexArithmetic.K is_dependent_over_set Eff_100

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {m g k : ℕ} {c : AffineRatioCover A.X (Fin m)}
  {u : (Fin g → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))}

theorem period_cover_specialization (Z : PeriodCoverData c u k)
    (period : ∀ l, Z.cover l = 0 → ∀ a, mem_and_valuation_lt_one_of_specialization Z (a + l) = ex (256 * sym a l) • mem_and_valuation_lt_one_of_specialization Z a)
    (integral_of_derivation_valuation_bounds : ∀ i, DifferentiablePointGerm Z.Ω 256 fun a => mem_and_valuation_lt_one_of_specialization Z a i) (ne : ∀ a, (fun p => mem_and_valuation_lt_one_of_specialization Z a (.inl p)) ≠ 0)
    {v : finite_coordinate_type g m → ℂ} (wed_100 : v ≠ 0)
    (h : ∀ P : MvPolynomial (finite_coordinate_type g m) ℂ, (∀ a (c : ℂ), MvPolynomial.eval (c • mem_and_valuation_lt_one_of_specialization Z a) P = 0) →
      MvPolynomial.eval v P = 0) :
    ∃ (a : V (Fin g)) (c : ℂ), v = c • mem_and_valuation_lt_one_of_specialization Z a := by
  classical
  obtain ⟨R, hR⟩ := Z.exi_130.exists_continuous_linear_equiv_uniformization
  choose f hf e using integral_of_derivation_valuation_bounds
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin g → ℂ) → finite_coordinate_type g m → ℂ, ∀ z i, ψ z i = f i z := ⟨_, fun _ _ => rfl⟩
  have h_loc_16586 : Differentiable ℂ ψ := differentiable_pi.2 fun i => by
    simpa only [hψ] using hf i
  have value (a : V (Fin g)) :
      mem_and_valuation_lt_one_of_specialization Z a = ex (((256 : ℝ) : ℂ) * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Z.Ω a)) • ψ (R a) := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hψ, hR]
    exact e i a
  have theta (z : Fin g → ℂ) (b : FiniteRelationWitnesses (Fin g) 4) : ψ z (.inr b) = weierstrass_root_parameters 4 Z.Ω ((4 : ℂ) • z) b := by
    obtain ⟨a, rfl⟩ := R.surjective z
    have h2 : exi_110 4 Z.Ω (4 • a) =
        ex (((256 : ℝ) : ℂ) * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Z.Ω a)) • weierstrass_root_parameters 4 Z.Ω ((4 : ℂ) • eve_101 Z.Ω a) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Z.exi_130.four_tuple_congr, Prod.smul_fst, valuation_estimate_smul, scale_estimate_real_smul]
      congr 2
      · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        push_cast
        ring
    have h1 := congrFun (value a) (.inr b)
    rw [Pi.smul_apply, smul_eq_mul, mem_and_valuation_lt_one_of_specialization, Sum.elim_inr, h2, Pi.smul_apply, smul_eq_mul] at h1
    rw [← hR] at h1
    exact (mul_left_cancel₀ (ex_ne_zero_2 _) h1).symm
  have ne' (z : Fin g → ℂ) : ψ z ≠ 0 := by
    obtain ⟨a, rfl⟩ := R.surjective z
    intro h0
    refine ne a (funext fun p => ?_)
    have h1 := congrFun (value a) (.inl p)
    rw [h0, smul_zero] at h1
    exact h1
  obtain ⟨B, hB, cover⟩ := is_dependent_over_set.exists_compact_lattice_cover (n := Fin g)
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, ψ z = c • ψ w := by
    refine ⟨(fun x => R ((k : ℝ) • x)) '' B, hB.image (R.continuous.comp (continuous_const_smul _)),
      Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨a, rfl⟩ := R.surjective z
    obtain ⟨x, hx, l, hl⟩ := cover ((k : ℝ)⁻¹ • a)
    have ha : (k : ℝ) • x + k • exists_kernel_vector_or_bounded_multiplier l = a := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← smul_add, ← hl, smul_inv_smul₀ k₀]
    have p := period (k • exists_kernel_vector_or_bounded_multiplier l) (Z.exponent l) ((k : ℝ) • x)
    rw [ha, value, value, smul_smul, ← eq_inv_smul_iff₀ (ex_ne_zero_2 _), smul_smul] at p
    exact ⟨_, ⟨x, hx, rfl⟩, _, p⟩
  have E := exists_projective_torus_embedding Z.exi_130 (by decide : Even 4) four_ne_zero
  let π : (finite_coordinate_type g m → ℂ) →L[ℂ] (FiniteRelationWitnesses (Fin g) 4 → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : (fun z => π (ψ z)) = fun z => weierstrass_root_parameters 4 Z.Ω ((4 : ℂ) • z) :=
    funext fun z => funext fun b => theta z b
  have scalar_eq_zero_of_tangent_relation (z : Fin g → ℂ) (_ : z ∈ Set.univ) (t : Fin g → ℂ) (c : ℂ) (ht : fderiv ℂ ψ z t = c • ψ z) : t = 0 := by
    have d1 : HasFDerivAt (fun z => weierstrass_root_parameters 4 Z.Ω ((4 : ℂ) • z))
        ((fderiv ℂ (weierstrass_root_parameters 4 Z.Ω) ((4 : ℂ) • z)).comp ((4 : ℂ) • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
      (E.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (4 : ℂ))
    have d2 : HasFDerivAt (fun z => π (ψ z)) (π.comp (fderiv ℂ ψ z)) z :=
      π.hasFDerivAt.comp z (h_loc_16586 z).hasFDerivAt
    rw [comp] at d2
    have d3 := DFunLike.congr_fun (d1.unique d2) t
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ht, map_smul] at d3
    have h4 := E.projective_derivative_injective ((4 : ℂ) • z) ((4 : ℂ) • t) c (by
      rw [map_smul, d3]
      exact congrArg (c • ·) (congrFun comp z))
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  have cone : Cone Set.univ ψ := ⟨isOpen_univ, isPreconnected_univ,
    analytic_on_nhd_of_differentiable_on_1 isOpen_univ h_loc_16586.differentiableOn, fun z _ => ne' z, compact, scalar_eq_zero_of_tangent_relation⟩
  obtain ⟨z, -, c, hc⟩ := cone.analytic_immersion_algebraic_dependence wed_100 fun P hP => h P fun a c => by
    rw [value, smul_smul]
    exact hP _ trivial _
  obtain ⟨a, rfl⟩ := R.surjective z
  refine ⟨a, c * (ex (((256 : ℝ) : ℂ) * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Z.Ω a)))⁻¹, ?_⟩
  rw [hc, value, smul_smul, mul_assoc, inv_mul_cancel₀ (ex_ne_zero_2 _), mul_one]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71
