import P.SkewAdjointOfHermitianContraction_M44951
import P.ExistsIntegralAdjointSeparator_M02920
import P.AdEqSumStructureMatrices_M43852

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.PolynomialMatrixSubspaces
open finite_scale_index Matrix finite_scale_index.LT finite_scale_index.LT.A finite_scale_index.L Complex Submodule finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension finite_scale_index.ValuationLinearAlgebra.MinimalPolynomialReduction
variable {F G : Sc} {R : ℕ} {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 U : RootCorootAxioms D.n}

theorem exists_arithmetic_projector_family (g : GradedFractionGenerators F) (r : finite_matrix_family_condition_1 F) (sc : valuation_tuple_of_ad_cube_eq_neg F) (sl : EvenHeightInequalities R D.L) (st : InvariantLieSubalgebra R 𝔱) (o : IntegralValuations.One D 𝔱) :
    ∃ ρ : IntegralValuations.ArithmeticProjectorData D 𝔱, ∀ i, valuation_tuple_equivalent (F (F R)) (ρ.e i) := by
  obtain ⟨ρ⟩ := IntegralValuations.analytic_regularity_holds_2 D 𝔱 o
  have a := o.1.2.1
  have t1 : ∀ h ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∀ j, ρ.e.repr h j ≠ 0 → j.2 = 1 := fun h m j d => by
    have := coefficient_eq_mul_exp ρ.e (f := B D.L (ρ.e (j.1, 1))) (ρ.wt j.1) (l := 0) ((bilinear_form_eq_zero_on_subspace a (ρ.tor _) m).trans (zero_smul _ _).symm) d
    rw [if_pos rfl, sub_eq_zero] at this
    exact Fin.ext (by exact_mod_cast this.symm)
  have t2 : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ valuation_tuple_equivalent (F (F R)) (s • ρ.e i) ∧ (i.2 = 1 → s = 1) := by
    rintro ⟨σ, k⟩
    obtain rfl | n := eq_or_ne k 1
    · have := sc D R 𝔱 sl st (centralizer_eq_self a).ge _ (smul_mem _ I (ρ.tor σ)) (by
        rw [ad_smul_of_comm_ring, smul_pow, I_pow_three, neg_smul]
        refine congrArg (-(I • ·)) (matrix_ext_mul_vec_basis ρ.e fun i => ?_)
        rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        simp only [ρ.wt, mulVec_smul, smul_smul]
        refine congrArg (· • _) ?_
        obtain ⟨τ, k⟩ := i
        split_ifs
        · fin_cases k <;> norm_num
        · simp)
      refine ⟨1, one_ne_zero, fun j => ?_, fun _ => rfl⟩
      have u := is_dependent_over_set_mul g (definable_vector_combination g sl.1) (K.P.dependent_of_quartic_eq_one (z := -I) (definable_vector_combination g sl.1) 1 (by omega)
        (by rw [Nat.cast_one, one_mul, Even.neg_pow (by decide), I_pow_four])) (this j)
      rwa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I, neg_neg] at u
    · obtain ⟨s, s0, s1⟩ := exists_branched_fibers_and_pullback r sl o.1 st (x := ρ.e (σ, k)) (fun m => n (t1 _ m (σ, k) (by simp))) fun h m =>
        (mem_span_singleton.1 (normalized_relation_descent ρ.e (W := (span ℂ {ρ.e (σ, k)}).comap ((B D.L).flip (ρ.e (σ, k)))) fun j d => by
          rw [show j = (j.1, 1) from Prod.ext rfl (t1 h m j d)]
          exact mem_span_singleton.2 ⟨_, (ρ.wt _ _).symm⟩)).imp fun _ => Eq.symm
      exact ⟨s, s0, s1.mono (diagonal_exponent_le_add_one g _), fun z => (n z).elim⟩
  choose s s0 s1 s2 using t2
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (Fin ρ.r × Fin 3) ℂ (complex_coordinate_condition D.n ℂ), ∀ i, e i = s i • ρ.e i :=
    ⟨ρ.e.unitsSMul fun i => Units.mk0 (s i) (s0 i), fun i => Module.Basis.unitsSMul_apply i⟩
  have e1 : ∀ σ, e (σ, 1) = ρ.e (σ, 1) := fun σ => by rw [he, s2 _ rfl, one_smul]
  simp only [← he] at s1
  exact ⟨⟨ρ.r, e, fun i j => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((s1 i j).imp fun P p => ⟨p.1, p.2.2.2⟩),
    fun σ => e1 σ ▸ ρ.tor σ, fun σ i => by rw [e1, he, mulVec_smul, ρ.wt, smul_comm], ρ.ω, ρ.a,
    ⟨ρ.exists_common_valuation_denominator.1, ρ.exists_common_valuation_denominator.2.1, fun i => by rw [he, mulVec_smul, ρ.exists_common_valuation_denominator.2.2, smul_comm]⟩, ρ.J, by simp only [e1]; exact ρ.finite_criterion_of_specialization⟩, s1⟩

theorem integral_family_over_fraction_field (g : domain_vector_condition F G) (r : finite_matrix_family_condition_1 F) (sc : valuation_tuple_of_ad_cube_eq_neg F) : analytic_regularity_1 G := fun D 𝔱 R sd st o => by
  obtain ⟨ρ, s⟩ := exists_arithmetic_projector_family g.1 r sc ⟨sd.1, sd.2.1⟩ st o
  obtain ⟨ω, a, w, c⟩ := exists_integral_adjoint_separator g.1 (contains_special_linear_iterate g.1 sd.1 2) (sd.2.1.1.trans (up g.1 R 0 2)) ρ s
  exact ⟨{ ρ with ω := ω, a := a, exists_common_valuation_denominator := c }, fun i => (s i).mono (g.valuation_le_aeval_pow R 2), w.mono (g.valuation_le_aeval_pow R 5)⟩
end PolynomialMethods.prime_finset_condition_6.PolynomialMatrixSubspaces
