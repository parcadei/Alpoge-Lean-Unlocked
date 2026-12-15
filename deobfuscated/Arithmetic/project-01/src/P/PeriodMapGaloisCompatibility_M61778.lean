import P.ExistsDerivationTestFamily_M49330
import P.UniformBoundOnCompactFlats_M52092
import P.PeriodMatrixMulVecInt_M25111

namespace NumberFieldEmbeddings_1

open private exponential_translation_compatibility continuous_scalar_of_smul_eq from P.PeriodMatrixMulVecInt_M25111
open private integral_matrix_pair_of_congruence from P.ArithmeticSchemeConditionHolds_M46280

section
open Matrix int_106 DualLieFrames DualLieFrames.T is_dependent_over_set ComplexArithmetic.K PlaneCurveParametrizationData PlaneCurveParametrizationData.J PlaneCurveParametrizationData.J.Dua_101 finite_place_sum finite_place_sum.ControlledFiberMap
open GeometricMatrix (polynomial_sum_range_bound series_eval_pair_mem exists_subst_hom_preserving_constant ext_of_scaled_pairings)

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : Equ_100} {e : Alg_100 →+* ℂ} {C : Type} [AddCommGroup C]
  {j : V (Fin g) →+ C} {σ : RingAut ℂ} {φ : int_106.bou_100 (e '' K) →* Module.End ℤ C}

private theorem exists_weighted_bilinear_representation (h : EquivariantPeriodMap Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))) (u : V (Fin g) → FiniteRelationWitnesses (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (weighted_product_bound H (eve_101 Ω a) (eve_101 Ω b)).im) ∧ Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (weighted_product_bound H (eve_101 Ω a) (eve_101 Ω l) + weighted_product_bound H (eve_101 Ω l) (eve_101 Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, projection_sum_smul_eq_self hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (exi_110 4 Ω a b)) = c • u a') ∧ IntegralFieldRealization j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.exists_continuous_linear_equiv_uniformization
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : PeriodPairCorrespondence Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := SmoothMorphisms.exists_lattice_repr_of_mem (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (exists_kernel_vector_or_bounded_multiplier l) = 0 ↔ ‖P.symm (P (exists_kernel_vector_or_bounded_multiplier l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (polynomial_sum_range_bound g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (polynomial_sum_range_bound g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (series_eval_pair_mem i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, projection_sum_smul_eq_self hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have exi_136 {z a} : (z, a) ∈ G ↔ φ ⟨σ, projection_sum_smul_eq_self hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : ConjugatePeriodLattice Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (exists_evaluation_scheme_both_ways h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (exists_evaluation_scheme_both_ways h hσ a).1.elim fun a' k => ⟨P a', exi_136.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [exi_136, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [exi_136, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.integral_of_derivation_valuation_bounds ⟨σ, projection_sum_smul_eq_self hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, aeval_mem_span_of_quotient_span, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := cg.exists_hermitian_quadratic_potential
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (weighted_product_bound H (P a) (P b)).im)
    (fun _ _ _ => by simp [weighted_product_bound, mulVec_add]) (fun _ _ _ => by simp [weighted_product_bound, mulVec_smul])
    (fun _ _ _ => by simp [weighted_product_bound]) fun _ _ _ => by simp [weighted_product_bound]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := definable_formula_exists_arrays 0 0 G.zero_mem
    exact (bihomogeneous_addition_of_orbit_approximation h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : Dua_101.Int j A := fun a ha b hb => (ThetaTransformationLaw.localized_indicator_weight_sub_eq aeval_mem_span_of_quotient_span lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, aeval_mem_span_of_quotient_span.norm_pairing_le_of_orthogonal, fun a b => hP ▸ rfl, aeval_mem_span_of_quotient_span.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ bracket_quadratic_form_le (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => definable_formula_exists_arrays _ a (exi_136.2 (by rw [P.symm_apply_apply, k])), integral_realization_of_pairing hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := eva_104 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨projection_sum_smul_eq_self hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem period_map_galois_compatibility (h : EquivariantPeriodMap Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) {w : V (Fin g) → FiniteRelationWitnesses (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, projection_sum_smul_eq_self hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (exi_110 4 Ω (4 • a) b)) = c • w (4 • a')) :
    IntegralFieldRealization j φ (exists_subst_hom_preserving_constant g) σ := by
  obtain ⟨H, B, u, norm_pairing_le_of_orthogonal, hB, hu, q₁, q₂, pair⟩ := exists_weighted_bilinear_representation h hσ
  obtain ⟨P, hP⟩ := h.sg.exists_continuous_linear_equiv_uniformization
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, nsmul_inv_cast_smul four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (exists_evaluation_scheme_both_ways h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (exi_110 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.reduction_ne_zero_of_even (by decide) four_ne_zero a (funext fun b => by simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c, mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : V (Fin g)) : ℂ := Real.pi * (weighted_product_bound H (eve_101 Ω a) (eve_101 Ω l) + weighted_product_bound H (eve_101 Ω l) (eve_101 Ω l) / 2) -
    Real.pi * Complex.I * (16 * sym a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, sym, weighted_product_bound, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine ext_of_scaled_pairings (A := B) (A' := exists_subst_hom_preserving_constant g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := exponential_translation_compatibility (continuous_scalar_of_smul_eq hu hw ne hc) c₀ (hβ _) (hβ _) (mult (hm _ (series_eval_pair_mem i')))
    (mult (hm _ (series_eval_pair_mem i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • polynomial_sum_range_bound g i = x at key
  generalize 4 • m • polynomial_sum_range_bound g i' = y at key
  have zero (a : V (Fin g)) : sym 0 a = 0 ∧ weighted_product_bound H (eve_101 Ω 0) (eve_101 Ω a) = 0 := ⟨by simp [sym], by simp [← hP, weighted_product_bound]⟩
  simp only [β, zero, AdjointGeneratingTriple.sym_skew (a := y) (b := x), SmoothMorphisms.hermitian_pairing_swap_2 norm_pairing_le_of_orthogonal (eve_101 Ω x) (eve_101 Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * sym x y)
  simp at key
  linarith

end

open ComplexArithmetic.K Matrix Eff_100

variable {K : Equ_100} [NumberField K] {A B : Abe_100 K} {e : Alg_100 →+* ℂ} {g q k m m' : ℕ} {F : Com_100 A e g}
  {F' : Com_100 B e g} {Y : EquivariantAnalyticCover g q m (WittCoordinateLift A (e.comp (algebraMap K Alg_100))) (bou_100 (e '' K))}
  {Y' : EquivariantAnalyticCover g q m' (WittCoordinateLift B (e.comp (algebraMap K Alg_100))) (bou_100 (e '' K))}

theorem Com_100.TranslationInvariantForms.integral_matrix_pair_of_group_action (h : F.TranslationInvariantForms Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ eve_101 Y.cover.Ω a)) (form : F.IsForm_1 Y.cover.Ω N T E) (hχ : equivariant_character_condition χ)
    (s : compatible_group_actions K) : integral_matrix_pair_condition (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : finite_place_sum.ControlledFiberMap.PeriodUniformization (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) Y.cover.Ω Y.cover.map := ⟨F.dim_eq, Y.cover.exi_130,
    ⟨fun a z => DualLieFrames.T.mem_lattice_iff_exists_embedding.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (DualLieFrames.T.mem_lattice_iff_exists_embedding.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter, F.exp, N',
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩, hN', map'⟩
  obtain ⟨φ, ga, h_arg_9296, key⟩ := exists_equivariant_period_action t
  obtain ⟨σ, hσ⟩ := DualLieFrames.T.exists_complex_aut_extension e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : FiniteRelationWitnesses (Fin g) 4 => Y.invariant_spanning_family_criterion.weight_eq_mul_theta_coefficient (t := field_range_le_of_ratios_generate b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [AdjointGeneratingTriple.integral_generator_mod_prime, smul_smul, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_lattice_embedding]
    generalize (AdjointGeneratingTriple.up b).1 ⬝ᵥ l.2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := period_map_galois_compatibility ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.invariant_spanning_family_criterion.isTheta i).1.continuous_of_power_perturbation_bound.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.invariant_spanning_family_criterion.isTheta i).2 l hl) (4 • a), trdeg_of_independent_coordinate_polynomials, ← mul_assoc (ex _), ← AdjointGeneratingTriple.determinant_product_equations_add,
        smul_add, smul_smul, sym_nsmul_left, sym_nsmul_right, sym_nsmul_right, AdjointGeneratingTriple.sym_skew (a := l),
        AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) 0 (by push_cast; ring), AdjointGeneratingTriple.ex_zero_2, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ := Y.conjugate ⟨σ, PlaneCurveParametrizationData.J.Dua_101.projection_sum_smul_eq_self fix⟩ a a' (.trans (WittCoordinateLift.ext ((mor _ _).trans (h_arg_9296 _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [ComplexArithmetic.K.exi_110, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine integral_matrix_pair_of_congruence fun n => (period_pairing_compatibility (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end NumberFieldEmbeddings_1
