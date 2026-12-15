import P.ThetaFourSmulTranslate_M37632
import P.ExistsGeometricBoundOfGenerators_M83991
import P.PeriodCoverSpecialization_M58347
import P.ContinuousLiftOfClosedCone_M10490
import P.DifferentiablePointGermMul_M93021
import P.UniformBoundOnCompactFlats_M52092

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71

open ComplexArithmetic.K is_dependent_over_set Eff_100 CategoryTheory

open private differentiable_point_germ_mul_1 from P.DifferentiablePointGermMul_M93021

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {m g k : ℕ} {c : AffineRatioCover A.X (Fin m)}
  {u : (Fin g → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))}

private theorem differentiable_point_germ_neg {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : DifferentiablePointGerm Ω r F) :
    DifferentiablePointGerm Ω r fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  have hc (x : Fin g → ℝ) : complex_of_rooted_direction_system (-x) = -complex_of_rooted_direction_system x := funext fun i => by simp [complex_of_rooted_direction_system]
  have hp : eve_101 Ω (-a) = -eve_101 Ω a := by simp [eve_101, hc, Matrix.mulVec_neg, add_comm]
  show F (-a) = _
  rw [e (-a), hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

private theorem differentiable_point_germ_one {Ω : Matrix (Fin g) (Fin g) ℂ} : DifferentiablePointGerm Ω 0 fun _ => 1 :=
  ⟨fun _ => 1, differentiable_const _, fun a => by simp [ex]⟩

private theorem differentiable_germ_pow_1 {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : DifferentiablePointGerm Ω r F) (n : ℕ) :
    DifferentiablePointGerm Ω (n * r) fun a => F a ^ n := by
  induction n with
  | zero => simpa using differentiable_point_germ_one
  | succ n ih =>
    convert differentiable_point_germ_mul_1 ih hF using 1
    · push_cast
      ring
    · funext a
      simp [pow_succ]

theorem specialization_differentiable_germ (Z : PeriodCoverData c u k) (i : finite_coordinate_type g m) : DifferentiablePointGerm Z.Ω 256 fun a => mem_and_valuation_lt_one_of_specialization Z a i := by
  rcases i with ⟨p, q⟩ | b
  · have h1 (j : Fin m) := Z.analytic_ball_subalgebra j
    have h2 (j : Fin m) := differentiable_point_germ_neg (Z.analytic_ball_subalgebra j)
    have hp (i : Fin 4 → Fin m) : DifferentiablePointGerm Z.Ω 4 fun a => Z.embedding_comparison_of_local_bounds i a := by
      have := differentiable_point_germ_mul_1 (differentiable_point_germ_mul_1 (h1 (i 0)) (h2 (i 1))) (differentiable_point_germ_mul_1 (h1 (i 2)) (h2 (i 3)))
      norm_num at this
      exact this
    have := differentiable_point_germ_mul_1 (hp p) (differentiable_germ_pow_1 (hp q) 63)
    norm_num at this
    exact this
  · exact theta_four_smul_differentiable Z.exi_130 b

theorem specialization_translate_eq_smul (Z : PeriodCoverData c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (a : V (Fin g)) :
    mem_and_valuation_lt_one_of_specialization Z (a + l) = ex (256 * sym a l) • mem_and_valuation_lt_one_of_specialization Z a := by
  obtain ⟨l', rfl⟩ := Z.kernel l hl
  funext i
  rcases i with ⟨p, q⟩ | b
  · simp only [mem_and_valuation_lt_one_of_specialization, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, embedding_add_period Z hl, mul_pow, ← ex_nat_mul]
    rw [show ((63 : ℕ) : ℂ) * (4 * (sym a (exists_kernel_vector_or_bounded_multiplier l') : ℂ)) = 252 * sym a (exists_kernel_vector_or_bounded_multiplier l') by push_cast; ring]
    rw [show (256 : ℂ) * sym a (exists_kernel_vector_or_bounded_multiplier l') = 4 * sym a (exists_kernel_vector_or_bounded_multiplier l') + 252 * sym a (exists_kernel_vector_or_bounded_multiplier l') by ring, ex_add]
    ring
  · exact congrFun (theta_four_smul_translate Z.exi_130 a l') b

theorem exists_specialization_ne_zero_2 (Z : PeriodCoverData c u k) (a : V (Fin g)) : ∃ p, mem_and_valuation_lt_one_of_specialization Z a (.inl p) ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_embedding_coordinate_ne_zero Z a
  exact ⟨(i, i), by simpa [mem_and_valuation_lt_one_of_specialization] using hi⟩

theorem cover_eq_of_inl_proportional (Z : PeriodCoverData c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ p, mem_and_valuation_lt_one_of_specialization Z a (.inl p) = μ * mem_and_valuation_lt_one_of_specialization Z b (.inl p)) : Z.cover a = Z.cover b := by
  obtain ⟨J, blo_104⟩ := exists_embedding_coordinate_ne_zero Z b
  have h_loc_2793 : Z.embedding_comparison_of_local_bounds J a ≠ 0 := by
    intro z
    obtain ⟨I, hI⟩ := exists_embedding_coordinate_ne_zero Z a
    have e₁ := h (J, J)
    have e₂ := h (I, I)
    simp only [mem_and_valuation_lt_one_of_specialization, Sum.elim_inl, z, zero_mul] at e₁ e₂
    have μ₀ : μ = 0 := by
      rcases mul_eq_zero.1 e₁.symm with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 (mul_eq_zero.1 h' |>.resolve_left blo_104)) blo_104
    rw [μ₀, zero_mul] at e₂
    exact hI (by simpa using e₂)
  refine cover_eq_of_embedding_proportional Z (μ := μ * Z.embedding_comparison_of_local_bounds J b ^ 63 / Z.embedding_comparison_of_local_bounds J a ^ 63) fun I => ?_
  have e := h (I, J)
  simp only [mem_and_valuation_lt_one_of_specialization, Sum.elim_inl] at e
  field_simp
  linear_combination e

theorem automorphism_action_of_fixes_field (Z : PeriodCoverData c u k) {φ : int_106.bou_100 (e '' K) →* Module.End ℤ (WittCoordinateLift A (e.comp (algebraMap K Alg_100)))}
    (mor : ∀ σ P, (φ σ P).derivation_compatibility_of_realizations = specMap_1 (σ.1 : ℂ →+* ℂ) ≫ P.derivation_compatibility_of_realizations) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    {a a' : V (Fin g)} (h : φ ⟨σ, PlaneCurveParametrizationData.J.Dua_101.projection_sum_smul_eq_self hσ⟩ (Z.cover a) = Z.cover a') :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p, σ (mem_and_valuation_lt_one_of_specialization Z a (.inl p)) = μ * mem_and_valuation_lt_one_of_specialization Z a' (.inl p) := by
  have mat_109 {x x'} (h : φ ⟨σ, PlaneCurveParametrizationData.J.Dua_101.projection_sum_smul_eq_self hσ⟩ (Z.cover x) = Z.cover x') : Z.TranslatedFrame σ x x' :=
    (congrArg WittCoordinateLift.derivation_compatibility_of_realizations h).symm.trans (mor _ _)
  have hn : φ ⟨σ, PlaneCurveParametrizationData.J.Dua_101.projection_sum_smul_eq_self hσ⟩ (Z.cover (-a)) = Z.cover (-a') := by rw [map_neg, map_neg, h, map_neg]
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := translated_frame_forms_proportional Z (mat_109 h)
  obtain ⟨κ', h_arg_5761, hκ'⟩ := translated_frame_forms_proportional Z (mat_109 hn)
  refine ⟨(κ * κ') ^ 128, pow_ne_zero _ (mul_ne_zero infinite_place_bounds_1 h_arg_5761), fun p => ?_⟩
  simp only [mem_and_valuation_lt_one_of_specialization, Sum.elim_inl, PeriodCoverData.embedding_comparison_of_local_bounds, map_mul, map_pow, hκ, hκ']
  ring

theorem small_range_convex_hull (Z : PeriodCoverData c u k)
    {φ : int_106.bou_100 (e '' K) →* Module.End ℤ (WittCoordinateLift A (e.comp (algebraMap K Alg_100)))} (ga : PlaneCurveParametrizationData.J.EquivariantPeriodMap Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).derivation_compatibility_of_realizations = specMap_1 (σ.1 : ℂ →+* ℂ) ≫ P.derivation_compatibility_of_realizations) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ w : V (Fin g) → FiniteRelationWitnesses (Fin g) 4 → ℂ, Continuous w ∧
      (∀ l, Z.cover l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a) ∧
      ∀ a a', φ ⟨σ, PlaneCurveParametrizationData.J.Dua_101.projection_sum_smul_eq_self hσ⟩ (Z.cover a) = Z.cover a' →
        ∃ c : ℂ, (fun b => σ (exi_110 4 Z.Ω (4 • a) b)) = c • w (4 • a') := by
  classical
  set τ : int_106.bou_100 (e '' K) := ⟨σ, PlaneCurveParametrizationData.J.Dua_101.projection_sum_smul_eq_self hσ⟩ with hτ
  have pre (a' : V (Fin g)) : ∃ a, φ τ (Z.cover a) = Z.cover a' := by
    obtain ⟨a, _, h⟩ := (PlaneCurveParametrizationData.J.Dua_101.exists_evaluation_scheme_both_ways ga hσ a').2
    exact ⟨a, h⟩
  choose a₀ ha₀ using pre
  choose μ hμ₀ hμ using fun a' => automorphism_action_of_fixes_field Z mor hσ (ha₀ a')
  let J : V (Fin g) → finite_coordinate_type g m → ℂ := fun a' i => (μ a')⁻¹ * σ (mem_and_valuation_lt_one_of_specialization Z (a₀ a') i)
  have h_loc_13429 (a' p) : J a' (.inl p) = mem_and_valuation_lt_one_of_specialization Z a' (.inl p) := by
    simp only [J, hμ, ← mul_assoc, inv_mul_cancel₀ (hμ₀ a'), one_mul]
  have gen (a a') (h : φ τ (Z.cover a) = Z.cover a') : ∃ ν : ℂ, ν ≠ 0 ∧ ∀ i, σ (mem_and_valuation_lt_one_of_specialization Z a i) = ν * J a' i := by
    have hl : Z.cover (a - a₀ a') = 0 := by
      rw [map_sub, sub_eq_zero]
      exact PlaneCurveParametrizationData.J.Dua_101.inj τ (h.trans (ha₀ a').symm)
    refine ⟨σ (ex (256 * sym (a₀ a') (a - a₀ a'))) * μ a', mul_ne_zero ((map_ne_zero σ).2 (ex_ne_zero_2 _)) (hμ₀ a'),
      fun i => ?_⟩
    have e := congrFun (specialization_translate_eq_smul Z hl (a₀ a')) i
    rw [show a₀ a' + (a - a₀ a') = a by abel, Pi.smul_apply, smul_eq_mul] at e
    simp only [J, e, map_mul]
    field_simp [hμ₀ a']
  have h_loc_14295 (l) (hl : Z.cover l = 0) (a') : J (a' + l) = ex (256 * sym a' l) • J a' := by
    have h : φ τ (Z.cover (a₀ (a' + l))) = Z.cover a' := by rw [ha₀, map_add, hl, add_zero]
    obtain ⟨ν, -, hν⟩ := gen _ _ h
    have e₁ (i) : J (a' + l) i = ((μ (a' + l))⁻¹ * ν) * J a' i := by
      change (μ (a' + l))⁻¹ * σ (mem_and_valuation_lt_one_of_specialization Z (a₀ (a' + l)) i) = _
      rw [hν]
      ring
    obtain ⟨p, hp⟩ := exists_specialization_ne_zero_2 Z a'
    have e₂ := e₁ (.inl p)
    rw [h_loc_13429, h_loc_13429, congrFun (specialization_translate_eq_smul Z hl a') (.inl p), Pi.smul_apply, smul_eq_mul] at e₂
    have e₃ : (μ (a' + l))⁻¹ * ν = ex (256 * sym a' l) := (mul_right_cancel₀ hp e₂).symm
    funext i
    rw [e₁, e₃]
    rfl
  let S : Set (finite_coordinate_type g m → ℂ) := ⋂ (P : MvPolynomial (finite_coordinate_type g m) ℂ)
    (_ : ∀ a (c : ℂ), MvPolynomial.eval (c • mem_and_valuation_lt_one_of_specialization Z a) P = 0), {v | MvPolynomial.eval v (P.map (σ : ℂ →+* ℂ)) = 0}
  have ev (y : finite_coordinate_type g m → ℂ) (P : MvPolynomial (finite_coordinate_type g m) ℂ) :
      MvPolynomial.eval (fun i => σ (y i)) (P.map (σ : ℂ →+* ℂ)) = σ (MvPolynomial.eval y P) :=
    (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y P).symm
  have h_loc_2313 (v) : v ∈ S ↔ ∃ (x : V (Fin g)) (d : ℂ), v = fun i => σ (d * mem_and_valuation_lt_one_of_specialization Z x i) := by
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro wed_100
      by_cases v₀ : v = 0
      · exact ⟨0, 0, by rw [v₀]; funext i; simp⟩
      have y₀ : (fun i => σ.symm (v i)) ≠ 0 := fun z => v₀ (funext fun i => by
        simpa using congrArg σ (congrFun z i))
      obtain ⟨x, d, hx⟩ := period_cover_specialization Z (fun l hl a => specialization_translate_eq_smul Z hl a) (specialization_differentiable_germ Z)
        (fun a z => (exists_specialization_ne_zero_2 Z a).elim fun p hp => hp (congrFun z p)) y₀ fun P hP => by
          have e := ev (fun i => σ.symm (v i)) P
          simp only [RingEquiv.apply_symm_apply] at e
          rw [wed_100 P hP] at e
          exact (map_eq_zero_iff _ σ.injective).1 e.symm
      refine ⟨x, d, funext fun i => ?_⟩
      have := congrArg σ (congrFun hx i)
      simpa using this
    · rintro ⟨x, d, rfl⟩ P hP
      rw [show (fun i => σ (d * mem_and_valuation_lt_one_of_specialization Z x i)) = fun i => σ ((d • mem_and_valuation_lt_one_of_specialization Z x) i) from rfl, ev, hP, map_zero]
  have closed : IsClosed S := isClosed_iInter fun P => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  let G : V (Fin g) → ((Fin 4 → Fin m) × (Fin 4 → Fin m)) → ℂ := fun a' p => mem_and_valuation_lt_one_of_specialization Z a' (.inl p)
  let W : V (Fin g) → FiniteRelationWitnesses (Fin g) 4 → ℂ := fun a' b => J a' (.inr b)
  have elim (a') : Sum.elim (G a') (W a') = J a' := funext fun i => by
    rcases i with p | b
    · exact (h_loc_13429 a' p).symm
    · rfl
  have cont : Continuous W := by
    refine continuous_lift_of_closed_cone closed (fun v wed_100 d => ?_) (continuous_pi fun p => (specialization_differentiable_germ Z (.inl p)).continuous_of_power_perturbation_bound)
      (fun a' => ?_) (fun v wed_100 z => ?_) (fun a' v wed_100 => ?_)
    · obtain ⟨x, d', rfl⟩ := (h_loc_2313 v).1 wed_100
      exact (h_loc_2313 _).2 ⟨x, σ.symm d * d', funext fun i => by simp [mul_assoc]⟩
    · rw [elim, h_loc_2313]
      exact ⟨a₀ a', σ.symm (μ a')⁻¹, funext fun i => by simp [J]⟩
    · obtain ⟨x, d, rfl⟩ := (h_loc_2313 v).1 wed_100
      obtain ⟨p, hp⟩ := exists_specialization_ne_zero_2 Z x
      have : d = 0 := by
        have := z p
        simp only [map_mul, mul_eq_zero, map_eq_zero_iff _ σ.injective] at this
        exact this.resolve_right hp
      funext i
      simp [this]
    · obtain ⟨x, d, hx⟩ := (h_loc_2313 _).1 wed_100
      obtain ⟨x', hx'⟩ := ga.mem τ x
      obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := automorphism_action_of_fixes_field Z mor hσ hx'.symm
      have sta_101 : Z.cover a' = Z.cover x' := cover_eq_of_inl_proportional Z (μ := σ d * κ) fun p => by
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hκ] at this
        rw [this]
        ring
      obtain ⟨ν, -, hν⟩ := gen x a' (hx'.symm.trans sta_101.symm)
      have one : σ d * ν = 1 := by
        obtain ⟨p, hp⟩ := exists_specialization_ne_zero_2 Z a'
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hν, h_loc_13429] at this
        exact mul_right_cancel₀ hp (by linear_combination this.symm)
      funext b
      have := congrFun hx (.inr b)
      simp only [Sum.elim_inr, map_mul, hν] at this
      rw [this, ← mul_assoc, one, one_mul]
  refine ⟨fun x => W ((4 : ℝ)⁻¹ • x), cont.comp (continuous_const_smul _), fun l hl a => ?_, fun a a' h => ?_⟩
  · have e : (4 : ℝ)⁻¹ • (a + 4 • l) = (4 : ℝ)⁻¹ • a + l := by
      rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    have s : (256 : ℂ) * sym ((4 : ℝ)⁻¹ • a) l = 16 * sym a (4 • l) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left_2, sym_smul_right]
      push_cast
      ring
    funext b
    simp only [W, e, h_loc_14295 l hl, Pi.smul_apply, smul_eq_mul, s]
  · obtain ⟨ν, -, hν⟩ := gen a a' h
    refine ⟨ν, funext fun b => ?_⟩
    have e : (4 : ℝ)⁻¹ • (4 • a') = a' := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    simp only [Pi.smul_apply, smul_eq_mul, W, e]
    exact hν (.inr b)

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71
