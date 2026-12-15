import P.ExistsDerivationTestFamily_M49330
import P.SubmoduleGroupProperty_M32229
import P.NormalizedCoordinatesMem_M61083

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : SeparatingFormFamily g q C ⊥} {ψ : Fin m → V (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def period_function_pairing (F G : V (Fin g) → ℂ) (x : V (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem valuation_pairing_formula (F G : V (Fin g) → ℂ) (w : V (Fin g)) :
    trdeg_of_independent_coordinate_polynomials 1 ((2 : ℝ) • w) (period_function_pairing F G) = period_function_pairing (trdeg_of_independent_coordinate_polynomials 1 w F) (trdeg_of_independent_coordinate_polynomials 1 w G) := by
  funext x
  have e : ex ((1 : ℝ) * sym ((2 : ℝ) • w) x) = ex ((1 : ℝ) * sym w ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [ex, ex, ← Complex.exp_nat_mul, sym_smul_left, sym_smul_right_2]
    congr 1
    push_cast
    ring
  simp only [trdeg_of_independent_coordinate_polynomials, period_function_pairing, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem period_pair_smul (a b : ℂ) (F G : V (Fin g) → ℂ) :
    period_function_pairing (a • F) (b • G) = (a * b ^ 3) • period_function_pairing F G := by
  funext x
  simp only [period_function_pairing, Pi.smul_apply, smul_eq_mul]
  ring

private theorem period_transform_half_scale {F : V (Fin g) → ℂ} (hF : DifferentiablePointGerm Ω 1 F) :
    DifferentiablePointGerm Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, valuation_estimate_smul, scale_estimate_real_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem differentiable_point_germ_mul_1 {k k' : ℝ} {F G : V (Fin g) → ℂ} (hF : DifferentiablePointGerm Ω k F) (hG : DifferentiablePointGerm Ω k' G) :
    DifferentiablePointGerm Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, determinant_product_equations_add]
  ring

private theorem theta_values_separated (h : Adj_101 Ω) (p u : V (Fin g)) : DifferentiablePointGerm Ω 1 (period_function_pairing (trdeg_of_independent_coordinate_polynomials 1 p (EvenAutomorphicFunctionConditions Ω)) (trdeg_of_independent_coordinate_polynomials 1 u (EvenAutomorphicFunctionConditions Ω))) ∧
    period_function_pairing (trdeg_of_independent_coordinate_polynomials 1 p (EvenAutomorphicFunctionConditions Ω)) (trdeg_of_independent_coordinate_polynomials 1 u (EvenAutomorphicFunctionConditions Ω)) ≠ 0 := by
  have integral_of_derivation_valuation_bounds (t) := period_transform_half_scale (h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h t)
  have ne (t) : (fun x => trdeg_of_independent_coordinate_polynomials 1 t (EvenAutomorphicFunctionConditions Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 := fun z => h.automorphic_norm_ne_zero (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, trdeg_of_independent_coordinate_polynomials, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (ex_pow_succ_ne_zero _))
  have h₂ := differentiable_point_germ_mul_1 (integral_of_derivation_valuation_bounds u) (integral_of_derivation_valuation_bounds u)
  have h₃ := differentiable_point_germ_mul_1 h₂ (integral_of_derivation_valuation_bounds u)
  have e : period_function_pairing (trdeg_of_independent_coordinate_polynomials 1 p (EvenAutomorphicFunctionConditions Ω)) (trdeg_of_independent_coordinate_polynomials 1 u (EvenAutomorphicFunctionConditions Ω)) = _ * (_ * _ * _) := funext fun x =>
    congrArg (trdeg_of_independent_coordinate_polynomials 1 p (EvenAutomorphicFunctionConditions Ω) ((2 : ℝ)⁻¹ • x) * ·) (pow_three' (trdeg_of_independent_coordinate_polynomials 1 u (EvenAutomorphicFunctionConditions Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num] using differentiable_point_germ_mul_1 (integral_of_derivation_valuation_bounds p) h₃,
    (integral_of_derivation_valuation_bounds p).mul_ne_zero_of_regular h h₃ (ne p) (h₂.mul_ne_zero_of_regular h (integral_of_derivation_valuation_bounds u) ((integral_of_derivation_valuation_bounds u).mul_ne_zero_of_regular h (integral_of_derivation_valuation_bounds u) (ne u) (ne u)) (ne u))⟩

private theorem lattice_translation_factor (h : Adj_101 Ω) (l) (p : V (Fin g)) : trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l) (trdeg_of_independent_coordinate_polynomials 1 p (EvenAutomorphicFunctionConditions Ω)) =
    (ex (2 * sym p (exists_kernel_vector_or_bounded_multiplier l)) * ex (l.1 ⬝ᵥ l.2 : ℤ)) • trdeg_of_independent_coordinate_polynomials 1 p (EvenAutomorphicFunctionConditions Ω) := by
  have e := period_uniformization_comp 1 p (exists_kernel_vector_or_bounded_multiplier l) (EvenAutomorphicFunctionConditions Ω)
  rw [h.lattice_action_eq_sign_smul, valuation_polynomial_smul, ← quadratic_exp_invariant_int_shift] at e
  rw [mul_smul, e, period_uniformization_comp, add_comm p, smul_smul, ← determinant_product_equations_add, sym_skew (exists_kernel_vector_or_bounded_multiplier l)]
  congr 2
  push_cast
  ring

private theorem automorphic_norm_orbit_bound (h : Adj_101 Ω) (t : V (Fin g)) : trdeg_of_independent_coordinate_polynomials 1 t (EvenAutomorphicFunctionConditions Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    period_function_pairing (trdeg_of_independent_coordinate_polynomials 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l) (EvenAutomorphicFunctionConditions Ω)) (trdeg_of_independent_coordinate_polynomials 1 ((4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l) (EvenAutomorphicFunctionConditions Ω))) := by
  obtain ⟨integral_of_derivation_valuation_bounds, ne⟩ := theta_values_separated h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using exists_smul_translate_of_periodic (m := 2) h even_two integral_of_derivation_valuation_bounds fun l => by
    rw [Nat.cast_ofNat, valuation_pairing_formula, lattice_translation_factor h, lattice_translation_factor h, period_pair_smul, pow_three', sym_smul_left,
      sym_smul_left]
    simp only [← determinant_product_equations_add]
    rw [ex_eq_of_sub_even (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), ex_zero_2, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_relation_operators (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (trdeg_of_independent_coordinate_polynomials 1 (t - field_range_le_of_ratios_generate b)) (hc b)
  rw [valuation_polynomial_smul, period_uniformization_comp, sub_add_cancel, smul_smul, ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (ex_pow_succ_ne_zero _)), P, theta_series_translation] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - field_range_le_of_ratios_generate b + exists_kernel_vector_or_bounded_multiplier (up d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t + (4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier ((2 : ℤ) • up d + (-1 : ℤ) • up b)) := by
    rw [weierstrass_p_add, period_pair_smul_1, period_pair_smul_1, integral_generator_mod_prime]
    push_cast
    module
  rw [S, valuation_polynomial_smul, valuation_polynomial_smul, period_uniformization_comp, w, valuation_pairing_formula, period_uniformization_comp, period_uniformization_comp, period_pair_smul]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • up d + (-1 : ℤ) • up b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem evaluate_eisenstein_pair (Q : MvPolynomial (Fin m) ℂ) (x : V (Fin g)) : aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem SeparatingFormFamily.TranslationInvariantForms.scaled_piece_mem_homogeneous_image (s : X.TranslationInvariantForms ψ) (j : ℕ) {t : V (Fin g)}
    (ht : derivation_coordinate_condition X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) : (fun x => trdeg_of_independent_coordinate_polynomials 1 t (EvenAutomorphicFunctionConditions X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.weight_eq_mul_theta_coefficient ht
    have : (fun x => trdeg_of_independent_coordinate_polynomials 1 t (EvenAutomorphicFunctionConditions X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i, isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_ (automorphic_norm_orbit_bound X.exi_130 t)
    rintro _ ⟨l, rfl⟩
    have dual : derivation_coordinate_condition X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l) := fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [sym_smul_left, sym_smul_left, sym_smul_left, sym_lattice_embedding]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [period_function_pairing, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem SeparatingFormFamily.TranslationInvariantForms.exists_homogeneous_dilation_polynomial (s : X.TranslationInvariantForms ψ) (j : ℕ) {F : V (Fin g) → ℂ} (integral_of_derivation_valuation_bounds : DifferentiablePointGerm X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → trdeg_of_independent_coordinate_polynomials 1 ((16 * 2 ^ j) • l) F = F) : ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : V (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, h_mem_2487, -, hY⟩ := X.normalized_coordinates_mem (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := submodule_group_property _ _ _ _ Y F ⟨h_mem_2487 ▸ integral_of_derivation_valuation_bounds, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ := (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold SeparatingFormFamily.base_estimate_of_norm_transform
      split_ifs with d
      · rw [h_mem_2487]
        refine s.scaled_piece_mem_homogeneous_image j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, sym_smul_left, sym_smul_right_2]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← evaluate_eisenstein_pair]; exact (congrFun e x).symm⟩

theorem SeparatingFormFamily.TranslationInvariantForms.cover_map_eq_of_dvd (s : X.TranslationInvariantForms ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.exists_homogeneous_dilation_polynomial 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end NumberFieldEmbeddings_1
