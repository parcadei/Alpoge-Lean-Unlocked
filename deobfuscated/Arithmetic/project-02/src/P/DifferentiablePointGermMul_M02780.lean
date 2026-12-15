import P.ComplexCoordinateConditionComp_M23339
import P.ExistsDerivationTestFamily_M33389

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : SeparatingFormFamily g q C ⊥} {ψ : Fin m →
    period_coordinate_space (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def period_function_pairing (F G : period_coordinate_space (Fin g) → ℂ) (x : period_coordinate_space (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem translate_double_pair (F G : period_coordinate_space (Fin g) → ℂ) (w : period_coordinate_space (Fin g)) :
    stable_of_integral_pairing 1 ((2 : ℝ) • w) (period_function_pairing F G) = period_function_pairing (stable_of_integral_pairing 1 w F)
      (stable_of_integral_pairing 1 w G) := by
  funext x
  have e : complex_phase ((1 : ℝ) * real_pairing ((2 : ℝ) • w) x) = complex_phase ((1 : ℝ) * real_pairing w
    ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [complex_phase, complex_phase, ← Complex.exp_nat_mul, real_pairing_smul_left_1, real_pairing_smul_right_2]
    congr 1
    push_cast
    ring
  simp only [stable_of_integral_pairing, period_function_pairing, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem period_pair_smul (a b : ℂ) (F G : period_coordinate_space (Fin g) → ℂ) :
    period_function_pairing (a • F) (b • G) = (a * b ^ 3) • period_function_pairing F G := by
  funext x
  simp only [period_function_pairing, Pi.smul_apply, smul_eq_mul]
  ring

private theorem period_transform_half_scale {F : period_coordinate_space (Fin g) → ℂ} (hF : period_transformation_law Ω 1 F) :
    period_transformation_law Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, complexify_smul, period_map_real_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem differentiable_point_germ_mul_1 {k k' : ℝ} {F G : period_coordinate_space (Fin g) → ℂ} (hF : period_transformation_law Ω k F)
    (hG : period_transformation_law Ω k' G) :
    period_transformation_law Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, complex_phase_add]
  ring

private theorem theta_values_separated (h : is_period_matrix Ω) (p u : period_coordinate_space (Fin g)) :
    period_transformation_law Ω 1 (period_function_pairing (stable_of_integral_pairing 1 p (theta_value_1 Ω))
    (stable_of_integral_pairing 1 u (theta_value_1 Ω))) ∧
    period_function_pairing (stable_of_integral_pairing 1 p (theta_value_1 Ω)) (stable_of_integral_pairing 1 u (theta_value_1 Ω)) ≠ 0 := by
  have integral_of_derivation_valuation_bounds (t) := period_transform_half_scale (h.period_matrix_level_one.stable_of_integral_pairing h t)
  have ne (t) : (fun x => stable_of_integral_pairing 1 t (theta_value_1 Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 :=
    fun z => h.theta_value_ne_zero (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, stable_of_integral_pairing, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (complex_phase_ne_zero _))
  have h₂ := differentiable_point_germ_mul_1 (integral_of_derivation_valuation_bounds u) (integral_of_derivation_valuation_bounds u)
  have h₃ := differentiable_point_germ_mul_1 h₂ (integral_of_derivation_valuation_bounds u)
  have e : period_function_pairing (stable_of_integral_pairing 1 p (theta_value_1 Ω)) (stable_of_integral_pairing 1 u (theta_value_1 Ω)) = _ *
    (_ * _ * _) := funext fun x =>
    congrArg (stable_of_integral_pairing 1 p (theta_value_1 Ω) ((2 : ℝ)⁻¹ • x) * ·)
      (pow_three' (stable_of_integral_pairing 1 u (theta_value_1 Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by
    simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num]
      using differentiable_point_germ_mul_1 (integral_of_derivation_valuation_bounds p) h₃,
    (integral_of_derivation_valuation_bounds p).mul_ne_zero_of_regular h h₃ (ne p) (h₂.mul_ne_zero_of_regular h (integral_of_derivation_valuation_bounds u) ((integral_of_derivation_valuation_bounds u).mul_ne_zero_of_regular h (integral_of_derivation_valuation_bounds u) (ne u)
      (ne u)) (ne u))⟩

private theorem lattice_translate_theta_translate (h : is_period_matrix Ω) (l)
    (p : period_coordinate_space (Fin g)) :
    stable_of_integral_pairing 1 (period_lattice_vector l) (stable_of_integral_pairing 1 p (theta_value_1 Ω)) =
    (complex_phase (2 * real_pairing p (period_lattice_vector l)) * complex_phase (l.1 ⬝ᵥ l.2 : ℤ)) • stable_of_integral_pairing 1 p
      (theta_value_1 Ω) := by
  have e := phase_translate_comp 1 p (period_lattice_vector l) (theta_value_1 Ω)
  rw [h.theta_parity_transformation, period_operator_smul,
    ← complex_phase_eq_neg_one_pow] at e
  rw [mul_smul, e, phase_translate_comp, add_comm p, smul_smul, ← complex_phase_add,
    real_pairing_skew_2 (period_lattice_vector l)]
  congr 2
  push_cast
  ring

private theorem theta_quarter_period_stability (h : is_period_matrix Ω) (t : period_coordinate_space (Fin g)) :
    stable_of_integral_pairing 1 t (theta_value_1 Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    period_function_pairing (stable_of_integral_pairing 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • period_lattice_vector l) (theta_value_1 Ω))
      (stable_of_integral_pairing 1 ((4 : ℝ)⁻¹ • period_lattice_vector l) (theta_value_1 Ω))) := by
  obtain ⟨integral_of_derivation_valuation_bounds, ne⟩ := theta_values_separated h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using period_function_eq_smul_theta (m := 2) h even_two integral_of_derivation_valuation_bounds fun l => by
    rw [Nat.cast_ofNat, translate_double_pair, lattice_translate_theta_translate h,
      lattice_translate_theta_translate h, period_pair_smul, pow_three',
      real_pairing_smul_left_1,
      real_pairing_smul_left_1]
    simp only [← complex_phase_add]
    rw [complex_phase_eq_of_even_shift_1 (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), complex_phase_zero, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_residue_action (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (stable_of_integral_pairing 1 (t - residue_period_coordinates b)) (hc b)
  rw [period_operator_smul, phase_translate_comp, sub_add_cancel, smul_smul,
    ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (complex_phase_ne_zero _)), residue_action_on_period_function, integral_pairing_sum] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - residue_period_coordinates b + period_lattice_vector (integer_series_to_laurent d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t +
    (4 : ℝ)⁻¹ • period_lattice_vector ((2 : ℤ) • integer_series_to_laurent d + (-1 : ℤ) • integer_series_to_laurent b)) := by
    rw [period_lattice_vector_add, period_lattice_vector_zsmul, period_lattice_vector_zsmul,
      residue_vector_eq_inv_smul_period]
    push_cast
    module
  rw [period_translate, period_operator_smul, period_operator_smul,
    phase_translate_comp, w, translate_double_pair, phase_translate_comp,
    phase_translate_comp, period_pair_smul]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • integer_series_to_laurent d + (-1 : ℤ) • integer_series_to_laurent b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem evaluate_eisenstein_pair (Q : MvPolynomial (Fin m) ℂ) (x : period_coordinate_space (Fin g)) :
    aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem SeparatingFormFamily.TranslationInvariantForms.theta_double_pow_mem_homogeneous_image (s : X.TranslationInvariantForms ψ) (j : ℕ)
    {t : period_coordinate_space (Fin g)}
    (ht : derivation_coordinate_condition X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) :
      (fun x => stable_of_integral_pairing 1 t (theta_value_1 X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.theta_coefficient_translation ht
    have : (fun x => stable_of_integral_pairing 1 t (theta_value_1 X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i,
      isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x =>
      (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_
        (theta_quarter_period_stability X.exi_130 t)
    rintro _ ⟨l, rfl⟩
    have dual : derivation_coordinate_condition X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • period_lattice_vector l) :=
      fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [real_pairing_smul_left_1, real_pairing_smul_left_1, real_pairing_smul_left_1,
        real_pairing_period_vectors]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • period_lattice_vector l) (by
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

theorem SeparatingFormFamily.TranslationInvariantForms.exists_homogeneous_dilation_polynomial (s : X.TranslationInvariantForms ψ) (j : ℕ) {F : period_coordinate_space (Fin g) →
    ℂ} (integral_of_derivation_valuation_bounds : period_transformation_law X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → stable_of_integral_pairing 1 ((16 * 2 ^ j) • l) F = F) :
      ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : period_coordinate_space (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, h_mem_2487, -, hY⟩ := X.normalized_coordinates_mem (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := submodule_group_property _ _ _ _ Y F ⟨h_mem_2487 ▸ integral_of_derivation_valuation_bounds, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ :=
    (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold SeparatingFormFamily.base_estimate_of_norm_transform
      split_ifs with d
      · rw [h_mem_2487]
        refine s.theta_double_pow_mem_homogeneous_image j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, real_pairing_smul_left_1, real_pairing_smul_right_2]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← evaluate_eisenstein_pair]; exact (congrFun e x).symm⟩

theorem SeparatingFormFamily.TranslationInvariantForms.cover_map_eq_of_dvd (s : X.TranslationInvariantForms ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.exists_homogeneous_dilation_polynomial 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1 ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : EquivariantAnalyticCover g q m C Γ} {Y' : EquivariantAnalyticCover g q m' C' Γ}

private theorem theta_residue_stability {Ω : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : is_period_matrix Ω)
    (β : paired_residue_indices (Fin g) 2) (l) :
    stable_of_integral_pairing 1 (16 • period_lattice_vector l) (stable_of_integral_pairing 1 (residue_period_coordinates β)
      (theta_value_1 Ω)) = stable_of_integral_pairing 1 (residue_period_coordinates β) (theta_value_1 Ω) := by
  funext x
  obtain ⟨w, hw⟩ := smul_residue_coordinates_mem_lattice β
  have e : 16 • period_lattice_vector l = period_lattice_vector ((16 : ℤ) • l) := by
    rw [period_lattice_vector_zsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [stable_of_integral_pairing, e, theta_translate_lattice_shift h_mem_2487, ← complex_phase_eq_neg_one_pow,
    ← complex_phase_add, ← complex_phase_add, ← mul_assoc, ← complex_phase_add, ← real_pairing_smul_left_1,
    show (2 : ℝ) • residue_period_coordinates β = period_lattice_vector w from hw,
      real_pairing_period_vectors]
  refine (congrArg (· * _)
    ((complex_phase_eq_of_even_shift_1 (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans
    complex_phase_zero)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem EquivariantAnalyticCover.ComplexPeriodMap.cover_integrality_bound {U W : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)}
    (h : Y.ComplexPeriodMap Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : is_period_matrix Ω) (linear : ∀ a,
      period_vector Ω (W a) = T *ᵥ period_vector Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = period_lattice_vector l) {j : ℕ}
    (form : ∀ a b, real_pairing (U a) (U b) + real_pairing (W a) (W b) = 4 ^ j * real_pairing
      a b) :
    ∃ G, Y.paired_label_condition Y' (4 ^ j) (Y.lattice_product_comparison Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (normalized_point_ne_zero h_mem_2487 even_two two_ne_zero 0)
  rw [period_coordinate_eval_eq h_mem_2487] at hβ
  replace hβ : stable_of_integral_pairing 1 (residue_period_coordinates β) (theta_value_1 Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have weight_pairing_identity (a b) :
    real_pairing (r • U a) (r • U b) + real_pairing (r • W a)
    (r • W b) = real_pairing a b := by
    simp only [real_pairing_smul_left_1, real_pairing_smul_right_2, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : period_coordinate_space (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * stable_of_integral_pairing 1 (residue_period_coordinates β) (theta_value_1 Ω)
        (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.invariant_spanning_family_criterion.exists_homogeneous_dilation_polynomial j (F := fun x =>
      Y'.ψ i (r • U x) * stable_of_integral_pairing 1 (residue_period_coordinates β) (theta_value_1 Ω)
        (r • W x)) ?_ fun l hl => ?_
    · have integral_of_derivation_valuation_bounds := period_transformation_law.witt_filtration_finset_prod (k := 1) Y.cover.exi_130 (W := ![Y'.cover.Ω,
        Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, stable_of_integral_pairing 1 (residue_period_coordinates β) (theta_value_1 Ω)])
          (Fin.forall_fin_two.2 ⟨Y'.cover.exi_130, h_mem_2487⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.invariant_spanning_family_criterion.isTheta i).1,
          h_mem_2487.period_matrix_level_one.stable_of_integral_pairing h_mem_2487 _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [period_map_real_smul, linear', smul_mulVec],
          fun a => by simp [period_map_real_smul, linear, smul_mulVec]⟩)
        fun a b => by simpa using weight_pairing_identity a b
      simpa using integral_of_derivation_valuation_bounds
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.invariant_spanning_family_criterion.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (theta_residue_stability h_mem_2487 β l') (r • W x)
      rw [← p, ← p', stable_of_integral_pairing, ArithmeticLinearAlgebra.stable_of_integral_pairing.eq_1 1 (16 • U l),
        ArithmeticLinearAlgebra.stable_of_integral_pairing.eq_1 1 (16 • period_lattice_vector l'), ← weight_pairing_identity, map_add, map_add,
        smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, complex_phase_add]
      ring
  choose Q hQ value using key
  have value' (a i) :
    eval (Y.exists_derivation_test_family a) (Q i) = stable_of_integral_pairing 1 (residue_period_coordinates β) (theta_value_1 Ω)
    (W (16 • a)) * Y'.exists_derivation_test_family (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U,
      mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.derivation_test_ne_zero (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := cover_eq_iff_proportional.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := cover_eq_iff_proportional.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (stable_of_integral_pairing 1 (residue_period_coordinates β) (theta_value_1 Ω) (W (16 • b)) * c'),
      fun i => ?_⟩
    rw [show Y.exists_derivation_test_family a = fun i => c * Y.exists_derivation_test_family b i from funext hc,
      eval_binary_form_smul (hQ i),
      value', hc']
    ring

end NumberFieldEmbeddings_1

end
