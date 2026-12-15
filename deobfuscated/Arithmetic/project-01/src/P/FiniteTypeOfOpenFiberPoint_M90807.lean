import Mathlib
import P.CoefficientBoundOfAlgebraicIndependenc_M37629
import P.DerivEqSubBaseValue_M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.J.PolynomialMatrices_7

open UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups Pointwise

noncomputable section


theorem constant_coeff_eisenstein_four_pow (n : ℕ) : (PowerSeries.coeff 0) (qExpansion 1 ⇑(E₄.pow n)) = 1 := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_zero_eq_constantCoeff,
    map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩, one_pow]

theorem exists_polynomial_in_modular_function : ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ,
    P.natDegree ≤ m ∧ ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (EllipticFunctionArithmetic.modular_function τ) := by
  intro m
  induction m with
  | zero =>
    intro f
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (ModularForm.mcast (b := 0) (by simp) f)
    refine ⟨Polynomial.C c, by simp, fun τ => ?_⟩
    have h := congrFun hc τ
    simp only [coe_mcast, Function.const_apply] at h
    simp [h]
  | succ m ih =>
    intro f
    set c := (PowerSeries.coeff 0) (qExpansion 1 ⇑f) with hc
    let E : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (m + 1)))
    have hlo_107 : ⇑E = ⇑(E₄.pow (3 * (m + 1))) := coe_mcast _ _
    let g : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) := f - c • E
    have hg0 : (PowerSeries.coeff 0) (qExpansion 1 ⇑g) = 0 := by
      have h1 : ⇑g = ⇑f - ⇑(c • E) := rfl
      rw [h1, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (c • E),
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E,
        map_sub, PowerSeries.coeff_smul, hlo_107, constant_coeff_eisenstein_four_pow, smul_eq_mul, mul_one, ← hc, sub_self]
    let g' := CuspForm.discriminantEquiv (ModularForm.toCuspForm g hg0)
    let h' : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) g'
    obtain ⟨P', exists_weighted_homogeneous_monic_relation, hP'⟩ := ih h'
    refine ⟨Polynomial.C c * Polynomial.X ^ (m + 1) + P', ?_, fun τ => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (exists_weighted_homogeneous_monic_relation.trans (Nat.le_succ m)))
      exact Polynomial.natDegree_C_mul_X_pow_le c (m + 1)
    · have hgt : g τ = discriminant τ * h' τ := by
        rw [show h' τ = g' τ from congrFun (coe_mcast _ _) τ,
          ModularForm.discriminant_mul_discriminantEquiv_apply, ModularForm.toCuspForm_apply]
      have hf : f τ = g τ + c * E τ := by
        show f τ = (f τ - c * E τ) + c * E τ
        ring
      have hE : E τ = (EllipticFunctionArithmetic.modular_function τ * discriminant τ) ^ (m + 1) := by
        rw [hlo_107, ModularForm.coe_pow, Pi.pow_apply, EllipticFunctionArithmetic.modular_function_mul_discriminant, ← pow_mul]
      rw [hf, hgt, hP' τ, hE]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring


def coordinate_valuation (n : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![((n + 1 : ℕ) : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of]; positivity)

def directional_data_of_sequence (n : ℕ) : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (coordinate_valuation n)

theorem sequence_matrix_eq_diagonal (n : ℕ) : (directional_data_of_sequence n : Matrix (Fin 2) (Fin 2) ℝ) = !![((n + 1 : ℕ) : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [directional_data_of_sequence, coordinate_valuation, Matrix.GeneralLinearGroup.map]

theorem directional_det_eq_succ (n : ℕ) : ((directional_data_of_sequence n).det : ℝ) = ((n + 1 : ℕ) : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, sequence_matrix_eq_diagonal, Matrix.det_fin_two_of]; ring

theorem directional_det_pos (n : ℕ) : 0 < ((directional_data_of_sequence n).det : ℝ) := by
  rw [directional_det_eq_succ]; positivity

instance app_100 (n : ℕ) : (ConjAct.toConjAct (directional_data_of_sequence n)⁻¹ • 𝒮ℒ).IsArithmetic := by
  have h := Subgroup.IsArithmetic.conj 𝒮ℒ (coordinate_valuation n)⁻¹
  rwa [map_inv] at h

theorem coe_diagonal_action (n : ℕ) (w : ℍ) : ((directional_data_of_sequence n • w : ℍ) : ℂ) = ((n + 1 : ℕ) : ℂ) * (w : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (directional_det_pos n)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, sequence_matrix_eq_diagonal]

theorem upper_half_plane_sigma_eq_self (n : ℕ) (z : ℂ) : UpperHalfPlane.σ (directional_data_of_sequence n) z = z := by
  have h := directional_det_pos n
  rw [Matrix.GeneralLinearGroup.val_det_apply] at h
  simp [UpperHalfPlane.σ, h]

theorem upper_half_plane_denom_eq_one (n : ℕ) (w : ℂ) : UpperHalfPlane.denom (directional_data_of_sequence n) w = 1 := by
  simp [UpperHalfPlane.denom, sequence_matrix_eq_diagonal]

def CyclotomicBaseField (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ 11 * UpperHalfPlane.denom (γ⁻¹ : SL(2, ℤ)) τ ^ (-12 : ℤ)

theorem modular_coset_action_formula {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    quotientFunc (ModularForm.translate f (directional_data_of_sequence n))
        (⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧ :
          𝒮ℒ ⧸ (ConjAct.toConjAct (directional_data_of_sequence n)⁻¹ • 𝒮ℒ).subgroupOf 𝒮ℒ) τ =
      ((⇑f ∣[(12 : ℤ)] directional_data_of_sequence n) ∣[(12 : ℤ)] γ⁻¹) τ := by
  rw [quotientFunc_mk, ModularForm.coe_translate]
  show ((⇑f ∣[(12 : ℤ)] directional_data_of_sequence n) ∣[(12 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹) τ = _
  rw [← map_inv]
  rfl

theorem slash_inverse_weight_twelve {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    ((⇑f ∣[(12 : ℤ)] directional_data_of_sequence n) ∣[(12 : ℤ)] γ⁻¹) τ =
      CyclotomicBaseField n γ τ * f (directional_data_of_sequence n • (γ⁻¹ • τ)) := by
  rw [ModularForm.SL_slash_apply, ModularForm.slash_apply, upper_half_plane_sigma_eq_self, upper_half_plane_denom_eq_one, directional_det_eq_succ, CyclotomicBaseField]
  have h : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_of_pos (by positivity)
  rw [h]
  norm_num
  ring

theorem cyclotomic_factor_ne_zero (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : CyclotomicBaseField n γ τ ≠ 0 := by
  unfold CyclotomicBaseField
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))

abbrev PlaneCurveParametrizationData (n : ℕ) : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct (directional_data_of_sequence n)⁻¹ • 𝒮ℒ

abbrev FilteredSectionBounds (n : ℕ) : Type := 𝒮ℒ ⧸ (PlaneCurveParametrizationData n).subgroupOf 𝒮ℒ

def indexed_polynomial_row : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₄.pow 3)

def weight_twelve_form : ModularForm 𝒮ℒ 12 := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

def NondegenerateThetaFrame (y : ℂ) : ModularForm 𝒮ℒ 12 := indexed_polynomial_row - y • weight_twelve_form

theorem indexed_row_eq_eisenstein_cube (w : ℍ) : indexed_polynomial_row w = E₄ w ^ 3 := by
  have h : ⇑indexed_polynomial_row = ⇑(E₄.pow 3) := ModularForm.coe_mcast _ _
  rw [h, ModularForm.coe_pow, Pi.pow_apply]

theorem discr_eq_discriminant (w : ℍ) : weight_twelve_form w = discriminant w := rfl

theorem theta_frame_eq_discriminant_mul (y : ℂ) (w : ℍ) : NondegenerateThetaFrame y w = discriminant w * (EllipticFunctionArithmetic.modular_function w - y) := by
  have h1 : NondegenerateThetaFrame y w = indexed_polynomial_row w - y * weight_twelve_form w := rfl
  rw [h1, indexed_row_eq_eisenstein_cube, discr_eq_discriminant, ← EllipticFunctionArithmetic.modular_function_mul_discriminant]
  ring

def finite_type_of_open_fiber_point {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ) (q : FilteredSectionBounds n)
    (τ : ℍ) : ℂ :=
  quotientFunc (ModularForm.translate f (directional_data_of_sequence n)) q τ

def modular_section_bounds (n : ℕ) (γ : SL(2, ℤ)) : FilteredSectionBounds n :=
  ⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧

theorem rep (n : ℕ) (q : FilteredSectionBounds n) : ∃ γ : SL(2, ℤ), q = modular_section_bounds n γ := by
  induction q using Quotient.inductionOn with
  | h h =>
    obtain ⟨_, ⟨γ, rfl⟩⟩ := h
    exact ⟨γ, rfl⟩

theorem modular_transform_apply {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    finite_type_of_open_fiber_point f n (modular_section_bounds n γ) τ = CyclotomicBaseField n γ τ * f (directional_data_of_sequence n • (γ⁻¹ • τ)) := by
  unfold finite_type_of_open_fiber_point modular_section_bounds
  rw [modular_coset_action_formula, slash_inverse_weight_twelve]

theorem theta_frame_linear_combination (n : ℕ) (y : ℂ) (q : FilteredSectionBounds n) (τ : ℍ) :
    finite_type_of_open_fiber_point (NondegenerateThetaFrame y) n q τ = finite_type_of_open_fiber_point indexed_polynomial_row n q τ - y * finite_type_of_open_fiber_point weight_twelve_form n q τ := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [modular_transform_apply, modular_transform_apply, modular_transform_apply, theta_frame_eq_discriminant_mul, indexed_row_eq_eisenstein_cube, discr_eq_discriminant, ← EllipticFunctionArithmetic.modular_function_mul_discriminant]
  ring

def modular_polynomial (n : ℕ) (τ : ℍ) : Polynomial ℂ :=
  letI := Fintype.ofFinite (FilteredSectionBounds n)
  ∏ q : FilteredSectionBounds n, (Polynomial.C (finite_type_of_open_fiber_point indexed_polynomial_row n q τ) - Polynomial.C (finite_type_of_open_fiber_point weight_twelve_form n q τ) * Polynomial.X)

theorem translated_norm_eq_polynomial_eval (n : ℕ) (y : ℂ) (τ : ℍ) :
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (NondegenerateThetaFrame y) (directional_data_of_sequence n))) τ = (modular_polynomial n τ).eval y := by
  let _ := Fintype.ofFinite (FilteredSectionBounds n)
  rw [ModularForm.coe_norm, Finset.prod_apply, modular_polynomial, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := theta_frame_linear_combination n y q τ
  unfold finite_type_of_open_fiber_point at h
  rw [h]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, finite_type_of_open_fiber_point]
  ring

theorem nat_degree_section_le (n : ℕ) (τ : ℍ) : (modular_polynomial n τ).natDegree ≤ Nat.card (FilteredSectionBounds n) := by
  let _ := Fintype.ofFinite (FilteredSectionBounds n)
  rw [Nat.card_eq_fintype_card, modular_polynomial]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _q : FilteredSectionBounds n, 1 := Finset.sum_le_sum fun q _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    _ = Fintype.card (FilteredSectionBounds n) := by simp

theorem eval_theta_frame_polynomial (n : ℕ) (y : ℂ) (q : FilteredSectionBounds n) (τ : ℍ) :
    (Polynomial.C (finite_type_of_open_fiber_point indexed_polynomial_row n q τ) - Polynomial.C (finite_type_of_open_fiber_point weight_twelve_form n q τ) * Polynomial.X).eval y =
      finite_type_of_open_fiber_point (NondegenerateThetaFrame y) n q τ := by
  rw [theta_frame_linear_combination]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  ring

theorem exists_modular_function_preimage (n : ℕ) (τ : ℍ) (y : ℂ) :
    (modular_polynomial n τ).eval y = 0 ↔ ∃ γ : SL(2, ℤ), EllipticFunctionArithmetic.modular_function (directional_data_of_sequence n • (γ⁻¹ • τ)) = y := by
  let _ := Fintype.ofFinite (FilteredSectionBounds n)
  rw [modular_polynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, -, hq⟩
    obtain ⟨γ, rfl⟩ := rep n q
    rw [eval_theta_frame_polynomial, modular_transform_apply, theta_frame_eq_discriminant_mul] at hq
    refine ⟨γ, ?_⟩
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd h (cyclotomic_factor_ne_zero n γ τ)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (discriminant_ne_zero _)
      · exact sub_eq_zero.mp h
  · rintro ⟨γ, hγ⟩
    refine ⟨modular_section_bounds n γ, Finset.mem_univ _, ?_⟩
    rw [eval_theta_frame_polynomial, modular_transform_apply, theta_frame_eq_discriminant_mul, hγ, sub_self, mul_zero, mul_zero]

theorem modular_product_ne_zero (n : ℕ) (τ : ℍ) : modular_polynomial n τ ≠ 0 := by
  let _ := Fintype.ofFinite (FilteredSectionBounds n)
  rw [modular_polynomial, Finset.prod_ne_zero_iff]
  intro q _ h
  obtain ⟨γ, rfl⟩ := rep n q
  have h1 : (Polynomial.C (finite_type_of_open_fiber_point indexed_polynomial_row n (modular_section_bounds n γ) τ) -
      Polynomial.C (finite_type_of_open_fiber_point weight_twelve_form n (modular_section_bounds n γ) τ) * Polynomial.X).coeff 1 =
        -finite_type_of_open_fiber_point weight_twelve_form n (modular_section_bounds n γ) τ := by simp
  rw [h, Polynomial.coeff_zero, modular_transform_apply, discr_eq_discriminant] at h1
  exact mul_ne_zero (cyclotomic_factor_ne_zero n γ τ) (discriminant_ne_zero _) (neg_eq_zero.mp h1.symm)

def translated_modular_norm (n : ℕ) (y : ℂ) : ModularForm 𝒮ℒ ((12 * Nat.card (FilteredSectionBounds n) : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring)
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (NondegenerateThetaFrame y) (directional_data_of_sequence n)))

def CoordinateComplexityBounds (n k : ℕ) : Polynomial ℂ := Classical.choose (exists_polynomial_in_modular_function _ (translated_modular_norm n k))

theorem modular_coefficient_eval_formula (n k : ℕ) (τ : ℍ) :
    (modular_polynomial n τ).eval (k : ℂ) = discriminant τ ^ Nat.card (FilteredSectionBounds n) * (CoordinateComplexityBounds n k).eval (EllipticFunctionArithmetic.modular_function τ) := by
  rw [← translated_norm_eq_polynomial_eval]
  have h := (Classical.choose_spec (exists_polynomial_in_modular_function _ (translated_modular_norm n k))).2 τ
  rw [show translated_modular_norm n k τ = _ from congrFun (ModularForm.coe_mcast _ _) τ] at h
  exact h

def projective_residue_value (n : ℕ) : Polynomial (Polynomial ℂ) :=
  ∑ k ∈ Finset.range (Nat.card (FilteredSectionBounds n) + 1),
    Polynomial.C (CoordinateComplexityBounds n k) *
      (Lagrange.basis (Finset.range (Nat.card (FilteredSectionBounds n) + 1)) (fun i : ℕ => (i : ℂ)) k).map
        Polynomial.C

theorem residue_value_eq_eval_div_discriminant (n : ℕ) (τ : ℍ) (y : ℂ) :
    Polynomial.evalEval (EllipticFunctionArithmetic.modular_function τ) y (projective_residue_value n) =
      (modular_polynomial n τ).eval y / discriminant τ ^ Nat.card (FilteredSectionBounds n) := by
  have hΔ : discriminant τ ^ Nat.card (FilteredSectionBounds n) ≠ 0 := pow_ne_zero _ (discriminant_ne_zero τ)
  set R := modular_polynomial n τ * Polynomial.C (discriminant τ ^ Nat.card (FilteredSectionBounds n))⁻¹ with hR
  have exists_weighted_homogeneous_monic_relation : R.degree < ((Finset.range (Nat.card (FilteredSectionBounds n) + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (Polynomial.degree_le_natDegree)
      Polynomial.degree_C_le) ?_
    rw [add_zero]
    exact_mod_cast Nat.lt_succ_of_le (nat_degree_section_le n τ)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range (Nat.card (FilteredSectionBounds n) + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hL := Lagrange.eq_interpolate hinj exists_weighted_homogeneous_monic_relation
  have wed_100 : (fun i : ℕ => R.eval (i : ℂ)) = fun i => (CoordinateComplexityBounds n i).eval (EllipticFunctionArithmetic.modular_function τ) := by
    funext i
    rw [hR, Polynomial.eval_mul, Polynomial.eval_C, modular_coefficient_eval_formula]
    field_simp
  rw [wed_100] at hL
  have h2 : Polynomial.evalEval (EllipticFunctionArithmetic.modular_function τ) y (projective_residue_value n) =
      (Lagrange.interpolate (Finset.range (Nat.card (FilteredSectionBounds n) + 1)) (fun i : ℕ => (i : ℂ))
        fun i => (CoordinateComplexityBounds n i).eval (EllipticFunctionArithmetic.modular_function τ)).eval y := by
    rw [Lagrange.interpolate_apply, projective_residue_value, Polynomial.eval_finsetSum, Polynomial.evalEval,
      Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.eval_map]
  rw [h2, ← hL, hR, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]

theorem modular_polynomial_property : EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨projective_residue_value n, ?_, fun x y => ?_⟩
  · intro h0
    apply modular_product_ne_zero n UpperHalfPlane.I
    refine Polynomial.funext fun y => ?_
    have h := residue_value_eq_eval_div_discriminant n UpperHalfPlane.I y
    rw [h0] at h
    simp only [Polynomial.evalEval, Polynomial.eval_zero] at h
    rw [Polynomial.eval_zero]
    exact (div_eq_zero_iff.mp h.symm).resolve_right
      (pow_ne_zero _ (discriminant_ne_zero _))
  · have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (FilteredSectionBounds n) ≠ 0 :=
      fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
    constructor
    · intro h
      obtain ⟨τ, rfl⟩ := EllipticFunctionArithmetic.J.mutual_dependence_and_separation x
      rw [residue_value_eq_eval_div_discriminant, div_eq_zero_iff, or_iff_left (hΔ τ), exists_modular_function_preimage] at h
      obtain ⟨γ, hγ⟩ := h
      refine ⟨γ⁻¹ • τ, directional_data_of_sequence n • (γ⁻¹ • τ), coe_diagonal_action n _, ?_, hγ.symm⟩
      exact ((EllipticFunctionArithmetic.J.ModularFunctionAnalysis.modular_function_and_discriminant_smul γ⁻¹ τ).1).symm
    · rintro ⟨σ, σ', hσ', rfl, rfl⟩
      rw [residue_value_eq_eval_div_discriminant, div_eq_zero_iff, or_iff_left (hΔ σ), exists_modular_function_preimage]
      refine ⟨1, ?_⟩
      have h1 : directional_data_of_sequence n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
        apply UpperHalfPlane.ext
        rw [inv_one, one_smul, coe_diagonal_action, hσ']
      rw [h1]

end

end EllipticFunctionArithmetic.J.PolynomialMatrices_7

namespace EllipticFunctionArithmetic.J

theorem modular_discriminant_property : EllipticFunctionArithmetic.J.alg_indep_matrix_polynomial_condition := PolynomialMatrices_7.exists_polynomial_in_modular_function

theorem elliptic_polynomial_identity_1 : EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition := PolynomialMatrices_7.modular_polynomial_property

theorem analytic_differential_condition_41 : EllipticFunctionArithmetic.J.orthogonal_projection_differential_condition := ⟨modular_discriminant_property, elliptic_polynomial_identity_1⟩

end EllipticFunctionArithmetic.J
