import Mathlib
import P.FiniteTypeOfOpenFiberPoint_M90807
import P.AnalyticImpliesFiniteCondition_M55562

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialReduction_4

open UpperHalfPlane ModularForm EllipticFunctionArithmetic.J.PolynomialMatrices_7
open scoped MatrixGroups Pointwise

noncomputable section

def homogeneous_gradient_estimate (N : ℕ) (γ : SL(2, ℤ)) : ZMod N × ZMod N :=
  (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ZMod N), ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod N))

theorem coe_modular_matrix_1 (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j => (((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) := by
  ext i j
  rfl

theorem map_gl_mem_plane_curve_group (n : ℕ) (δ : SL(2, ℤ))
    (h : ((n + 1 : ℕ) : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) :
    Matrix.SpecialLinearGroup.mapGL ℝ δ ∈ PlaneCurveParametrizationData n := by
  obtain ⟨c, hc⟩ := h
  have dif_105 : (δ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := δ.2
  rw [Matrix.det_fin_two, hc] at dif_105
  let δ' : SL(2, ℤ) := ⟨!![(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
      ((n + 1 : ℕ) : ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1; c, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1],
    by rw [Matrix.det_fin_two_of]; linear_combination dif_105⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  refine ⟨δ', ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_modular_matrix_1, coe_modular_matrix_1, sequence_matrix_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [δ', Matrix.mul_apply, Fin.sum_univ_two, hc] <;> ring

theorem matrix_class_eq_of_gradient_eq (n : ℕ) (γ γ' : SL(2, ℤ)) (h : homogeneous_gradient_estimate (n + 1) γ = homogeneous_gradient_estimate (n + 1) γ') :
    modular_section_bounds n γ = modular_section_bounds n γ' := by
  unfold modular_section_bounds
  refine QuotientGroup.eq.mpr ?_
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← map_inv, ← map_mul]
  apply map_gl_mem_plane_curve_group
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [homogeneous_gradient_estimate, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  rw [← h1, ← h2]
  ring

theorem card_filtered_sections_le (n : ℕ) : Nat.card (FilteredSectionBounds n) ≤ (n + 1) ^ 2 := by
  have hinj : Function.Injective
      (fun q : FilteredSectionBounds n => homogeneous_gradient_estimate (n + 1) (Classical.choose (rep n q))) := by
    intro q q' hq
    calc q = modular_section_bounds n (Classical.choose (rep n q)) := Classical.choose_spec (rep n q)
      _ = modular_section_bounds n (Classical.choose (rep n q')) := matrix_class_eq_of_gradient_eq n _ _ hq
      _ = q' := (Classical.choose_spec (rep n q')).symm
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_zmod] at h
  rw [sq]
  exact h

theorem degree_leading_coeff_const_sub_mul_var (a b : ℂ) (hb : b ≠ 0) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree = 1 ∧
      (Polynomial.C a - Polynomial.C b * Polynomial.X).leadingCoeff = -b := by
  have e : Polynomial.C a - Polynomial.C b * Polynomial.X =
      Polynomial.C (-b) * Polynomial.X + Polynomial.C a := by
    rw [Polynomial.C_neg]; ring
  rw [e]
  exact ⟨Polynomial.natDegree_linear (neg_ne_zero.mpr hb),
    Polynomial.leadingCoeff_linear (neg_ne_zero.mpr hb)⟩

theorem discriminant_section_ne_zero (n : ℕ) (q : FilteredSectionBounds n) (τ : ℍ) : finite_type_of_open_fiber_point weight_twelve_form n q τ ≠ 0 := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [modular_transform_apply, discr_eq_discriminant]
  exact mul_ne_zero (cyclotomic_factor_ne_zero n γ τ) (discriminant_ne_zero _)

theorem specialized_top_coeff_ne_zero (n : ℕ) (τ : ℍ) : (modular_polynomial n τ).coeff (Nat.card (FilteredSectionBounds n)) ≠ 0 := by
  let _ := Fintype.ofFinite (FilteredSectionBounds n)
  have hd : ∀ q : FilteredSectionBounds n, (Polynomial.C (finite_type_of_open_fiber_point indexed_polynomial_row n q τ) - Polynomial.C (finite_type_of_open_fiber_point weight_twelve_form n q τ) *
      Polynomial.X).natDegree = 1 ∧ (Polynomial.C (finite_type_of_open_fiber_point indexed_polynomial_row n q τ) - Polynomial.C (finite_type_of_open_fiber_point weight_twelve_form n q τ) *
      Polynomial.X).leadingCoeff = -finite_type_of_open_fiber_point weight_twelve_form n q τ := fun q => degree_leading_coeff_const_sub_mul_var _ _ (discriminant_section_ne_zero n q τ)
  have eva_108 : ∀ q ∈ (Finset.univ : Finset (FilteredSectionBounds n)), (Polynomial.C (finite_type_of_open_fiber_point indexed_polynomial_row n q τ) -
      Polynomial.C (finite_type_of_open_fiber_point weight_twelve_form n q τ) * Polynomial.X) ≠ 0 := by
    intro q _ h0
    have := (hd q).1
    rw [h0, Polynomial.natDegree_zero] at this
    exact zero_ne_one this
  have exists_weighted_homogeneous_monic_relation : (modular_polynomial n τ).natDegree = Nat.card (FilteredSectionBounds n) := by
    rw [modular_polynomial, Polynomial.natDegree_prod _ _ eva_108, Nat.card_eq_fintype_card]
    simp [fun q => (hd q).1]
  rw [← exists_weighted_homogeneous_monic_relation, Polynomial.coeff_natDegree, modular_polynomial, Polynomial.leadingCoeff_prod,
    Finset.prod_ne_zero_iff]
  intro q _
  rw [(hd q).2]
  exact neg_ne_zero.mpr (discriminant_section_ne_zero n q τ)

theorem coeff_normalized_section (n : ℕ) (τ : ℍ) (i : ℕ) :
    ((projective_residue_value n).coeff i).eval (EllipticFunctionArithmetic.modular_function τ) =
      (modular_polynomial n τ).coeff i * (discriminant τ ^ Nat.card (FilteredSectionBounds n))⁻¹ := by
  have e : (projective_residue_value n).map (Polynomial.evalRingHom (EllipticFunctionArithmetic.modular_function τ)) =
      modular_polynomial n τ * Polynomial.C (discriminant τ ^ Nat.card (FilteredSectionBounds n))⁻¹ := by
    apply Polynomial.funext
    intro y
    rw [Polynomial.map_evalRingHom_eval, residue_value_eq_eval_div_discriminant, Polynomial.eval_mul, Polynomial.eval_C,
      div_eq_mul_inv]
  have := congrArg (fun p => Polynomial.coeff p i) e
  simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_mul_C] at this
  exact this

theorem modular_function_surjective (x : ℂ) : ∃ τ : ℍ, EllipticFunctionArithmetic.modular_function τ = x := EllipticFunctionArithmetic.J.mutual_dependence_and_separation x

theorem exists_nonzero_constant_top_coeff (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ (projective_residue_value n).coeff (Nat.card (FilteredSectionBounds n)) = Polynomial.C c := by
  set p := (projective_residue_value n).coeff (Nat.card (FilteredSectionBounds n))
  have scaled_root_bound : ∀ x : ℂ, p.eval x ≠ 0 := by
    intro x
    obtain ⟨τ, rfl⟩ := modular_function_surjective x
    rw [coeff_normalized_section]
    exact mul_ne_zero (specialized_top_coeff_ne_zero n τ) (inv_ne_zero (pow_ne_zero _ (discriminant_ne_zero τ)))
  have h0 : p.natDegree = 0 := by
    by_contra h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree (fun h' => by rw [h'] at h; exact h rfl)]
      exact_mod_cast h)
    exact scaled_root_bound z (by rw [Polynomial.IsRoot.def] at hz; exact hz)
  refine ⟨p.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
  intro hc
  apply scaled_root_bound 0
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, Polynomial.eval_C]

theorem nat_degree_residue_value_le (n : ℕ) : (projective_residue_value n).natDegree ≤ Nat.card (FilteredSectionBounds n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  apply Polynomial.funext
  intro x
  obtain ⟨τ, rfl⟩ := modular_function_surjective x
  rw [coeff_normalized_section, Polynomial.eval_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (nat_degree_section_le n τ) (by exact_mod_cast hi)),
    zero_mul]

theorem residue_coeff_nat_degree_le (n i : ℕ) : ((projective_residue_value n).coeff i).natDegree ≤ Nat.card (FilteredSectionBounds n) := by
  rw [projective_residue_value, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
  exact (Classical.choose_spec (exists_polynomial_in_modular_function _ (translated_modular_norm n k))).1

theorem residue_zero_iff_complex_relation (n : ℕ) (x y : ℂ) :
    Polynomial.evalEval x y (projective_residue_value n) = 0 ↔ EllipticFunctionArithmetic.complex_polynomial_relation (n + 1) x y := by
  have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (FilteredSectionBounds n) ≠ 0 :=
    fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
  constructor
  · intro h
    obtain ⟨τ, rfl⟩ := EllipticFunctionArithmetic.J.mutual_dependence_and_separation x
    rw [residue_value_eq_eval_div_discriminant, div_eq_zero_iff, or_iff_left (hΔ τ), exists_modular_function_preimage] at h
    obtain ⟨γ, hγ⟩ := h
    refine ⟨γ⁻¹ • τ, directional_data_of_sequence n • (γ⁻¹ • τ), ?_, ?_, hγ.symm⟩
    · exact coe_diagonal_action n _
    · exact ((EllipticFunctionArithmetic.J.ModularFunctionAnalysis.modular_function_and_discriminant_smul γ⁻¹ τ).1).symm
  · rintro ⟨σ, σ', hσ', rfl, rfl⟩
    rw [residue_value_eq_eval_div_discriminant, div_eq_zero_iff, or_iff_left (hΔ σ), exists_modular_function_preimage]
    refine ⟨1, ?_⟩
    have h1 : directional_data_of_sequence n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
      apply UpperHalfPlane.ext
      rw [inv_one, one_smul, coe_diagonal_action, hσ']
    rw [h1]

theorem intermediate_field_relation_1 : AnalyticFieldExtensions_1.EllipticFieldExtensions.intermediate_field_relation_hypothesis := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨c, hc0, hc⟩ := exists_nonzero_constant_top_coeff n
  have exists_weighted_homogeneous_monic_relation : (projective_residue_value n).natDegree = Nat.card (FilteredSectionBounds n) := by
    refine le_antisymm (nat_degree_residue_value_le n) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hc]
    exact Polynomial.C_ne_zero.mpr hc0
  refine ⟨Nat.card (FilteredSectionBounds n), projective_residue_value n * Polynomial.C (Polynomial.C c⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · calc Nat.card (FilteredSectionBounds n) ≤ (n + 1) ^ 2 := card_filtered_sections_le n
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff, exists_weighted_homogeneous_monic_relation, hc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1]
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (nat_degree_residue_value_le n)
  · intro i
    rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (residue_coeff_nat_degree_le n i)
  · intro x y
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C,
      mul_eq_zero, or_iff_left (inv_ne_zero hc0)]
    exact residue_zero_iff_complex_relation n x y

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialReduction_4
