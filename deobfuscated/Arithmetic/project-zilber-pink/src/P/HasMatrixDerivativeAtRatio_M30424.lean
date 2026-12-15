import P.ExistsAnalyticInverseAdd_M75429

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
variable {g M : ℕ}

abbrev block_sum_equiv (p : right_index_finset g) : WittCoordinateLift g := sym (Pi.single p 1)
def block_matrix_complexity_bound (p : right_index_finset g) (f : Fin g → Fin g → ℂ) : ℂ := ∑ q : Fin g × Fin g, Real.pi * I * block_sum_equiv p q.1 q.2 * f q.1 q.2
theorem padic_complex_valuation_block_matrix {ν : Type} {φ : ν → invariant_forms_submodule g → ℂ} {b : ℕ} (p : right_index_finset g) {f : Fin g → Fin g → invariant_forms_submodule g → ℂ} (h : ∀ i j, PadicComplexValuation φ b (f i j)) :
    PadicComplexValuation φ b fun v => block_matrix_complexity_bound p fun i j => f i j v := PadicComplexValuation.pol_100 _ fun q => (h q.1 q.2).coeff_mul_sub_extremes_mem _
theorem block_bound_add (p : right_index_finset g) (f f' : Fin g → Fin g → ℂ) : block_matrix_complexity_bound p (fun i j => f i j + f' i j) = block_matrix_complexity_bound p f + block_matrix_complexity_bound p f' := by
  simp only [block_matrix_complexity_bound, mul_add, Finset.sum_add_distrib]
theorem block_matrix_bound_sum_mul (p : right_index_finset g) (f : Fin g → Fin g → Fin g → ℂ) (a : Fin g → ℂ) :
    ∑ k, block_matrix_complexity_bound p (f k) * a k = block_matrix_complexity_bound p fun i j => ∑ k, f k i j * a k := by
  simp only [block_matrix_complexity_bound, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
theorem symmetric_pairing_eq_dot_product (p : right_index_finset g) (x y : Fin g → ℂ) :
    block_matrix_complexity_bound p (fun i j => y i * x j + y j * x i) = 2 * Real.pi * I * (x ⬝ᵥ block_sum_equiv p *ᵥ y) := by
  have h : ∀ x y : Fin g → ℂ, block_matrix_complexity_bound p (fun i j => y j * x i) = Real.pi * I * (x ⬝ᵥ block_sum_equiv p *ᵥ y) := fun x y => by
    simp only [block_matrix_complexity_bound, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [block_bound_add, h]
  simp only [mul_comm (y _)]
  rw [h, dotProduct_mulVec y, ← mulVec_transpose, succ_above_approximation, dotProduct_comm]; ring

section
variable (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (hM : RationalMatrixFamilyBounds g M) (p : right_index_finset g) {μ : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ} (f : AnalyticLinearTransform μ) {v : invariant_forms_submodule g} (wed_100 : v ∈ ReductionCompatible g)
include exists_eq_of_mixed_moments eval_sum_smul_basis hM f wed_100
theorem has_matrix_derivative_at_ratio : has_matrix_derivative_at v (vector_action_mul_apply M p v) (fun u => μ 1 u / adjoint_relation_of_local_coordinates M u) (block_matrix_complexity_bound p fun i j => μ (twm_100 M v i j) v / adjoint_relation_of_local_coordinates M v) := by
  simpa only [Pi.one_apply, mul_one, block_matrix_complexity_bound] using symmetric_coordinate_derivative exists_eq_of_mixed_moments f wed_100 eval_sum_smul_basis hM p (one_satisfies_period_condition exists_eq_of_mixed_moments)
theorem exists_normalized_moment_derivative : ∃ d : Fin g → ℂ, (∀ j, has_matrix_derivative_at v (vector_action_mul_apply M p v) (fun u => μ (fun x => x j) u / adjoint_relation_of_local_coordinates M u) (d j)) ∧
    ∀ k, (d ᵥ* (transpose_pair_matrix_mul_self M v)⁻¹) k = block_matrix_complexity_bound p (fun i j => μ (analytic_tensor_entry M v i j k) v / adjoint_relation_of_local_coordinates M v) +
      ((fun l => μ (invariant_form_period M v l) v / adjoint_relation_of_local_coordinates M v) ᵥ* (block_sum_equiv p * (2 * Real.pi * I : ℂ) • transfer_derivation_bounds M v)) k := by
  refine ⟨fun l => block_matrix_complexity_bound p fun i j => μ (fun u => twm_100 M v i j u * u l) v / adjoint_relation_of_local_coordinates M v,
    fun j => symmetric_coordinate_derivative exists_eq_of_mixed_moments f wed_100 eval_sum_smul_basis hM p (bounded_correction_coordinate exists_eq_of_mixed_moments j), fun k => ?_⟩
  have c := fun z i => hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments z) (period_bounded_correction exists_eq_of_mixed_moments M v i)
  have e : ∀ i j, ∑ l, μ (fun u => twm_100 M v i j u * u l) v / adjoint_relation_of_local_coordinates M v * (transpose_pair_matrix_mul_self M v)⁻¹ l k = μ (analytic_tensor_entry M v i j k) v / adjoint_relation_of_local_coordinates M v +
      (transfer_derivation_bounds M v i k * (μ (invariant_form_period M v j) v / adjoint_relation_of_local_coordinates M v) + transfer_derivation_bounds M v j k * (μ (invariant_form_period M v i) v / adjoint_relation_of_local_coordinates M v)) := fun i j => by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
    rw [← exists_transform_norm_le exists_eq_of_mixed_moments f wed_100 (coordinate_correction_bounded exists_eq_of_mixed_moments v i j), ← f.coeff_mul_sub_extremes_mem, ← f.coeff_mul_sub_extremes_mem, ← f.add' (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100) (c _ _) (c _ _),
      ← f.add' (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100) (bounded_analytic_tensor_entry exists_eq_of_mixed_moments v i j k) (period_condition_add exists_eq_of_mixed_moments (c _ _) (c _ _))]
    congr 2; funext u; simp only [twm_100, analytic_tensor_entry]; ring
  refine (block_matrix_bound_sum_mul p (fun l i j => μ (fun u => twm_100 M v i j u * u l) v / adjoint_relation_of_local_coordinates M v) _).trans ?_
  simp only [e]
  rw [block_bound_add, symmetric_pairing_eq_dot_product p _ fun i => transfer_derivation_bounds M v i k, Matrix.mul_smul, vecMul_smul]
  rfl
end

theorem exists_ad_of_derivation : analytic_polynomial_bound_of_conditions := by
  intro exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis tendsto_diagonal_of_uniform g M hM
  have normalized_witness_ratio_conditions := normalized_moment_bounds_automorphic_norm exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring tendsto_diagonal_of_uniform hM
  have weight_valuation_condition_2 := normalized_moment_bounds_of_witnesses exists_eq_of_mixed_moments tendsto_diagonal_of_uniform hM
  have nb : ∀ v ∈ ReductionCompatible g, ∀ᶠ u in 𝓝 v, u ∈ ReductionCompatible g := fun v wed_100 => (exists_eq_of_mixed_moments g).2.2.2.2.1.mem_nhds wed_100
  have ne : ∀ v ∈ ReductionCompatible g, ∀ i j c, EvenAutomorphicFunctionConditions M (eval_product_coeff_relation i + eval_product_coeff_relation j) c 1 v ≠ 0 := fun v wed_100 => ((eval_sum_smul_basis g M hM).2.2 v wed_100).1
  have n1 : ∀ v ∈ ReductionCompatible g, ∀ i, EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some i)) 0 1 v ≠ 0 := fun v wed_100 i => by simpa [eval_product_coeff_relation] using ne v wed_100 (some i) none 0
  have n0 : ∀ v ∈ ReductionCompatible g, adjoint_relation_of_local_coordinates M v ≠ 0 := fun v wed_100 => automorphic_norm_ne_zero_1 eval_sum_smul_basis hM wed_100 0
  have power_bounds_of_rank_le : ∀ v ∈ ReductionCompatible g, (transpose_pair_matrix_mul_self M v).det ≠ 0 := fun v wed_100 => ((eval_sum_smul_basis g M hM).2.2 v wed_100).2.1
  let o : FiniteRelationWitnesses g M := fun _ => ⟨0, hM.localized_indicator_weight_sub_eq⟩
  have exists_uniform_adjoint_residual_bound : ∀ i j, PadicComplexValuation (normalized_coordinate_ratio M) 1 fun v => adjoint_relation_of_local_coordinates M v / EvenAutomorphicFunctionConditions M (eval_product_coeff_relation i + eval_product_coeff_relation j) 0 1 v := fun i j =>
    PadicComplexValuation.exists_complex_lattice_realization (φ := normalized_coordinate_ratio M) (.inr (.inr ((i, j), o)))
  have ist_101 : ∀ i, PadicComplexValuation (normalized_coordinate_ratio M) 1 fun v => adjoint_relation_of_local_coordinates M v / EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some i)) 0 1 v := fun i => by simpa [eval_product_coeff_relation] using exists_uniform_adjoint_residual_bound (some i) none
  have h_mem_2111 : ∀ {μ}, AnalyticLinearTransform μ → ∀ v ∈ ReductionCompatible g, ∀ k, μ (invariant_form_period M v k) v / adjoint_relation_of_local_coordinates M v =
      ∑ j, μ (fun x => x j) v / adjoint_relation_of_local_coordinates M v * (transpose_pair_matrix_mul_self M v)⁻¹ j k := fun f v wed_100 k => by
    have := exists_transform_norm_le (M := M) exists_eq_of_mixed_moments f wed_100 (one_satisfies_period_condition exists_eq_of_mixed_moments) k
    simp only [Pi.one_apply, one_mul] at this
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← this]
  let d2 := fun (p : right_index_finset g) (μ : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ) v => block_matrix_complexity_bound p fun i j => μ (twm_100 M v i j) v / adjoint_relation_of_local_coordinates M v
  let d3 := fun (p : right_index_finset g) (μ : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ) k v => block_matrix_complexity_bound p fun i j => μ (analytic_tensor_entry M v i j k) v / adjoint_relation_of_local_coordinates M v
  let ρ : right_index_finset g → invariant_forms_submodule g → WittCoordinateLift g := fun p v => of fun l k => (d3 p (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0) k v -
    (1 : WittCoordinateLift g) l k * d2 p (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0) v) * (adjoint_relation_of_local_coordinates M v / EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0 1 v)
  have h_loc_19553 : ∀ p l k, PadicComplexValuation (normalized_coordinate_ratio M) 91 fun v => ρ p v l k := fun p l k =>
    ((padic_complex_valuation_block_matrix p fun i j => (normalized_witness_ratio_conditions _ _).tensor_valuation_bound i j k).fg_adjoin_and_is_transcendence_basis ((padic_complex_valuation_block_matrix p (normalized_witness_ratio_conditions _ _).deriv_eq_sub_base_value).coeff_mul_sub_extremes_mem _)).mul (ist_101 l)
  let h : invariant_forms_submodule g → WittCoordinateLift g := fun v => (2 * Real.pi * I : ℂ) • transfer_derivation_bounds M v
  have h_le_1636 : ∀ p, ∀ v ∈ ReductionCompatible g, integral_matrix_polynomial_bound v (vector_action_mul_apply M p v) (transpose_pair_matrix_mul_self M) ((ρ p v + block_sum_equiv p * h v) * transpose_pair_matrix_mul_self M v) := fun p v wed_100 => by
    have hB := mul_nonsing_inv _ (power_bounds_of_rank_le v wed_100).isUnit
    choose d hd e using fun l => exists_normalized_moment_derivative exists_eq_of_mixed_moments eval_sum_smul_basis hM p (normalized_witness_ratio_conditions (eval_product_coeff_relation (some l)) 0).f wed_100
    have k : integral_matrix_polynomial_bound v (vector_action_mul_apply M p v) (transpose_pair_matrix_mul_self M) (of fun l j => (d l j - transpose_pair_matrix_mul_self M v l j * d2 p (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0) v) *
        (adjoint_relation_of_local_coordinates M v / EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0 1 v)) := fun l j => by
      have a := n1 v wed_100 l
      have b := n0 v wed_100
      refine (((hd l j).hol_100 (has_matrix_derivative_at_ratio exists_eq_of_mixed_moments eval_sum_smul_basis hM p (normalized_witness_ratio_conditions _ _).f wed_100) (div_ne_zero a b)).congr
        ((nb v wed_100).mono fun u hu => div_div_div_cancel_right₀ (n0 u hu) _ _)).eq ?_
      simp only [transpose_pair_matrix_mul_self, of_apply, d2]; field_simp
    convert k using 1
    refine Eq.trans (congrArg (· * transpose_pair_matrix_mul_self M v) (Eq.symm ?_)) (nonsing_inv_mul_cancel_right _ _ (power_bounds_of_rank_le v wed_100).isUnit)
    ext l k
    have a := n1 v wed_100 l
    have b := n0 v wed_100
    have q : (fun i => EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0 (invariant_form_period M v i) v / adjoint_relation_of_local_coordinates M v) =
        (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0 1 v / adjoint_relation_of_local_coordinates M v) • Pi.single l 1 := by
      funext i
      rw [h_mem_2111 (normalized_witness_ratio_conditions _ _).f v wed_100, Pi.smul_apply, Pi.single_apply, smul_eq_mul, if_congr eq_comm rfl rfl, ← Matrix.one_apply,
        ← hB, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [transpose_pair_matrix_mul_self, of_apply]; field_simp
    have e' := e l k
    rw [q, smul_vecMul, single_one_vecMul, Pi.smul_apply, smul_eq_mul] at e'
    have : (of (fun l j => (d l j - transpose_pair_matrix_mul_self M v l j * d2 p (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0) v) * (adjoint_relation_of_local_coordinates M v / EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0 1 v)) *
        (transpose_pair_matrix_mul_self M v)⁻¹) l k = ((d l ᵥ* (transpose_pair_matrix_mul_self M v)⁻¹) k - (transpose_pair_matrix_mul_self M v * (transpose_pair_matrix_mul_self M v)⁻¹) l k * d2 p (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0) v) *
          (adjoint_relation_of_local_coordinates M v / EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some l)) 0 1 v) := by
      simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hB, e']
    simp only [Matrix.add_apply, ρ, of_apply, d3, h, Matrix.row]; field_simp; ring
  have dA : ∀ p, ∀ v ∈ ReductionCompatible g, integral_matrix_polynomial_bound v (vector_action_mul_apply M p v) (fun u => (transpose_pair_matrix_mul_self M u)⁻¹) (-((transpose_pair_matrix_mul_self M v)⁻¹ * (ρ p v + block_sum_equiv p * h v))) := fun p v wed_100 => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ (power_bounds_of_rank_le v wed_100).isUnit, Matrix.mul_one] using (h_le_1636 p v wed_100).exi_104 (power_bounds_of_rank_le v wed_100)
  have h_diff_13 : ∀ p a, ∃ D, PadicComplexValuation (normalized_coordinate_ratio M) 200 D ∧ ∀ v ∈ ReductionCompatible g, has_matrix_derivative_at v (vector_action_mul_apply M p v) (normalized_coordinate_ratio M a) (D v) := by
    rintro p (c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩)
    · exact ⟨_, (padic_complex_valuation_block_matrix p (weight_valuation_condition_2 c).deriv_eq_sub_base_value).mono, fun v wed_100 => has_matrix_derivative_at_ratio exists_eq_of_mixed_moments eval_sum_smul_basis hM p (weight_valuation_condition_2 c).f wed_100⟩
    · refine ⟨_, ((padic_complex_valuation_block_matrix p fun i j => (weight_valuation_condition_2 c).tensor_valuation_bound i j k).mono.fg_adjoin_and_is_transcendence_basis (PadicComplexValuation.pol_100 Finset.univ fun l => ((weight_valuation_condition_2 c).derivation_coordinate_eq_sum l).mul (h_loc_19553 p l k))).mono,
        fun v wed_100 => ?_⟩
      obtain ⟨d, hd, e⟩ := exists_normalized_moment_derivative exists_eq_of_mixed_moments eval_sum_smul_basis hM p (weight_valuation_condition_2 c).f wed_100
      refine ((has_matrix_derivative_at.pol_100 Finset.univ fun j => (hd j).mul (dA p v wed_100 j k)).congr
        ((nb v wed_100).mono fun u hu => (h_mem_2111 (weight_valuation_condition_2 c).f u hu k).symm)).eq ?_
      have q : (fun l => relation_witness_compatible M c (invariant_form_period M v l) v / adjoint_relation_of_local_coordinates M v) = (fun j => relation_witness_compatible M c (fun x => x j) v / adjoint_relation_of_local_coordinates M v) ᵥ* (transpose_pair_matrix_mul_self M v)⁻¹ :=
        funext (h_mem_2111 (weight_valuation_condition_2 c).f v wed_100)
      rw [Finset.sum_add_distrib]
      change (d ᵥ* _) k + ((fun j => relation_witness_compatible M c (fun x => x j) v / adjoint_relation_of_local_coordinates M v) ᵥ* _) k =
        _ - ((fun l => relation_witness_compatible M c (invariant_form_period M v l) v / adjoint_relation_of_local_coordinates M v) ᵥ* ρ p v) k
      rw [vecMul_neg, ← vecMul_vecMul, ← q, vecMul_add, e]
      simp only [Pi.neg_apply, Pi.add_apply, h]; ring
    · let a : is_compatible_lie_extension g M := .inr (.inr ((i, j), c))
      refine ⟨_, (((padic_complex_valuation_block_matrix p (normalized_witness_ratio_conditions (eval_product_coeff_relation i + eval_product_coeff_relation j) fun i => c i).deriv_eq_sub_base_value).mul ((PadicComplexValuation.exists_complex_lattice_realization a).mul (PadicComplexValuation.exists_complex_lattice_realization a))).exi_106).mono, fun v wed_100 => ?_⟩
      have a1 := ne v wed_100 i j fun i => c i
      have b := n0 v wed_100
      refine (((has_matrix_derivative_at.const 1).hol_100 (has_matrix_derivative_at_ratio exists_eq_of_mixed_moments eval_sum_smul_basis hM p (normalized_witness_ratio_conditions _ _).f wed_100) (div_ne_zero a1 b)).congr
        (Eventually.of_forall fun u => one_div_div _ _)).eq ?_
      simp only [a, normalized_coordinate_ratio]; field_simp; ring
  refine ⟨fun a v wed_100 => ?_, fun p => ⟨fun a => ?_, fun k => ?_, ?_⟩⟩
  · rcases a with c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩
    · exact ((weight_valuation_condition_2 c).f.ana_103 _ (one_satisfies_period_condition exists_eq_of_mixed_moments) v (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100)).fun_div ((normalized_witness_ratio_conditions 0 0).f.ana_103 _ (one_satisfies_period_condition exists_eq_of_mixed_moments) v (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100)) (n0 v wed_100)
    · obtain ⟨D, -, hD⟩ := h_diff_13 ⟨(k, k), le_rfl⟩ (.inr (.inl (c, k)))
      exact (hD v wed_100).1
    · exact ((normalized_witness_ratio_conditions 0 0).f.ana_103 _ (one_satisfies_period_condition exists_eq_of_mixed_moments) v (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100)).fun_div ((normalized_witness_ratio_conditions _ _).f.ana_103 _ (one_satisfies_period_condition exists_eq_of_mixed_moments) v (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100))
        (ne v wed_100 i j _)
  · obtain ⟨D, h1, h2⟩ := h_diff_13 p a
    exact h1.congr fun v wed_100 => (h2 v wed_100).2
  · refine (((((padic_complex_valuation_block_matrix p (normalized_witness_ratio_conditions (eval_product_coeff_relation (some k.1.1) + eval_product_coeff_relation (some k.1.2)) 0).deriv_eq_sub_base_value).mul (exists_uniform_adjoint_residual_bound (some k.1.1) (some k.1.2))).fg_adjoin_and_is_transcendence_basis
      ((padic_complex_valuation_block_matrix p (normalized_witness_ratio_conditions (eval_product_coeff_relation (some k.1.1)) 0).deriv_eq_sub_base_value).mul (ist_101 k.1.1))).fg_adjoin_and_is_transcendence_basis
      ((padic_complex_valuation_block_matrix p (normalized_witness_ratio_conditions (eval_product_coeff_relation (some k.1.2)) 0).deriv_eq_sub_base_value).mul (ist_101 k.1.2))).coeff_mul_sub_extremes_mem (2 * Real.pi * I)⁻¹).mono.congr fun v wed_100 => ?_
    have ana_103 := fun q => ((eval_sum_smul_basis g M hM).1 q v wed_100).1
    have s : has_matrix_derivative_at v (vector_action_mul_apply M p v) (fun u => u k + exists_bounded_degree_map M u k) (invariant_form_matrix M v p k) := (has_matrix_derivative_at.add
      ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : right_index_finset g => ℂ) k).analyticAt v, rfl⟩ ⟨ana_103 k, rfl⟩).eq (by
        rw [ContinuousLinearMap.fderiv, invariant_form_matrix, of_apply, Pi.add_apply,
          fderiv_pi (φ := fun q u => exists_bounded_degree_map M u q) fun q => (ana_103 q).differentiableAt]
        rfl)
    have x := ((has_matrix_derivative_at.const (2 * Real.pi * I)).mul s).comp analyticAt_cexp (hasDerivAt_exp _)
    have H := fun k => has_matrix_derivative_at_ratio exists_eq_of_mixed_moments eval_sum_smul_basis hM p (normalized_witness_ratio_conditions k 0).f wed_100
    have a1 := n1 v wed_100 k.1.1
    have a2 := n1 v wed_100 k.1.2
    have a3 := ne v wed_100 (some k.1.1) (some k.1.2) 0
    have b := n0 v wed_100
    have y := ((H (eval_product_coeff_relation (some k.1.1) + eval_product_coeff_relation (some k.1.2))).hol_100 ((H _).mul (H _))
      (mul_ne_zero (div_ne_zero a1 b) (div_ne_zero a2 b))).congr (h := fun u => ex (u k + exists_bounded_degree_map M u k))
      ((nb v wed_100).mono fun u hu => by
        have := n0 u hu; have := n1 u hu k.1.1; have := n1 u hu k.1.2
        simp only [((eval_sum_smul_basis g M hM).2.2 u hu).2.2.2 k]; field_simp)
    have z := x.2.symm.trans y.2
    have w : exp (2 * Real.pi * I * (v k + exists_bounded_degree_map M v k)) = _ := ((eval_sum_smul_basis g M hM).2.2 v wed_100).2.2.2 k
    rw [w, zero_mul, zero_add] at z
    have t := two_pi_I_ne_zero
    generalize 2 * (Real.pi : ℂ) * I = κ at t z ⊢
    field_simp at z ⊢
    linear_combination z
  · let β : invariant_forms_submodule g → WittCoordinateLift g := fun v => of fun k l => 2 * Real.pi * I * block_matrix_complexity_bound p fun i j => EvenAutomorphicFunctionConditions M 0 0 (invariant_period_coefficient M v i j k l) v / adjoint_relation_of_local_coordinates M v
    refine ⟨fun v => fromBlocks (-ρ p v) (block_sum_equiv p) (β v) (ρ p v)ᵀ, ?_, fun v wed_100 i j => ?_⟩
    · rintro (i | i) (j | j)
      exacts [(h_loc_19553 p i j).exi_106.mono, PadicComplexValuation.const _, ((padic_complex_valuation_block_matrix p fun a b => (normalized_witness_ratio_conditions 0 0).coordinate_ratio_bound a b i j).coeff_mul_sub_extremes_mem _).mono, (h_loc_19553 p j i).mono]
    have h1 := nonsing_inv_mul _ (power_bounds_of_rank_le v wed_100).isUnit
    have h2 := mul_nonsing_inv _ (power_bounds_of_rank_le v wed_100).isUnit
    have h3 : (transpose_pair_matrix_mul_self M v)⁻¹ᵀ * (transpose_pair_matrix_mul_self M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have h4 : (transpose_pair_matrix_mul_self M v)ᵀ * (transpose_pair_matrix_mul_self M v)⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have un : ∀ X : WittCoordinateLift g, (transpose_pair_matrix_mul_self M v)ᵀ * ((transpose_pair_matrix_mul_self M v)⁻¹ᵀ * X * (transpose_pair_matrix_mul_self M v)⁻¹) * transpose_pair_matrix_mul_self M v = X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    have scaled_pairing_coeff_square_bound : (2 * Real.pi * I : ℂ) • local_number_field_estimate M v = (transpose_pair_matrix_mul_self M v)ᵀ * h v * transpose_pair_matrix_mul_self M v := by
      simp only [h, transfer_derivation_bounds, Matrix.mul_smul, Matrix.smul_mul, un]
    have hT : (h v)ᵀ = h v := by ext i j; simp only [h, transpose_apply, Matrix.smul_apply, transfer_derivation_symmetric M v i j]
    have differentiable_on : integral_matrix_polynomial_bound v (vector_action_mul_apply M p v) sym ((transpose_pair_matrix_mul_self M v)⁻¹ * block_sum_equiv p * (transpose_pair_matrix_mul_self M v)⁻¹ᵀ) := fun i j => ⟨analytic_at_sym_entry i j v, by
      rw [← sym_of_symmetric (X := _ * _ * _) (by simp [transpose_mul, succ_above_approximation, Matrix.mul_assoc])]
      change _ = sym (vector_action_mul_apply M p v) i j
      generalize vector_action_mul_apply M p v = Δ
      simp only [sym, of_apply]
      split_ifs <;> exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : right_index_finset g => ℂ) _).fderiv Δ⟩
    have h_diff_67 : integral_matrix_polynomial_bound v (vector_action_mul_apply M p v) (fun u => (2 * Real.pi * I : ℂ) • local_number_field_estimate M u) ((transpose_pair_matrix_mul_self M v)ᵀ * (β v + h v * block_sum_equiv p * h v) * transpose_pair_matrix_mul_self M v) := by
      have f := (normalized_witness_ratio_conditions 0 0).f
      have hH := mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100
      let D : WittCoordinateLift g := of fun k l => block_matrix_complexity_bound p fun i j => EvenAutomorphicFunctionConditions M 0 0 (fun u => twm_100 M v i j u * (u k * u l)) v / adjoint_relation_of_local_coordinates M v
      have e : (2 * Real.pi * I : ℂ) • ((transpose_pair_matrix_mul_self M v)⁻¹ᵀ * D * (transpose_pair_matrix_mul_self M v)⁻¹) = β v + h v * block_sum_equiv p * h v := by
        ext k l
        have c := fun z i j => hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments z) (coordinate_correction_bounded (M := M) exists_eq_of_mixed_moments v i j)
        have e1 : ∀ i j, ∑ b, (∑ a, EvenAutomorphicFunctionConditions M 0 0 (fun u => twm_100 M v i j u * (u a * u b)) v / adjoint_relation_of_local_coordinates M v * (transpose_pair_matrix_mul_self M v)⁻¹ a k) *
            (transpose_pair_matrix_mul_self M v)⁻¹ b l = EvenAutomorphicFunctionConditions M 0 0 (invariant_period_coefficient M v i j k l) v / adjoint_relation_of_local_coordinates M v + (transfer_derivation_bounds M v i l * transfer_derivation_bounds M v k j + transfer_derivation_bounds M v j l * transfer_derivation_bounds M v k i) := by
          intro i j
          have b := n0 v wed_100
          have r : ∀ b, ∑ a, EvenAutomorphicFunctionConditions M 0 0 (fun u => twm_100 M v i j u * (u a * u b)) v * (transpose_pair_matrix_mul_self M v)⁻¹ a k =
              EvenAutomorphicFunctionConditions M 0 0 (fun u => twm_100 M v i j u * invariant_form_period M v k u * u b) v := fun b => by
            have := exists_transform_norm_le (M := M) exists_eq_of_mixed_moments f wed_100 (hasse_deriv_mul exists_eq_of_mixed_moments (coordinate_correction_bounded (M := M) exists_eq_of_mixed_moments v i j) (bounded_correction_coordinate exists_eq_of_mixed_moments b)) k
            refine (Finset.sum_congr rfl fun a _ => ?_).trans (this.symm.trans ?_)
            · congr 2; funext u; ring
            · congr 1; funext u; ring
          simp only [div_mul_eq_mul_div, ← Finset.sum_div, r]
          rw [← exists_transform_norm_le exists_eq_of_mixed_moments f wed_100 (hasse_deriv_mul exists_eq_of_mixed_moments (coordinate_correction_bounded exists_eq_of_mixed_moments v i j) (period_bounded_correction exists_eq_of_mixed_moments M v k)), div_add' _ _ _ b]
          have s := f.pol_100 exists_eq_of_mixed_moments hH Finset.univ ![1, transfer_derivation_bounds M v i k, transfer_derivation_bounds M v i l, transfer_derivation_bounds M v j k, transfer_derivation_bounds M v j l, transfer_derivation_bounds M v k l,
            transfer_derivation_bounds M v i l * transfer_derivation_bounds M v k j + transfer_derivation_bounds M v j l * transfer_derivation_bounds M v k i]
            (F := ![invariant_period_coefficient M v i j k l, twm_100 M v j l, twm_100 M v j k, twm_100 M v i l, twm_100 M v i k, twm_100 M v i j, 1]) fun r => by
              fin_cases r
              exacts [bounded_invariant_period_coefficient exists_eq_of_mixed_moments v _ _ _ _, coordinate_correction_bounded exists_eq_of_mixed_moments v _ _, coordinate_correction_bounded exists_eq_of_mixed_moments v _ _, coordinate_correction_bounded exists_eq_of_mixed_moments v _ _, coordinate_correction_bounded exists_eq_of_mixed_moments v _ _, coordinate_correction_bounded exists_eq_of_mixed_moments v _ _,
                one_satisfies_period_condition exists_eq_of_mixed_moments]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, automorphic_norm_identity_zero exists_eq_of_mixed_moments wed_100 eval_sum_smul_basis hM, mul_zero,
            zero_add, add_zero, one_mul] at s
          rw [adjoint_relation_of_local_coordinates, ← s]; congr 2; funext u
          simp only [invariant_period_coefficient, twm_100, Pi.one_apply, transfer_derivation_symmetric M v j k, transfer_derivation_symmetric M v i k]; ring
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := _ * D), Matrix.mul_apply (N := D), transpose_apply, D,
          of_apply, mul_comm ((transpose_pair_matrix_mul_self M v)⁻¹ _ k), block_matrix_bound_sum_mul, e1]
        rw [block_bound_add, symmetric_pairing_eq_dot_product p (fun j => transfer_derivation_bounds M v k j) fun i => transfer_derivation_bounds M v i l, mul_add, Matrix.mul_assoc]
        simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rfl
      rw [← e, Matrix.mul_smul, Matrix.smul_mul, un]
      exact fun k l => ((has_matrix_derivative_at.const _).mul (symmetric_coordinate_derivative exists_eq_of_mixed_moments f wed_100 eval_sum_smul_basis hM p (hasse_deriv_mul exists_eq_of_mixed_moments (bounded_correction_coordinate exists_eq_of_mixed_moments k) (bounded_correction_coordinate exists_eq_of_mixed_moments l)))).eq (by
        rw [zero_mul, zero_add]; rfl)
    have polynomial_bound_transform : integral_matrix_polynomial_bound v (vector_action_mul_apply M p v) (fun u => (transpose_pair_matrix_mul_self M u)ᵀ) ((transpose_pair_matrix_mul_self M v)ᵀ * ((ρ p v)ᵀ + h v * block_sum_equiv p)) := fun i j =>
      (h_le_1636 p v wed_100 j i).eq (by
        rw [← transpose_apply (_ * _), transpose_mul, transpose_add, transpose_mul, hT, succ_above_approximation])
    have := ((((integral_matrix_polynomial_bound.const 1).auxiliary_polynomial_bounds_pow differentiable_on (integral_matrix_polynomial_bound.const 0) (integral_matrix_polynomial_bound.const 1)).mul ((integral_matrix_polynomial_bound.const 1).auxiliary_polynomial_bounds_pow (integral_matrix_polynomial_bound.const 0) h_diff_67 (integral_matrix_polynomial_bound.const 1))).mul
      ((dA p v wed_100).auxiliary_polynomial_bounds_pow (integral_matrix_polynomial_bound.const 0) (integral_matrix_polynomial_bound.const 0) polynomial_bound_transform) i j).2
    rw [scaled_pairing_coeff_square_bound, upper_half_plane_block_relation h1 h2 h3, ← scaled_pairing_coeff_square_bound] at this
    exact this

end PolynomialMatrix_4.P
