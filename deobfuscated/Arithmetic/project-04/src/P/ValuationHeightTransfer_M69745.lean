import P.JacobianEqLogDerivFirst_M88207
import P.InvMulPowIdentity_M99378

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction

theorem valuation_height_transfer (dual : FieldExtensionData.valuation_compatibility_with_absolute_values) (ext : FieldExtensionData.absolute_value_valuation_condition_1)
    (pole : MonotoneChainCompleteness.ArithmeticValuations.global_height_condition_5) {G : ℕ → ℕ} (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (global_valuation_condition_holds_1 : adapted_basis_valuation_condition G)
    (alg : HeightTransfer_1.differential_point_height_condition G) (model : log_derivative_unit_det_criterion.log_derivative_mem_valuation_subring G) {g e : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) (hT : GeometricAuxiliaryHypotheses.admissible_multi_index P T) (he : e ≤ g) {f b : P.K}
    (hb : Alg_102 g (P.x ∘ T) b) (pri_105 : b ≠ 0) (O : ValuationSubring P.K) (hO : ∀ q : ℚ, (q : P.K) ∈ O)
    (hfb : f * b ∈ Submodule.span ℚ {a | Alg_102 g (P.x ∘ T) a ∧ a ∈ O}) (hf : f ≠ 0)
    (height_ratio_le : ∀ O₁, IsDivisorial_1 P.n O₁ → (∀ a ∈ O, Alg_102 g (P.x ∘ T) a → a ∈ O₁) →
      ∃ u, O₁.valuation f ≤ O₁.valuation (P.der_117 u) ^ e) :
    ∃ u, (∀ l, Alg_102 (G (G (G^[4] g))) (P.x ∘ T) (u l)) ∧ O.valuation f ≤ O.valuation (P.der_117 u) ^ e := by
  classical
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set symmetric_shear_conjugation := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ symmetric_shear_conjugation := fun i hi => maj_100 hG g hi
  have hgA : symmetric_shear_conjugation ≤ G symmetric_shear_conjugation := (hG.weight_lt_of_boundary_bound _).le
  obtain ⟨hn, hM⟩ := independent_germ_family_bound hP
  have hng : g ≤ symmetric_shear_conjugation := lv 0 (by norm_num)
  set E₀ := indexed_field_of_independent_coords P T hP.2.1
  have h_le_7842 : Fintype.card E₀.τ ≤ G (G symmetric_shear_conjugation) := by
    change Fintype.card (Fin P.n) ≤ _
    rw [Fintype.card_fin]
    exact hn.trans (hng.trans (hgA.trans (hG.weight_lt_of_boundary_bound _).le))
  obtain ⟨h_finite_95, -⟩ := global_valuation_condition_holds_1 E₀ (G (G symmetric_shear_conjugation)) h_le_7842
  have h_loc_18213 : ∀ c, Alg_102 symmetric_shear_conjugation (P.x ∘ T) (P.x (T c)) ∧ Alg_102 symmetric_shear_conjugation (P.x ∘ T) (P.x (T c))⁻¹ :=
    fun c => ⟨log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 (alg_of_size_coordinate_and_inv exists_bihomogeneous_coordinates hP c).1 (lv 1 (by norm_num)),
      log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 (alg_of_size_coordinate_and_inv exists_bihomogeneous_coordinates hP c).2 (lv 2 (by norm_num))⟩
  have h_mem_1138 : ∀ c, P.x (T c) ∈ {a : P.K | Alg_102 (G (G symmetric_shear_conjugation)) (P.x ∘ T) a} := fun c =>
    log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 (h_loc_18213 c).1 (hgA.trans (hG.weight_lt_of_boundary_bound _).le)
  have h_mem_1880 : P.der_117 (P.x ∘ T) ≠ 0 := by
    rw [jacobian_eq_prod_inv hT]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  obtain ⟨u, h_subset_95, hu0, h_loc_8902⟩ := exists_nonzero_jacobian_minor P O h_finite_95 h_mem_1138 h_mem_1880
  refine ⟨u, h_subset_95, ?_⟩
  rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ hu0))), ← map_div₀,
    O.valuation_le_one_iff]
  obtain ⟨O', h_loc_12522⟩ := log_derivative_unit_det_criterion.MatrixNormConvexity.exists_valuation_subring_algebraic_closure O
  rw [← h_loc_12522]
  have h_loc_17789 := log_derivative_unit_det_criterion.MatrixNormConvexity.transcendence_basis_in_algebraic_closure hP
  let E : FinitelyIndexedField := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, h_loc_17789.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, h_loc_12522]
    exact hO q
  choose D hD using fun l => log_derivative_unit_det_criterion.MatrixNormConvexity.exists_derivation_extension_algebraic_closure
    (log_derivative_unit_det_criterion.MatrixNormConvexity.pair_coordinate_derivation P u l)
  have derivation_mem_2 : ∀ l z, Alg_102 (G symmetric_shear_conjugation) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    transcendence_basis_valuation_bound alg h_loc_17789 O O' h_loc_12522 hO (hn.trans (hng.trans hgA))
      (hM.trans (hng.trans hgA))
      (fun m => log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 (hP.2.2.1 m) (hng.trans hgA)) _
      (fun a ha => h_loc_8902 l a ha) (D l) (hD l) z hz
  obtain ⟨ι, hfin, ξ, R, hξ, h_loc_25209, h_arg_10736, h_loc_7541, h_mem_1190, h_arg_8978⟩ :=
    model E O' symmetric_shear_conjugation hQ' h_loc_17789 (by change Fintype.card (Fin P.n) ≤ _; rw [Fintype.card_fin]; exact hn.trans hng)
  have := Fintype.ofFinite ι
  have h_le_1564 : Fintype.card ι = Fintype.card (Fin P.n) := transcendence_basis_of_algebraic_tower hξ h_loc_17789
  let eqv : Fin P.n ≃ ι := (Fintype.equivOfCardEq h_le_1564).symm
  obtain ⟨F, h_loc_23922, h_mem_1830⟩ := exists_dual_derivations_2 dual ext ξ hξ
  have h_loc_21359 : ∀ j, (∀ r ∈ R, IsIntegral R (F j r)) ∧
      ∀ z ∈ (Set.univ : Set E.K), Alg_102 symmetric_shear_conjugation E.y z → IsIntegral R (F j z / z) := fun j =>
    h_arg_8978 (F j) fun k => ⟨if j = k then 1 else 0, by rw [h_loc_23922]; split_ifs <;> simp⟩
  have h_loc_8718 : ∀ (a : P.K) (m : ℕ), m ≤ symmetric_shear_conjugation → Alg_102 m (P.x ∘ T) a → α a ∈ O' → α a ∈ R :=
    fun a m hm ha hmem => h_mem_1190 _ trivial
      ((log_derivative_unit_det_criterion.MatrixNormConvexity.algebraic_size_map_iff _ _ _).2 (log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 ha hm)) hmem
  let h_loc_5462 : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) := fun k => F (eqv k)
  let h_loc_4517 : Fin P.n → AlgebraicClosure P.K := fun k => ξ (eqv k)
  have h_loc_2216 : ∀ l z, D l z = ∑ k, D l (h_loc_4517 k) / h_loc_4517 k * h_loc_5462 k z := fun l z => by
    rw [h_mem_1830 (D l) z]
    exact (Equiv.sum_comp eqv fun j => D l (ξ j) / ξ j * F j z).symm
  set X := derivation_matrix_2 (K := AlgebraicClosure P.K) D h_loc_4517 with hX
  have h_loc_3497 : X.det ∈ O' := two_sided_phase_product_identity O' X fun k l => by
    simpa [hX, derivation_matrix_2] using derivation_mem_2 l (h_loc_4517 k) (h_loc_25209 (eqv k))
  set pri_104 := (derivation_matrix_2 h_loc_5462 (P.x ∘ T)).det with h_loc_10630
  have h_loc_5344 : IsIntegral R pri_104 := is_integral_det R _ fun c j =>
    (h_loc_21359 (eqv j)).2 _ trivial ((log_derivative_unit_det_criterion.MatrixNormConvexity.algebraic_size_map_iff _ _ _).2 (h_loc_18213 c).1)
  have hrel : α (P.der_117 (P.x ∘ T) / P.der_117 u) = pri_104 * X.det := by
    rw [← coordinate_derivative_base_change u hu0 D hD, derivation_matrix_change_of_basis h_loc_5462 D h_loc_4517 h_loc_2216, Matrix.det_mul]
  have hcR : α (f * b) ∈ R := by
    refine Submodule.span_induction (p := fun a _ => α a ∈ R) ?_ ?_ ?_ ?_ hfb
    · exact fun a ha => h_loc_8718 a g hng ha.1 ((h_loc_12522 _).2 ha.2)
    · simp
    · exact fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact R.add_mem h₁ h₂
    · exact fun q _ _ h => by rw [map_rat_smul]; exact R.smul_mem h q
  have h_ne_zero_905 : α (P.der_117 (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 h_mem_1880
  have hb' : α b ≠ 0 := (map_ne_zero _).2 pri_105
  set ρ := α (f * b) * α (b * P.der_117 (P.x ∘ T) ^ e)⁻¹ * pri_104 ^ e with hρ
  have h_loc_22068 : ρ ∈ O' := by
    set WeightedPullbackData := b * P.der_117 (P.x ∘ T) ^ e with h_loc_2998
    have h_ne_zero_1017 : WeightedPullbackData ≠ 0 := mul_ne_zero pri_105 (pow_ne_zero _ h_mem_1880)
    have h_mem_1034 : pri_104 ∈ O' := log_derivative_unit_det_criterion.finite_family_submodule_condition.mem_of_integral_fraction O' R h_loc_7541 h_loc_5344
    by_cases hψ : WeightedPullbackData⁻¹ ∈ O
    · exact O'.mul_mem _ _ (O'.mul_mem _ _ (h_loc_7541 _ hcR) ((h_loc_12522 _).2 hψ)) (O'.pow_mem h_mem_1034 e)
    have h_mem_1287 : WeightedPullbackData ∈ O := by
      simpa using (O.mem_or_inv_mem WeightedPullbackData⁻¹).resolve_left hψ
    have h_loc_21573 : Alg_102 symmetric_shear_conjugation (P.x ∘ T) WeightedPullbackData := by
      have h := alg_size_mul_inverse_monomial hG exists_bihomogeneous_coordinates hP he hb
      rw [← jacobian_eq_prod_inv hT] at h
      exact log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 h (lv 3 (by norm_num))
    have h_mem_2352 : α WeightedPullbackData ∈ R := h_loc_8718 WeightedPullbackData symmetric_shear_conjugation le_rfl h_loc_21573 ((h_loc_12522 _).2 h_mem_1287)
    have h_loc_7202 : Alg_102 symmetric_shear_conjugation E.y (α WeightedPullbackData) := (log_derivative_unit_det_criterion.MatrixNormConvexity.algebraic_size_map_iff _ _ _).2 h_loc_21573
    by_cases hint : IsIntegral R ρ
    · exact log_derivative_unit_det_criterion.finite_family_submodule_condition.mem_of_integral_fraction O' R h_loc_7541 hint
    exfalso
    have h_loc_3534 : α WeightedPullbackData * ρ = α (f * b) * pri_104 ^ e := by
      have : α WeightedPullbackData ≠ 0 := (map_ne_zero _).2 h_ne_zero_1017
      rw [hρ, map_inv₀]
      field_simp
    have h_loc_1068 : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      algebraic_of_basis_or_inv_mem h_loc_17789 R fun c => by
        show α (P.x (T c)) ∈ R ∨ (α (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (α (P.x (T c))) with h | h
        · exact Or.inl (h_loc_8718 _ symmetric_shear_conjugation le_rfl (h_loc_18213 c).1 h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (h_loc_8718 _ symmetric_shear_conjugation le_rfl (h_loc_18213 c).2 h)
    obtain ⟨O₁, h_arg_2411, h_arg_14744, h_arg_1348, hF₁⟩ := pole P.K (AlgebraicClosure P.K) ι P.n (P.x ∘ T) R F
      (α WeightedPullbackData) ρ (is_transcendence_basis_of_height_index hP) (fg_top_of_polynomial_reconstruction P) inferInstance h_loc_1068 h_arg_10736
      (fun j => (h_loc_21359 j).1) h_mem_2352 ((map_ne_zero _).2 h_ne_zero_1017) (fun j => (h_loc_21359 j).2 _ trivial h_loc_7202)
      (h_loc_3534 ▸ (isIntegral_algebraMap (x := (⟨_, hcR⟩ : R))).mul (h_loc_5344.pow e)) hint
    obtain ⟨u', hu'⟩ := height_ratio_le _ h_arg_2411 fun a ha h => h_arg_14744 _ (h_loc_8718 a g hng h ((h_loc_12522 _).2 ha))
    have h_loc_16021 : P.der_117 u' ^ e ≠ 0 := fun h0 => by
      rw [← map_pow, h0, map_zero, le_zero_iff, Valuation.zero_iff] at hu'
      exact hf hu'
    rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h_loc_16021)), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap] at hu'
    have h_mem_302 : (derivation_matrix_2 h_loc_5462 u').det ∈ O₁ := two_sided_phase_product_identity O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have h_loc_13938 : ∏ c, α (P.x (T c)) = (α (P.der_117 (P.x ∘ T)))⁻¹ := by
      rw [jacobian_eq_prod_inv hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀, inv_inv]
    have h_loc_19144 : α (P.der_117 u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 h_loc_16021
    have key : ρ = α (f / P.der_117 u' ^ e) * (derivation_matrix_2 h_loc_5462 u').det ^ e := by
      rw [derivation_extension_matrix_formula ext hP hT h_loc_5462 u', ← h_loc_10630, hρ, h_loc_2998, ← hα, h_loc_13938]
      simp only [map_inv₀, map_mul, map_pow, map_div₀, mul_pow, inv_pow]
      field_simp
    exact h_arg_1348 (key ▸ O₁.mul_mem _ _ hu' (O₁.pow_mem h_mem_302 e))
  have h_loc_3793 : α (P.der_117 u) ≠ 0 := (map_ne_zero _).2 hu0
  have key : α (f / P.der_117 u ^ e) = ρ * X.det ^ e := by
    rw [hρ, mul_assoc, ← mul_pow, ← hrel]
    simp only [map_inv₀, map_mul, map_pow, map_div₀, div_pow]
    field_simp
  rw [key]
  exact O'.mul_mem _ _ h_loc_22068 (O'.pow_mem h_loc_3497 e)

theorem valuation_log_estimate : real_log_bound_1 := by
  intro dual ext pole G G' hL exists_bihomogeneous_coordinates global_valuation_condition_holds_1 alg model s d m N X e hy he hm f hfe exh_100 O hO
  have hG := hL.1
  have hs : s ≤ G (G s) := hG.le_iterate_of_growth 2 s
  have h₀ : MvPolynomial.aeval (X.y ∘ Fin.succ) (1 : MvPolynomial (Fin (d + 1)) ℤ) ≠ 0 := by simp
  have hP := X.height_index_of_bounded (MvPolynomial.isHomogeneous_one _ _) h₀ (s := G (G s))
    ⟨hy.1.trans hs, fun a => log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 (hy.2 a) hs⟩
    ⟨by simp, by simpa [MvPolynomial.support_one] using Nat.one_le_two_pow⟩
  have hn : X.n ≤ G' s := hL.le (i := 2) (independent_germ_family_bound hP).1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨X.τ, ⟨hn, fun i => log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 (hy.2 _) (hL.le (i := 0) le_rfl (by norm_num))⟩,
      by simp [CharZeroCoordinateData.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have five_dimensional_bracket : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : FinitelyIndexedField := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := valuation_height_transfer dual ext pole hG exists_bihomogeneous_coordinates global_valuation_condition_holds_1 alg model hP (X.admissible_height_index_of_adapted_basis _ h₀) (hm.trans hs)
    (b := (e i)⁻¹) (by simpa only [X.comp_succ_index] using
      log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 (alg_of_size_inv_1 exists_bihomogeneous_coordinates E (he.2 i)) (hG.weight_lt_of_boundary_bound _).le)
    (inv_ne_zero five_dimensional_bracket) O hO (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
      · simpa only [X.comp_succ_index] using bounded_quotient_algebraic_size hG exists_bihomogeneous_coordinates E (he.2 j) (he.2 i)
      · rw [← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hi j) zero_le) hf
    (fun O₁ h _ => by simpa only [X.jacobian_eq_log_deriv_first, CharZeroCoordinateData.Le] using exh_100 O₁ h)
  refine ⟨u, ⟨hn, fun l => ?_⟩, by simpa only [X.jacobian_eq_log_deriv_first, CharZeroCoordinateData.Le] using hle⟩
  simpa only [X.comp_succ_index] using log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 (hu l) (hL.le (i := 8) le_rfl (by norm_num))

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
