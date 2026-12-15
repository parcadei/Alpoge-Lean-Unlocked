module
public import P.FgTopOfPolynomialReconstruction_M90978
public import P.MajorantIterateMono_M56335
public import P.ExistsDualDerivations_M68194
public import P.TwoSidedPhaseProductIdentity_M30291

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds.HeightTransfer_1 valuation_chain_reduction

private theorem inv_mul_pow_identity {L : Type} [Field L] (x y z p d : L) (e : ℕ) (hy : y ≠ 0)
    (hz : z ^ e ≠ 0) : (x * p⁻¹ ^ e)⁻¹ * d ^ e = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by
  have h₁ : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  have h₂ : z ^ e * (z ^ e)⁻¹ = 1 := mul_inv_cancel₀ hz
  calc (x * p⁻¹ ^ e)⁻¹ * d ^ e = x⁻¹ * p ^ e * d ^ e * (y * y⁻¹) * (z ^ e * (z ^ e)⁻¹) := by
        rw [h₁, h₂, inv_pow, mul_inv, inv_inv]
        ring
    _ = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by ring

theorem valuation_chain_reduction_holds : valuation_chain_reduction := by
  classical
  intro dual ext pole G G' hL exists_bihomogeneous_coordinates global_valuation_condition_holds_1 alg model g P T s nb e t b hP hT he ht hb analytic_polynomial_condition_of_special_linear height_ratio_le O hO
  have hG := hL.1
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set symmetric_shear_conjugation := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ symmetric_shear_conjugation := fun i hi => maj_100 hG g hi
  have h_le_396 : G (G symmetric_shear_conjugation) ≤ G' g := (maj_100 hG g (by norm_num : 6 ≤ 99)).trans (hL.2 g)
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
  obtain ⟨i₀, hi₀⟩ := analytic_polynomial_condition_of_special_linear
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have pri_105 : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  refine ⟨u, i, fun l => log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 (h_subset_95 l) h_le_396, hu0, ?_⟩
  have eva_108 : b i * P.der_117 u ^ e ≠ 0 := mul_ne_zero pri_105 (pow_ne_zero _ hu0)
  rw [Valuation.one_le_val_iff _ eva_108, O.valuation_le_one_iff]
  obtain ⟨O', h_loc_12522⟩ := log_derivative_unit_det_criterion.MatrixNormConvexity.exists_valuation_subring_algebraic_closure O
  rw [← h_loc_12522]
  have h_loc_17789 := log_derivative_unit_det_criterion.MatrixNormConvexity.transcendence_basis_in_algebraic_closure hP
  let E : FinitelyIndexedField := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, h_loc_17789.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, h_loc_12522]
    exact hO.1 q
  choose D hD using fun l => log_derivative_unit_det_criterion.MatrixNormConvexity.exists_derivation_extension_algebraic_closure
    (log_derivative_unit_det_criterion.MatrixNormConvexity.pair_coordinate_derivation P u l)
  have derivation_mem_2 : ∀ l z, Alg_102 (G symmetric_shear_conjugation) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    transcendence_basis_valuation_bound alg h_loc_17789 O O' h_loc_12522 hO.1 (hn.trans (hng.trans hgA))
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
  set ρ := α (b i * P.der_117 (P.x ∘ T) ^ e)⁻¹ * pri_104 ^ e with hρ
  have h_loc_22068 : ρ ∈ O' := by
    set WeightedPullbackData := b i * P.der_117 (P.x ∘ T) ^ e with h_loc_2998
    have h_ne_zero_1017 : WeightedPullbackData ≠ 0 := mul_ne_zero pri_105 (pow_ne_zero _ h_mem_1880)
    have h_mem_1034 : pri_104 ∈ O' := log_derivative_unit_det_criterion.finite_family_submodule_condition.mem_of_integral_fraction O' R h_loc_7541 h_loc_5344
    by_cases hψ : WeightedPullbackData⁻¹ ∈ O
    · exact O'.mul_mem _ _ ((h_loc_12522 _).2 hψ) (O'.pow_mem h_mem_1034 e)
    have h_mem_1287 : WeightedPullbackData ∈ O := by
      simpa using (O.mem_or_inv_mem WeightedPullbackData⁻¹).resolve_left hψ
    have h_loc_21573 : Alg_102 symmetric_shear_conjugation (P.x ∘ T) WeightedPullbackData := by
      have h := alg_size_mul_inverse_monomial hG exists_bihomogeneous_coordinates hP he (hb i)
      rw [← jacobian_eq_prod_inv hT] at h
      exact log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 h (lv 3 (by norm_num))
    have h_mem_2352 : α WeightedPullbackData ∈ R := h_loc_8718 WeightedPullbackData symmetric_shear_conjugation le_rfl h_loc_21573 ((h_loc_12522 _).2 h_mem_1287)
    have h_loc_7202 : Alg_102 symmetric_shear_conjugation E.y (α WeightedPullbackData) :=
      (log_derivative_unit_det_criterion.MatrixNormConvexity.algebraic_size_map_iff _ _ _).2 h_loc_21573
    by_cases hint : IsIntegral R ρ
    · exact log_derivative_unit_det_criterion.finite_family_submodule_condition.mem_of_integral_fraction O' R h_loc_7541 hint
    exfalso
    have h_loc_3534 : α WeightedPullbackData * ρ = pri_104 ^ e := by
      rw [hρ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h_ne_zero_1017, map_one, one_mul]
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
      (h_loc_3534 ▸ h_loc_5344.pow e) hint
    have hcont : rationals_and_tuple_mem_valuation_subring (O₁.comap α) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact h_arg_14744 _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact h_arg_14744 _ (h_loc_8718 _ g hng (ht j) ((h_loc_12522 _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := height_ratio_le _ h_arg_2411 hcont
    set a' := b i' * P.der_117 u' ^ e with ha'
    have h_lt_1251 : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have h_mem_2501 : α a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ h_lt_1251, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have h_loc_12721 : α (b i' / b i) ∈ O₁ := by
      refine h_arg_14744 _ (h_loc_8718 _ (G (G g)) (lv 2 (by norm_num)) (bounded_quotient_algebraic_size hG exists_bihomogeneous_coordinates E₀ (hb i') (hb i))
        ((h_loc_12522 _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have h_mem_302 : (derivation_matrix_2 h_loc_5462 u').det ∈ O₁ := two_sided_phase_product_identity O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have h_loc_13938 : α (P.der_117 (P.x ∘ T)) = (∏ c, α (P.x (T c)))⁻¹ := by
      rw [jacobian_eq_prod_inv hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀]
    have h_loc_8312 : α (b i') ≠ 0 := (map_ne_zero _).2 (left_ne_zero_of_mul h_lt_1251)
    have h_loc_19144 : α (P.der_117 u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 (right_ne_zero_of_mul h_lt_1251)
    have key : ρ = α (b i' / b i) * (derivation_matrix_2 h_loc_5462 u').det ^ e * α a'⁻¹ := by
      rw [derivation_extension_matrix_formula ext hP hT h_loc_5462 u', ← h_loc_10630, hρ, h_loc_2998, ha']
      simp only [hα, map_inv₀, map_mul, map_pow, map_div₀] at h_loc_13938 ⊢
      rw [h_loc_13938]
      exact inv_mul_pow_identity _ _ _ _ _ e h_loc_8312 h_loc_19144
    exact h_arg_1348 (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ h_loc_12721 (O₁.pow_mem h_mem_302 e)) h_mem_2501)
  have h_loc_3793 : α (P.der_117 u) ≠ 0 := (map_ne_zero _).2 hu0
  have h_ne_zero_905 : α (P.der_117 (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 h_mem_1880
  have h₁ : (α (P.der_117 u))⁻¹ = pri_104 * X.det / α (P.der_117 (P.x ∘ T)) := by
    rw [← hrel, map_div₀]
    field_simp
  have key : α (b i * P.der_117 u ^ e)⁻¹ = ρ * X.det ^ e := by
    rw [hρ, map_inv₀, map_inv₀, map_mul, map_mul, map_pow, map_pow, mul_inv, ← inv_pow, h₁, div_pow,
      mul_pow]
    ring
  rw [key]
  exact O'.mul_mem _ _ h_loc_22068 (O'.pow_mem h_loc_3497 e)

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
