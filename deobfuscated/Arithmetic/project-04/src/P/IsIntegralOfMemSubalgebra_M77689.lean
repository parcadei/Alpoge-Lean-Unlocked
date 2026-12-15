module
public import P.ExplicitInequalities_M28577
public import P.IsIntegralMonoBase_M19023
public import P.SumSmulDerivationApply_M09180

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.NumberFieldProjectiveHeights

namespace finite_family_submodule_condition

variable {K : Type} [Field K] [CharZero K]

theorem mem_of_integral_fraction (O : ValuationSubring K) (R : Subalgebra ℚ K) (h_loc_7541 : ∀ r ∈ R, r ∈ O) {x : K}
    (hx : IsIntegral R x) : x ∈ O := by
  let φ : R →+* O := (algebraMap R K).codRestrict O fun r => h_loc_7541 r r.2
  have h : IsIntegral O x := by
    simpa using hx.map_of_comp_eq φ (RingHom.id K) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]
  exact y.2

theorem is_integral_trans {R S : Subalgebra ℚ K} (hRS : R ≤ S) {x : K} (hx : IsIntegral R x) : IsIntegral S x := by
  simpa using hx.map_of_comp_eq (Subalgebra.inclusion hRS) (RingHom.id K) (by ext; rfl)

theorem is_integral_of_mem_subalgebra_3 {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

theorem log_derivative_product_identity (F : Derivation ℚ K K) {u s s' P : K} (hu : u ≠ 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hP : P ≠ 0) : P ^ 2 * (F u / u) = F (s * (P * u)) * (s' * (P * u⁻¹)) * s⁻¹ * s'⁻¹ -
      P ^ 2 * (F s * s⁻¹) - P * F P := by
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem derivation_algebraic_size_bound (h_arg_8762 : rational_subalgebra_criterion fun _ _ _ _ => True) (O : ValuationSubring K) (R : Subalgebra ℚ K)
    (h_arg_10736 : R.FG) (h_loc_7541 : ∀ r ∈ R, r ∈ O) (F : Derivation ℚ K K) (hF : ∀ r ∈ R, IsIntegral R (F r)) {h u s s' : K}
    (N : ℕ) (hh : h ≠ 0) (h_loc_4606 : h ∈ R) (h_loc_577 : IsIntegral R (F h / h)) (hs : O.valuation s = 1)
    (hs' : O.valuation s' = 1) (h_lt_54 : s ∈ R) (h_mem_240 : s' ∈ R) (ha : s * (h ^ N * u) ∈ R)
    (ha' : s' * (h ^ N * u⁻¹) ∈ R) : F u / u ∈ O := by
  classical
  by_cases hu : u = 0
  · simp [hu]
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  have h_ne_zero_1008 : s' ≠ 0 := fun h0 => by simp [h0] at hs'
  have hP : h ^ N ≠ 0 := pow_ne_zero _ hh
  set R' : Subalgebra ℚ K := R ⊔ Algebra.adjoin ℚ {s⁻¹, s'⁻¹} with hR'
  have h_loc_6735 : R ≤ R' := le_sup_left
  have hinv : s⁻¹ ∈ R' ∧ s'⁻¹ ∈ R' :=
    ⟨le_sup_right (a := R) (Algebra.subset_adjoin (by simp)),
      le_sup_right (a := R) (Algebra.subset_adjoin (by simp))⟩
  let h_loc_7141 : Subalgebra ℚ K :=
    { O.toSubring with algebraMap_mem' := fun q => h_loc_7541 _ (R.algebraMap_mem q) }
  have h_mem_2444 : ∀ r ∈ R', r ∈ O := by
    intro r hr
    have hle : R' ≤ h_loc_7141 := by
      refine sup_le (fun x hx => h_loc_7541 x hx) (Algebra.adjoin_le ?_)
      intro x hx
      rcases hx with rfl | rfl
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs])
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs'])
    exact hle hr
  have h_loc_7319 : R'.FG := by
    refine h_arg_10736.sup ?_
    simpa using Subalgebra.fg_adjoin_finset (R := ℚ) ({s⁻¹, s'⁻¹} : Finset K)
  have h_mem_1705 : ∀ r ∈ R', IsIntegral R' (F r) := by
    have hS : ∀ x ∈ (R : Set K) ∪ {s⁻¹, s'⁻¹}, IsIntegral R' x ∧ IsIntegral R' (F x) := by
      intro x hx
      rcases hx with hx | hx
      · exact ⟨is_integral_of_mem_subalgebra_3 (h_loc_6735 hx), is_integral_trans h_loc_6735 (hF x hx)⟩
      · have key : ∀ t ∈ R, t⁻¹ ∈ R' → t ≠ 0 → IsIntegral R' (F t⁻¹) := by
          intro t ht hti exc_101
          have e : F t⁻¹ = -(F t * (t⁻¹ * t⁻¹)) := by
            rw [Derivation.leibniz_inv, smul_eq_mul]
            ring
          rw [e]
          exact ((is_integral_trans h_loc_6735 (hF t ht)).mul
            ((is_integral_of_mem_subalgebra_3 hti).mul (is_integral_of_mem_subalgebra_3 hti))).neg
        rcases hx with rfl | rfl
        · exact ⟨is_integral_of_mem_subalgebra_3 hinv.1, key _ h_lt_54 hinv.1 hs0⟩
        · exact ⟨is_integral_of_mem_subalgebra_3 hinv.2, key _ h_mem_240 hinv.2 h_ne_zero_1008⟩
    intro r hr
    have hr' : r ∈ Algebra.adjoin ℚ ((R : Set K) ∪ {s⁻¹, s'⁻¹}) := by
      rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact (integral_deriv_of_mem_adjoin R' F _ hS r hr').2
  have halg : IsAlgebraic R' u := by
    have hc : s * h ^ N ∈ R' := h_loc_6735 (R.mul_mem h_lt_54 (R.pow_mem h_loc_4606 N))
    have hc0 : s * h ^ N ≠ 0 := mul_ne_zero hs0 hP
    refine ⟨Polynomial.C (⟨s * h ^ N, hc⟩ : R') * Polynomial.X - Polynomial.C ⟨s * (h ^ N * u), h_loc_6735 ha⟩,
      ?_, ?_⟩
    · intro h0
      have := congrArg (fun p => Polynomial.coeff p 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at this
      apply hc0
      simpa using congrArg Subtype.val this
    · simp [Polynomial.aeval_def, Polynomial.eval₂_sub, mul_assoc]
  have h_loc_23654 : IsIntegral R' (h ^ (2 * N) * (F u / u)) := by
    rw [pow_mul', log_derivative_product_identity F hu hs0 h_ne_zero_1008 hP]
    have hPR : h ^ N ∈ R := R.pow_mem h_loc_4606 N
    refine IsIntegral.sub (IsIntegral.sub ?_ ?_) ?_
    · exact (((is_integral_trans h_loc_6735 (hF _ ha)).mul (is_integral_of_mem_subalgebra_3 (h_loc_6735 ha'))).mul
        (is_integral_of_mem_subalgebra_3 hinv.1)).mul (is_integral_of_mem_subalgebra_3 hinv.2)
    · exact (is_integral_of_mem_subalgebra_3 (h_loc_6735 (R.pow_mem hPR 2))).mul
        ((is_integral_trans h_loc_6735 (hF _ h_lt_54)).mul (is_integral_of_mem_subalgebra_3 hinv.1))
    · exact (is_integral_of_mem_subalgebra_3 (h_loc_6735 hPR)).mul (is_integral_trans h_loc_6735 (hF _ hPR))
  have := h_arg_8762 K R' F h u (2 * N) trivial h_loc_7319 h_mem_1705 (h_loc_6735 h_loc_4606) hh (is_integral_trans h_loc_6735 h_loc_577) halg h_loc_23654
  exact mem_of_integral_fraction O R' h_mem_2444 this

end finite_family_submodule_condition

open w_arith.log_derivative_unit_det_criterion.finite_family_submodule_condition in
theorem number_field_valuation_condition_157 : valuation_estimate_condition_1 := by
  classical
  intro dual ext h_arg_8762 G h_arg_12706 E _ O g A h u s s' N D h_arg_81 hy hcard hA hh hs hs' hadj hD
  obtain ⟨ι, hfin, ξ, R, hξ, h_loc_25209, h_arg_10736, h_loc_7541, h_mem_1190, h_arg_8978⟩ := h_arg_12706 E O g h_arg_81 hy hcard
  have := Fintype.ofFinite ι
  obtain ⟨DomainScaleBound, -, h_le_2598⟩ := dual E.K ⊥ ι ξ ((FieldExtensionData.valued_extension_condition_2.transcendence_basis_bot_iff ξ).2 hξ)
  have h_ne_zero_246 : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ E.K E.K := fun j => ξ j • DomainScaleBound j
  have h_loc_23922 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * DomainScaleBound j (ξ k) = _
    rw [h_le_2598]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  have h_le_214 : ∀ j k, ∃ c : ℚ, F j (ξ k) = c • ξ k := fun j k =>
    ⟨if j = k then 1 else 0, by rw [h_loc_23922]; split_ifs <;> simp⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext E.K ⊥ E.K ι ξ ((FieldExtensionData.valued_extension_condition_2.transcendence_basis_bot_iff ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, FieldExtensionData.valued_extension_condition_2.sum_smul_derivation_apply_1, sub_eq_zero]
      simp_rw [h_loc_23922]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h), div_mul_cancel₀ _ (h_ne_zero_246 k)]
  have h_le_1577 : Algebra.adjoin ℚ A ≤ R :=
    Algebra.adjoin_le fun a ha => h_mem_1190 a trivial (hA a (Set.mem_insert_of_mem _ ha)).1
      (hA a (Set.mem_insert_of_mem _ ha)).2
  have hmem : ∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ R := fun a ha => h_le_1577 (hadj a ha)
  have weighted_polynomial_element_1 := hA h (Set.mem_insert _ _)
  have h_loc_5629 : ∀ j, F j u / u ∈ O := fun j =>
    derivation_algebraic_size_bound h_arg_8762 O R h_arg_10736 h_loc_7541 (F j) (h_arg_8978 (F j) (h_le_214 j)).1 N hh (h_mem_1190 h trivial weighted_polynomial_element_1.1 weighted_polynomial_element_1.2)
      ((h_arg_8978 (F j) (h_le_214 j)).2 h trivial weighted_polynomial_element_1.1) hs hs' (hmem _ (by simp)) (hmem _ (by simp))
      (hmem _ (by simp)) (hmem _ (by simp))
  have h_loc_16179 : ∀ j, D (ξ j) / ξ j ∈ O := fun j =>
    (O.valuation_le_one_iff _).1 (hD (ξ j) trivial (h_loc_25209 j)).1
  have h_loc_14607 : D u = ∑ j, D (ξ j) / ξ j * F j u := by
    rw [← FieldExtensionData.valued_extension_condition_2.sum_smul_derivation_apply_1, ← hsum]
  rw [h_loc_14607, Finset.sum_div]
  exact sum_mem fun j _ => by rw [mul_div_assoc]; exact O.mul_mem _ _ (h_loc_16179 j) (h_loc_5629 j)

end w_arith.log_derivative_unit_det_criterion
