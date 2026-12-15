import P.DenominatorClearedOfDvd_M75483
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ThetaFieldPolynomialCondition_M18965
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix IsHypersurfacePresentation
open Top (BoundedLieFiltration)
open multivariate_polynomial_analytic_hypothesis (Pad_200)
open RankedValueSpace (root_coordinate_condition_2 root_datum_compatible)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
theorem integral_interfield_polynomial : theta_field_polynomial_of_even_theta_integrality := by
  intro h_le_902 h_loc_15776 h_arg_8843 h_arg_5846 h_arg_12082 S h_loc_14483 D aeval_factorization
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := h_loc_14483 D aeval_factorization
  obtain ⟨c₁, -, hF⟩ := h_arg_12082 D (S.C D) g aeval_factorization
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨h_loc_18302, dif_105, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 dif_105
  have hX : x ∈ D.X := hm.1.1
  have trace_bound_of_entry_bounds : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials δ₀ x = x := fixed_of_fixed_on_subspace hm hfix
  have h_linIndep_16 : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := h_loc_18302.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := trace_bound_of_entry_bounds
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have h_loc_12425 : D.Hom D δ₀⁻¹ :=
    (h_arg_8843 D x hX δ₀⁻¹ h_linIndep_16 (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, h_diff_20⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have h_loc_2456 : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := exists_nat_mul_integral h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose exists_continuous_polynomial_divided_difference h_loc_4993 h_arg_14366 using h_loc_2456
  obtain ⟨P, hP, h_loc_13041⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ definable_coordinate_bounds δ₀, ∀ b' ∈ definable_coordinate_bounds δ₀, exists_continuous_polynomial_divided_difference (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, exists_continuous_polynomial_divided_difference (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => h_loc_4993 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => exists_continuous_polynomial_divided_difference (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, exists_continuous_polynomial_divided_difference (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw h_mem_44 => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have h_loc_10654 : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have h_lt_450 : c + c₁ + 1 < q := by
    by_contra hle
    exact h_loc_10654 _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have val_151 : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀)) ha)⟩
  have h_loc_4452 : w.σ ζ = ζ := frobenius_fixes_of_one val_151 ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, h_loc_3428⟩ := hE q w (by omega) hw.1 h_loc_4452
  have h_ne_zero_818 := hF q e h_loc_3428 (by omega)
  have h_loc_1609 : EquivariantDomainMap e x δ₀ := by
    obtain ⟨wt, hwt⟩ := ad_eigenvalue_of_block_weight hm hs
    refine ⟨e.cm x hX (sd_eq_zero_of_root_coordinate hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (h_loc_10654 d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, h_loc_18302, δ₀⁻¹, h_loc_12425, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨denominator_cleared_of_dvd _ (h_diff_20 i j).1, denominator_cleared_of_dvd _ (h_diff_20 j i).2⟩⟩, trace_bound_of_entry_bounds, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀))
          (IntermediateField.subset_adjoin ℚ (definable_coordinate_bounds δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases h_ne_zero_1195 : b = b'
    · rw [h_ne_zero_1195]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have h_loc_14205 : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub h_loc_14205).isAlgebraic.inv.isIntegral
      have h1 := abs_le_one_of_integral_1 e.v.nonarchimedean_sum_le_one_mul (h_arg_14366 _ hint)
      have h2 := padic_abs_nat_of_not_dvd e.v (h_loc_10654 _ ((h_loc_13041 b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 h_ne_zero_1195)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, h_loc_2998⟩, hαx, h_loc_1912, h_le_7000⟩ := h_ne_zero_818 x δ₀ h_loc_1609 x u h_mem_44
  refine ⟨α, ⟨h_loc_2998.2.1, ?_, ?_⟩, h_loc_1912, fun z k a h_loc_8439 integral_linear_independence hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := h_loc_2998
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, h_le_3771⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : complex_coordinate_condition D.n ℤ, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (denominator_cleared_of_dvd _ (h_le_3771 i))
    have h_loc_5765 : ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') = 0 := by
      rw [ha']; exact ad_residue_eq_zero hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := h_le_902 D (S.C D) e.v.σ x u h_mem_44 a' h_loc_5765
    suffices hs' : α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra eva_108
    have hr : (α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') i - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' i ≠ 0 := sub_ne_zero.2 eva_108
    have hs0 : ((α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') i - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, h_arg_5195⟩ : ∃ r : ℚ, r = (α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') i - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' i := ⟨_, rfl⟩
    rw [← h_arg_5195] at hs0
    obtain ⟨M, h_arg_5284⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have := PolynomialMethods.Y.EtaleSolution.transfer_definable_iff_from_distinguished_model h_arg_5284.le
    have first_period_eq : 0 < M := by rw [h_arg_5284]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (h_arg_5284 ▸ h))))
    obtain ⟨sec_103, A, hA⟩ := h_loc_1912 M first_period_eq hMq
    obtain ⟨K1, hK1⟩ := hT M i first_period_eq
    have e1 := congrFun (congrArg (· *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, invariant_under_mul_vec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have h_loc_4700 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ sec_103 * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ sec_103 * K1) := by
      rw [h_arg_5195]
      have h0 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ sec_103 * h_loc_4700
    have int_109 : ((q : ℤ) ^ sec_103 * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ sec_103 * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ sec_103 * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ sec_103 * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have h_loc_17015 : M ∣ q ^ sec_103 * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ int_109.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have h_loc_17564 : M ∣ r.num.natAbs := (hMq.pow_right sec_103).dvd_of_dvd_mul_left h_loc_17015
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) h_loc_17564
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have abv_100 : r.num.natAbs < M := by rw [h_arg_5284]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 abv_100)
  · exact h_le_7000 1 1 (Nat.coprime_one_left q) (weighted_pullback_identity D)
      (by show (1 : transform_compatible D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a h_loc_8439 integral_linear_independence (by rw [Matrix.one_mul]; exact hza)
end finite_scale_index.has_prescribed_valuation_exponents
