import P.ScaledAffineSubstitutionMemIdeal_M43834
import P.ExistsSubsetShiftOfNormLe_M66270

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Polynomial w_arith.D w_arith.D.CharacteristicPhaseAction w_arith.D.CommonModulusApproximation_1

variable {F : Type} [Field F] [NumberField F]

theorem exists_monic_same_degree {a N : ℕ} {G : (OrthogonalTripotentDecomposition F)[X]} {α β : F} {lam : OrthogonalTripotentDecomposition F} (hD : Data_1 a N G α β lam)
    {m : 𝓞 F} (hm0 : m ≠ 0) {B ℓ : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (h_le_1496 : w_arith.translated_modular_norm.lie_hom_of_commutator m ≤ B)
    (h_loc_7876 : ∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧ w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ B)
    (h_arg_9973 : ∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ B)
    (h_loc_5750 : ∃ y : 𝓞 F, (y : F) = m * α ∧ w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ B)
    (h_loc_4736 : ∃ y : 𝓞 F, (y : F) = m * β ∧ w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ B)
    (j : ℕ) (hj : Real.log (1 + j) ≤ ℓ) :
    ∃ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_arg_5326 : MvPolynomial (Fin 2) (𝓞 F)),
      map_integral_polynomial rational_matrix_algebra_extension_condition = G.map (affine_substitution_1 (m : F) (j : F) : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition F) ∧
      WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition ∧ Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F)) ∧
      (∀ i e, w_arith.translated_modular_norm.lie_hom_of_commutator ((rational_matrix_algebra_extension_condition.coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ)) ∧
      (∀ i e, w_arith.translated_modular_norm.lie_hom_of_commutator (((derivative rational_matrix_algebra_extension_condition).coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) + N) ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator α₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧ w_arith.translated_modular_norm.lie_hom_of_commutator β₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧
      ∀ e, w_arith.translated_modular_norm.lie_hom_of_commutator (h_arg_5326.coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) := by
  classical
  set R := (algebraMap (𝓞 F) F).range with h_loc_18331
  set M : ℝ := (a + 1) * (N + 1) * (1 + B + ℓ) with h_arg_5284
  have ha := hD.a1
  have hN := hD.N2
  have definable_is_homogeneous : (m : F) ≠ 0 := by exact_mod_cast hm0
  have h_loc_23553 : Real.log (max 1 (house (m : F))) ≤ B := h_le_1496
  have h_loc_20603 : ∀ i e, Real.log (max 1 (house ((m : F) * (G.coeff i).coeff e))) ≤ B := fun i e => by
    obtain ⟨y, hy, hl⟩ := h_loc_7876 i e
    rw [← hy]
    exact hl
  have h_loc_19927 : ∀ e, Real.log (max 1 (house ((m : F) * lam.coeff e))) ≤ B := fun e => by
    obtain ⟨y, hy, hl⟩ := h_arg_9973 e
    rw [← hy]
    exact hl
  have h_mem_879 : ∀ i e, (m : F) * (G.coeff i).coeff e ∈ R := fun i e => by
    obtain ⟨y, hy, -⟩ := h_loc_7876 i e
    exact ⟨y, hy⟩
  have h_loc_3376 : ∀ e, (m : F) * lam.coeff e ∈ R := fun e => by
    obtain ⟨y, hy, -⟩ := h_arg_9973 e
    exact ⟨y, hy⟩
  obtain ⟨h_arg_10245, h_loc_22157, h_le_2610⟩ := h_loc_5750
  obtain ⟨h_arg_11541, h_loc_23431, h_le_2146⟩ := h_loc_4736
  have hR1 : (1 : ℝ) ≤ (a + 1) * (N + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a),
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h_le_2943 : 1 + B + ℓ ≤ M := by rw [h_arg_5284]; nlinarith
  have first_period_eq : 0 ≤ M := by linarith
  have hcz : ∀ e, (0 : OrthogonalTripotentDecomposition F).coeff e = 0 := fun e => by simp
  have h_loc_12309 : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  have h_le_4422 : G.coeff N = 1 := by
    have := hD.form.monic.coeff_natDegree
    rwa [hD.form.deg] at this
  have h_le_6322 : ∀ i, (G.map (affine_substitution_1 (m : F) (j : F) : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := scaled_affine_substitution_mem_ideal (G.coeff i) m j 0 (fun e _ => h_mem_879 i e) (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [binary_weight_eq_sum] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        omega)
      rwa [pow_zero, map_one, one_mul] at h
    · rw [hi, h_le_4422, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨rational_matrix_algebra_extension_condition, h_ne_zero_631⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_le_6322 i))
  have h_loc_9834 : map_integral_polynomial rational_matrix_algebra_extension_condition = G.map (affine_substitution_1 (m : F) (j : F) : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition F) := h_ne_zero_631
  obtain ⟨h_arg_5326, h_le_621⟩ := RingHom.mem_range.1
    (scaled_affine_substitution_mem_ideal lam m j 2 (fun e _ => h_loc_3376 e) (fun e _ => by omega))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem ⟨h_arg_10245, h_loc_22157⟩ (R.mul_mem (natCast_mem R j) ⟨h_arg_11541, h_loc_23431⟩))
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h_loc_5004 : Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (h_arg_11541 : F) (h_arg_5326.map (algebraMap (𝓞 F) F)) := by
    rw [h_loc_9834, h_le_621, hα₁', h_loc_23431]
    exact tripotent_polynomial_substitution hD definable_is_homogeneous (j : F)
  have hne_107 : WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition := weighted_monic_of_map RingOfIntegers.coe_injective (CommonFormallyEtaleHypersurfaceChart.weighted_monic_of_singular_chart_1 h_loc_5004.form)
  have h_loc_9431 : ∀ i e, (((rational_matrix_algebra_extension_condition.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (affine_substitution_1 (m : F) (j : F) : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition F)).coeff i).coeff e := by
    intro i e
    rw [← h_loc_9834, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have h_loc_1919 : ∀ i e, w_arith.translated_modular_norm.lie_hom_of_commutator ((rational_matrix_algebra_extension_condition.coeff i).coeff e) ≤ M := by
    intro i e
    unfold w_arith.translated_modular_norm.lie_hom_of_commutator
    rw [h_loc_9431, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have hn1 : 1 ≤ a * (N - i) + 0 := by
        have h1 : 1 ≤ N - i := by omega
        have h2 := Nat.mul_le_mul ha h1
        omega
      have h := affine_substitution_height_bound (hD.form.hom i hi.le) (m : F) j 0 hn1 hB hℓ h_loc_23553
        (h_loc_20603 i) hj e
      rw [pow_zero, map_one, one_mul] at h
      refine h.trans ?_
      have hn : ((a * (N - i) : ℕ) : ℝ) ≤ (a + 1) * (N + 1) := by
        have : a * (N - i) ≤ (a + 1) * (N + 1) :=
          Nat.mul_le_mul (Nat.le_succ a) ((Nat.sub_le N i).trans (Nat.le_succ N))
        exact_mod_cast this
      have form_nonneg_of_mem : (0 : ℝ) ≤ ((a * (N - i) : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hn form_nonneg_of_mem ⊢
      rw [h_arg_5284]
      nlinarith
    · have hle : house (((affine_substitution_1 (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            house_zero]
          exact zero_le_one
        · rw [← hi, h_le_4422, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [house_one]
          · rw [house_zero]
            exact zero_le_one
      rw [log_max_house_eq_zero hle]
      exact first_period_eq
  have h_loc_13077 : ∀ e, w_arith.translated_modular_norm.lie_hom_of_commutator (h_arg_5326.coeff e) ≤ M := by
    intro e
    unfold w_arith.translated_modular_norm.lie_hom_of_commutator
    have hce : ((h_arg_5326.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * affine_substitution_1 (m : F) (j : F) lam).coeff e := by
      rw [← h_le_621, MvPolynomial.coeff_map]
    rw [hce]
    have h := affine_substitution_height_bound hD.homogeneous_pred (m : F) j 2 (by omega) hB hℓ h_loc_23553 h_loc_19927 hj e
    refine h.trans ?_
    have e1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub ha]; simp
    rw [e1]
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h2 : (a : ℝ) - 1 + (a - 1 + 2) * B + (a - 1) * ℓ ≤ (a + 1) * (1 + B + ℓ) := by nlinarith
    have h3 : (a + 1 : ℝ) * (1 + B + ℓ) ≤ M := by
      rw [h_arg_5284]
      have : (0 : ℝ) ≤ (a + 1) * N * (1 + B + ℓ) := by positivity
      nlinarith
    push_cast
    linarith
  have h_loc_5756 : w_arith.translated_modular_norm.lie_hom_of_commutator α₁ ≤ M := by
    unfold w_arith.translated_modular_norm.lie_hom_of_commutator
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (ℓ + B) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring, ← h_loc_22157, ← h_loc_23431]
      calc house ((h_arg_10245 : F) + (j : F) * (h_arg_11541 : F)) ≤ house (h_arg_10245 : F) + house (j : F) * house (h_arg_11541 : F) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp B + j * Real.exp B := by
            rw [house_nat_cast_1]
            exact add_le_add (house_le_exp_of_height_bound h_le_2610) (mul_le_mul_of_nonneg_left (house_le_exp_of_height_bound h_le_2146)
              (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp B := by ring
        _ ≤ Real.exp ℓ * Real.exp B :=
            mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by positivity)).1 hj) (Real.exp_pos _).le
        _ = Real.exp (ℓ + B) := (Real.exp_add _ _).symm
    refine (log_max_house_le (by positivity) h).trans ?_
    linarith
  have h_loc_12144 : w_arith.translated_modular_norm.lie_hom_of_commutator h_arg_11541 ≤ M := by linarith
  have h_loc_20842 : ∀ i e, w_arith.translated_modular_norm.lie_hom_of_commutator (((derivative rational_matrix_algebra_extension_condition).coeff i).coeff e) ≤ M + N := by
    intro i e
    unfold w_arith.translated_modular_norm.lie_hom_of_commutator
    have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    rw [coeff_derivative_cast, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤ Real.exp (M + N) := by
        have e1 : ((((i : 𝓞 F) + 1) * (rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [house_nat_cast_1, Real.exp_add, mul_comm (Real.exp M)]
        refine mul_le_mul ?_ (house_le_exp_of_height_bound (h_loc_1919 (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      exact log_max_house_le (by positivity) h1
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hne_107.deg]; omega), h_loc_12309, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, house_zero]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  exact ⟨rational_matrix_algebra_extension_condition, α₁, h_arg_11541, h_arg_5326, h_loc_9834, hne_107, h_loc_5004, h_loc_1919, h_loc_20842, h_loc_5756, h_loc_12144, h_loc_13077⟩

end w_arith.AllDegreesForm_1
