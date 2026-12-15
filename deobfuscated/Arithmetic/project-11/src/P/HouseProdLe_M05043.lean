import P.Kappa26_M04381
import P.NumberFieldIdealConditionHolds_M55077

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith


section Field
variable {F : Type} [Field F] [NumberField F]

theorem house_prod_le_1 {ι : Type*} (s : Finset ι) (f : ι → F) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem house_det_le_2 {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (E : ℝ)
    (hE : ∀ i j, house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  rw [Matrix.det_apply']
  calc house (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin m), house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i) :=
        house_sum_le_sum_house _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), E ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hε : house ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
          rw [house_intCast]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
            ≤ house ((Equiv.Perm.sign σ : ℤ) : F) * house (∏ i, M (σ i) i) := house_mul_le _ _
          _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact house_prod_le_1 _ _
          _ ≤ ∏ _i : Fin m, E := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => hE _ _
          _ = E ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = m.factorial * E ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem coe_eval_auxiliary_family {N : ℕ} (y : Fin (N - 1) → Fin N → 𝓞 F) (j : Fin N) :
    ((eval_auxiliary_family y j : 𝓞 F) : F) = eval_auxiliary_family (fun b i => ((y b i : 𝓞 F) : F)) j := by
  simp only [eval_auxiliary_family, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

theorem house_eval_auxiliary_family_le {N : ℕ} (y : Fin (N - 1) → Fin N → F) (E : ℝ) (hE : ∀ b i, house (y b i) ≤ E)
    (j : Fin N) : house (eval_auxiliary_family y j) ≤ (N - 1).factorial * E ^ (N - 1) := by
  have h1 : house ((-1 : F) ^ (j : ℕ)) = 1 := by
    have : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
    rw [house_pow, this, one_pow]
  unfold eval_auxiliary_family
  calc house ((-1 : F) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skip_index j i)))
      ≤ house ((-1 : F) ^ (j : ℕ)) *
          house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skip_index j i))) :=
              house_mul_le _ _
    _ = house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skip_index j i))) := by
      rw [h1, one_mul]
    _ ≤ _ := house_det_le_2 _ E fun b i => hE b _

end Field

theorem independence_bound_of_field_estimates (hMN : packing_polynomial_condition_3) (h_loc_13446 : fueter_polya_condition_1) (hP : binary_packing_condition) :
    coordinate_field_bound_condition kappa27_1 := by
  intro N q d t u hN F _ _ hd B y hy J h_le_870 blo_104 ξ hξ h_loc_14558 h_loc_18796
  obtain ⟨aeval_smul_of_homogeneous_2, -, -, -, hint, -, h_loc_14542, -⟩ := number_field_ideal_condition_holds_1
  have hcoe : ∀ j, ((eval_auxiliary_family y j : 𝓞 F) : F) = eval_auxiliary_family (fun b i => ((y b i : 𝓞 F) : F)) j := coe_eval_auxiliary_family y
  obtain ⟨μ, hμ, h_ne_zero_1117⟩ := hMN N F hN (fun b i => ((y b i : 𝓞 F) : F)) hy ξ hξ h_loc_14558
  obtain ⟨X, hX⟩ : ∃ X : Fin N → F, X = eval_auxiliary_family (fun b i => ((y b i : 𝓞 F) : F)) := ⟨_, rfl⟩
  rw [← hX] at h_ne_zero_1117
  have h_loc_1772 : ∀ j, ((eval_auxiliary_family y j : 𝓞 F) : F) = X j := fun j => by rw [hcoe, hX]
  have h_loc_10645 : X = μ • ξ := funext fun j => by simp [h_ne_zero_1117 j]
  have h_mem_2113 : X ≠ 0 := by rw [h_loc_10645]; exact smul_ne_zero hμ hξ
  have h_le_6348 : affineHeight_1 X = affineHeight_1 ξ := by rw [h_loc_10645]; exact aeval_smul_of_homogeneous_2 F N ξ μ hμ
  obtain ⟨j₁, j₂, hj, hX1, h_cont_93⟩ := h_loc_13446 N F hN X h_mem_2113
  have h_loc_13027 : eval_auxiliary_family y j₁ ≠ 0 := fun h => hX1 (by simpa [h] using (h_loc_1772 j₁).symm)
  obtain ⟨a, cc, g, s₀, t₀, M₀, sec_103, h_loc_15441, first_period_eq, h_arg_10485, hr1, rea_104, h_loc_9115, hcc, log_height_le_of_size_bound, hg, hnorm⟩ :=
    hP d F hd (eval_auxiliary_family y j₁) (eval_auxiliary_family y j₂) h_loc_13027
  have h_loc_7251 : (![((eval_auxiliary_family y j₁ : 𝓞 F) : F), ((eval_auxiliary_family y j₂ : 𝓞 F) : F)] : Fin 2 → F) = ![X j₁, X j₂] := by
    rw [h_loc_1772, h_loc_1772]
  obtain ⟨H, hH⟩ : ∃ H, H = affineHeight_1 (![X j₁, X j₂] : Fin 2 → F) := ⟨_, rfl⟩
  rw [h_loc_7251, ← hH] at log_height_le_of_size_bound hnorm
  rw [← hH] at h_cont_93
  obtain ⟨S, hS⟩ : ∃ S, S = number_field_degree_constant F d := ⟨_, rfl⟩
  rw [← hS] at log_height_le_of_size_bound hnorm hg h_arg_10485
  have has_matrix_derivative_at_ratio : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast has_matrix_derivative_at_ratio
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := (h_loc_14542 F 0 0 (fun _ _ => 0) ∅).1
  have h_loc_13571 : 0 ≤ Real.log (integral_matrix_family_height B) := Real.log_nonneg (le_max_left _ _)
  have h_loc_12741 : 1 ≤ packing_matrix_height B := by unfold packing_matrix_height; linarith
  have hA : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hU : (1 : ℝ) ≤ (u : ℝ) + 1 := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold number_field_degree_constant; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_le_7875 : S ≤ 16 * ((d : ℝ) + 1) ^ 2 * packing_matrix_height B := by
    rw [hS]; unfold number_field_degree_constant kappa3_1 packing_matrix_height; push_cast
    have h0 : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 + Real.log |(discr F : ℝ)| ≤ 1 + Real.log |(discr F : ℝ)| + Real.log
          (integral_matrix_family_height B) by linarith) h0
    linarith
  have hc : ((kappa27_1 N q d t u : ℕ) : ℝ) =
      2 * (N.factorial : ℝ) + 64 * (((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N) := by
    unfold kappa27_1; push_cast; ring
  rw [hc] at blo_104
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N := ⟨_, rfl⟩
  rw [← hP'] at blo_104
  have hfac : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_loc_22627 : ((d : ℝ) + 1) ^ 2 ≤ P := by
    rw [hP']
    have h1 : ((d : ℝ) + 1) ^ 2 * 1 ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) * (((u : ℝ) + 1) * N)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hU (by linarith))) (by positivity)
    calc ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := h1
      _ = _ := by ring
  have hP0 : 0 ≤ P := le_trans (by positivity) h_loc_22627
  have h_loc_7132 : 0 < J := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ 2 * N.factorial + 64 * P by linarith) h_loc_12741 (by norm_num)
        (by linarith)
    linarith
  have hm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h_le_1245 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ P := by
    rw [hP']
    have h1 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
      calc (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h2 : ((u : ℝ) + 1) * ((N : ℝ) - 1) ≤ ((u : ℝ) + 1) * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ ((d : ℝ) + 1) ^ 3 * (((u : ℝ) + 1) * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have decode_assignment : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ J := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤
        4 * d * (16 * ((d : ℝ) + 1) ^ 2 * packing_matrix_height B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      gcongr
    have h2 : 4 * (d : ℝ) * (16 * ((d : ℝ) + 1) ^ 2 * packing_matrix_height B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) =
        64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * packing_matrix_height B := by ring
    have h3 : 64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * packing_matrix_height B ≤
        64 * P * packing_matrix_height B := by gcongr
    have h4 : 0 ≤ 2 * (N.factorial : ℝ) * packing_matrix_height B := by positivity
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 1 / (8 * (N : ℝ))) * J := ⟨_, rfl⟩
  have h_mem_1528 : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) h_loc_7132.le
  obtain ⟨h_loc_19327, h_lt_325⟩ : ∃ h_loc_19327 : ℝ, h_loc_19327 = Real.log ((N - 1).factorial : ℝ) + ((N - 1 : ℕ) : ℝ) * Y :=
      ⟨_, rfl⟩
  have h_loc_16669 : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_loc_14361 : 0 ≤ h_loc_19327 := by
    rw [h_lt_325]; exact add_nonneg (Real.log_nonneg h_loc_16669) (mul_nonneg (Nat.cast_nonneg _) h_mem_1528)
  have h_loc_18099 : ∀ b i, house (((y b i : 𝓞 F) : F)) ≤ Real.exp Y := fun b i => by
    have h1 := h_le_870 b i
    rw [← hY] at h1
    unfold translated_modular_norm.lie_hom_of_commutator at h1
    calc house (((y b i : 𝓞 F) : F)) ≤ max 1 (house (((y b i : 𝓞 F) : F))) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (house (((y b i : 𝓞 F) : F))))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h1
  have h_loc_10002 : ∀ j, house (X j) ≤ Real.exp h_loc_19327 := fun j => by
    rw [hX]
    refine (house_eval_auxiliary_family_le _ _ h_loc_18099 j).trans (le_of_eq ?_)
    rw [h_lt_325, Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
  have hlh : ∀ j, translated_modular_norm.lie_hom_of_commutator (eval_auxiliary_family y j) ≤ h_loc_19327 := fun j => by
    unfold translated_modular_norm.lie_hom_of_commutator
    rw [h_loc_1772]
    calc Real.log (max 1 (house (X j))) ≤ Real.log (max 1 (Real.exp h_loc_19327)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (h_loc_10002 j))
      _ = h_loc_19327 := by rw [max_eq_right (Real.one_le_exp h_loc_14361), Real.log_exp]
  have h_le_121 : H ≤ h_loc_19327 := by
    rw [hH]
    refine hint F 2 _ h_loc_19327 (fun h => hX1 (by simpa using congrFun h 0)) ?_ ?_
    · intro k
      fin_cases k
      · show IsIntegral ℤ (X j₁)
        exact h_loc_1772 j₁ ▸ RingOfIntegers.isIntegral_coe (eval_auxiliary_family y j₁)
      · show IsIntegral ℤ (X j₂)
        exact h_loc_1772 j₂ ▸ RingOfIntegers.isIntegral_coe (eval_auxiliary_family y j₂)
    · intro k
      fin_cases k
      · exact h_loc_10002 j₁
      · exact h_loc_10002 j₂
  have E2 : h_loc_19327 + S ≤ N * J := by
    have h1 : Real.log ((N - 1).factorial : ℝ) ≤ N.factorial := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_loc_16669)
      have h2 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
      linarith
    have h2 : ((N - 1 : ℕ) : ℝ) * Y ≤ ((N : ℝ) - 7 / 8) * J := by
      rw [hY, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have h3 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) ≤ (N : ℝ) - 7 / 8 := by
        have h4 : ((N : ℝ) - 1) / (8 * N) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h5 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) =
            (N : ℝ) - 1 + ((N : ℝ) - 1) / (8 * N) := by
          rw [mul_add, mul_one, mul_one_div]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 h_loc_7132.le
    have h3 : (N.factorial : ℝ) + 16 * ((d : ℝ) + 1) ^ 2 * packing_matrix_height B ≤ 7 / 8 * J := by
      have h4 : (N.factorial : ℝ) ≤ N.factorial * packing_matrix_height B :=
          le_mul_of_one_le_right (by positivity) h_loc_12741
      have h5 : 16 * ((d : ℝ) + 1) ^ 2 * packing_matrix_height B ≤ 16 * P * packing_matrix_height B := by gcongr
      have abv_100 : 0 ≤ (N.factorial : ℝ) * packing_matrix_height B := by positivity
      have h7 : 0 ≤ P * packing_matrix_height B := mul_nonneg hP0 (by linarith)
      linarith
    rw [h_lt_325]
    linarith
  have h_loc_11970 : J < ((u : ℝ) + 1) * ((N : ℝ) - 1) * H := by
    rw [h_le_6348.symm] at h_loc_18796
    have h1 : J / ((u : ℝ) + 1) < ((N : ℝ) - 1) * H := lt_of_lt_of_le h_loc_18796 h_cont_93
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have h_loc_12807 : 4 * d * S ≤ H := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) <
        H * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have h_loc_3168 : S ≤ H / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwb : (N : ℝ) + 1 ≤ initial_kappa_bound N q d t := by
    have : N + 1 ≤ initial_kappa_bound N q d t := by unfold initial_kappa_bound; omega
    exact_mod_cast this
  have h_le_8722 : H / J * J = H := div_mul_cancel₀ H h_loc_7132.ne'
  have hsize : ∀ x ∈ [a, cc, s₀, t₀], translated_modular_norm.lie_hom_of_commutator x ≤ (1 + 1 / (4 * (d : ℝ))) * (H / J) * J :=
      fun x hx => by
    rw [mul_assoc, h_le_8722]
    have h1 := log_height_le_of_size_bound x hx
    have h2 : (1 + 1 / (4 * (d : ℝ))) * H = H + H / (4 * d) := by ring
    linarith
  have h_le_1680 : ∀ x ∈ [a, cc, s₀, t₀], translated_modular_norm.lie_hom_of_commutator x ≤ (initial_kappa_bound N q d t : ℝ) * J := fun x hx => by
    have h1 := log_height_le_of_size_bound x hx
    have h2 := mul_le_mul_of_nonneg_right hwb h_loc_7132.le
    linarith
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hr1
    exact mul_ne_zero (Int.cast_ne_zero.2 first_period_eq) h_loc_13027 hr1
  refine ⟨j₁, j₂, sec_103, M₀, a, cc, g, s₀, t₀, H / J, ?_⟩
  exact
    { derivation_criterion_of_generators := hj
      valuation_automorphy_factor_le := h_loc_15441
      integer_ring_data_eq := first_period_eq
      integrality_witness_eq := by
        rw [hc, ← hP']
        have h1 : 16 * ((d : ℝ) + 1) ^ 2 * packing_matrix_height B ≤ 16 * P * packing_matrix_height B := by gcongr
        have h2 : 0 ≤ (N.factorial : ℝ) * packing_matrix_height B := by positivity
        have h3 : 0 ≤ P * packing_matrix_height B := mul_nonneg hP0 (by linarith)
        linarith
      exists_compatible_ring_extension := hr1
      primitive_extension_bound := rea_104
      pow_mem_span_of_homogeneous := h_loc_9115
      g_ne_zero := hg0
      coefficient_condition_eq := hcc
      h_pos := by
        rw [show ((u : ℝ) + 1) * ((N : ℝ) - 1) * (H / J) =
            ((u : ℝ) + 1) * ((N : ℝ) - 1) * H / J by ring,
          one_lt_div h_loc_7132]
        exact h_loc_11970
      h_le := by rw [div_le_iff₀ h_loc_7132]; linarith
      size_bound_eq := hsize a (by simp)
      size_bound := hsize cc (by simp)
      integer_ring_witness_eq := by
        have := max_le (hlh j₁) (hlh j₂)
        linarith
      left_bound_eq := h_le_1680 s₀ (by simp)
      right_bound_eq := h_le_1680 t₀ (by simp)
      norm := by
        rw [mul_assoc, h_le_8722]
        have := mul_le_mul_of_nonneg_right exists_normalized_moment_derivative hS0
        linarith }

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
