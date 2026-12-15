module
public import P.RecursiveGrowthLeUpperBound_M87490
public import P.FiniteDerivationApply_M23312
public import P.CoefficientHeightAddLe_M89604

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound is_independent_mod_prime PolynomialSubstitution_25
open Fintype (card)

theorem independence_mod_prime_1 : is_independent_mod_prime := by
  intro hPL h_loc_12207 automorphic_norm_condition_holds h_loc_23519 h_mem_251 hFH h_loc_20689 h_loc_8440 h_le_2234 h_loc_24591 h_arg_11011 h_arg_12599 hDF h_arg_13647 hCB h_le_7729 h_mem_1944 𝒢 a a' k A X L r J G Λ ι β _ _ _ f v u hk hka height_linear_forms_le hA h_loc_9909 h_loc_20530 hG h_loc_4582 hΛ h_loc_18763
  obtain ⟨backward_orbit_weight, h_arg_9278, h_arg_3720, hInv⟩ := h_loc_20530
  obtain ⟨θ, h_ne_zero_1249, hθ⟩ := h_loc_18763
  have hX : 2 ≤ X := h_loc_9909.2.2.2.1
  have h_le_7684 : 𝒢.s ≤ a' := h_loc_9909.1
  have h_le_3904 : a' ≤ L := h_loc_9909.2.1
  have h_lt_325 : 0 < L := h_loc_9909.2.2.1
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exact absurd (funext fun i => i.elim0) h_ne_zero_1249
    · exact h
  have h_le_5511 : 𝒢.s ≤ card ι := by simpa using h_arg_9278.fintype_card_le_finrank
  have h_le_3730 : card ι ≤ a := backward_orbit_weight.1.1
  have hrs : r + card β = 𝒢.s := by simpa using h_arg_3720.2
  have hra : r ≤ a := by omega
  have h_loc_20714 := (recursive_growth_le_upper_bound hra hka).trans height_linear_forms_le
  obtain ⟨h4, h_loc_13632, h_loc_15676⟩ : 4 ^ r ≤ a' ∧ 2 * a ≤ a' ∧
      (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ a' := by
    generalize 4 ^ r = P at h_loc_20714 ⊢
    generalize (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) = Q at h_loc_20714 ⊢
    omega
  have ha0 : 0 < a := by omega
  have hA1 : 1 ≤ A := (one_le_one_add_log_discr_1 a' 10).trans hA
  have h_loc_18478 : submodule_dimension_bound_of_span a' 10 ≤ A ^ (2 * r + 3) := hA.trans (Nat.le_self_pow (by omega) A)
  have h_le_4032 : ∀ N, N ≤ submodule_dimension_bound_of_span a' 10 → N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    (hN.trans h_loc_18478).trans (Nat.le_mul_of_pos_right _ h_lt_325)
  have h_le_6712 : ∀ N, N ≤ submodule_dimension_bound_of_span a' 10 → N * L ≤ A ^ (2 * r + 3) * L := fun N hN =>
    Nat.mul_le_mul_right _ (hN.trans h_loc_18478)
  have h_le_5132 : 1 + submodule_dimension_bound_of_span a' 9 ≤ submodule_dimension_bound_of_span a' 10 := by simpa [genus_bound_zero] using genus_bound_add_le_1 a' 0 9
  have extension_size_le : ∀ N, N ≤ submodule_dimension_bound_of_span a' 9 → L + N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    calc L + N ≤ L + N * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right N h_lt_325) L
      _ = (1 + N) * L := by ring
      _ ≤ A ^ (2 * r + 3) * L := Nat.mul_le_mul_right _ ((Nat.add_le_add_left hN 1).trans (h_le_5132.trans h_loc_18478))
  have hsq : ∀ N, N ≤ a' → N ^ 2 ≤ submodule_dimension_bound_of_span a' 10 := fun N hN =>
    have h1 : a' ≤ submodule_dimension_bound_of_span a' 1 := le_genus_bound_of_span_1 le_rfl
    calc N ^ 2 = N * N := sq N
      _ ≤ submodule_dimension_bound_of_span a' 1 * submodule_dimension_bound_of_span a' 1 := Nat.mul_le_mul (hN.trans h1) (hN.trans h1)
      _ = submodule_dimension_bound_of_span a' 2 := (genus_bound_add a' 1 1).symm
      _ ≤ submodule_dimension_bound_of_span a' 10 := genus_bound_mono a' (by norm_num)
  have blo_104 : ∀ N, N ≤ submodule_dimension_bound_of_span a' 10 → (N : ℝ) ≤ J := fun N hN => index_le_wronskian_bound h_loc_9909 (h_le_4032 N hN)
  have h_loc_13610 := ((h_loc_8440 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ h_loc_9909).2
  have hx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (backward_orbit_weight.1.2 l).2
  have hfR : ∀ l, 𝒢.EquivariantDomainMap X L (f l) := fun l => (backward_orbit_weight.1.2 l).1
  have h_loc_22012 : 𝒢.ArithmeticScaleConditions a' X L 4 := (h_loc_13610 a' L 0 h_le_7684 h_le_3904 h_lt_325).2.1 4 (extension_size_le _ (genus_bound_mono a' (by norm_num)))
  have h_loc_10498 : ∀ (h_loc_21800 : Germ ℚ) (d : Derivation ℚ h_loc_21800.K h_loc_21800.K), d ∈ Submodule.span h_loc_21800.K (Set.range h_loc_21800.D) :=
    fun h_loc_21800 d => by
      rw [(h_loc_8440 ℚ h_loc_21800 0 0 0).2.2.1 d]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_linIndep_22 : LinearIndependent ℚ (𝒢.exists_complementary_rank_minor (Sum.elim v u) f).row :=
    arithmetic_scale_derivation_bound h_loc_8440 h_le_2234 h_loc_22012 (by simpa using h_le_7684) h_arg_3720.1 (independent_triple_of_integral_condition h_loc_8440 𝒢 hX) hfR
      (fun _ => h_loc_10498 𝒢 _) h_arg_9278
  have h_linIndep_46 : LinearIndependent ℚ (𝒢.exists_complementary_rank_minor v f).row := by
    rw [derivation_matrix_sum_elim] at h_linIndep_22
    exact h_linIndep_22.comp Sum.inl Sum.inl_injective
  have hng : ¬ rational_matrix_bound_3 (𝒢.z.val ∘ f) (empty_row_matrix ι) (𝒢.exists_complementary_rank_minor v f) (2 * J) :=
    finite_index_derivation_criterion h_arg_12599 h_mem_251 h_loc_23519 h_loc_8440 h_le_2234 ha0
      ((h_loc_13610 a L _ (h_le_5511.trans h_le_3730) (by omega) h_lt_325).1
        (h_le_6712 _ ((genus_bound_monotone_1 9 (by omega)).trans (genus_bound_mono a' (by norm_num)))))
      ⟨backward_orbit_weight, h_arg_9278, h_arg_3720, hInv⟩ hG h_loc_4582
  have h_loc_19600 := contracting_graded_expansion_bound hFH _ _ θ hx backward_orbit_weight.2 (blo_104 _ (hsq r (by omega))) hΛ hθ hng
  obtain ⟨I₀, hI₀, -⟩ := contracting_expansion_estimate hPL h_loc_12207 automorphic_norm_condition_holds _ _ θ _ hx h_linIndep_46 hθ none
  set M₀ := jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I₀ with h_loc_3537
  set γ₀ := M₀⁻¹ *ᵥ θ with h_loc_18427
  have h_loc_7745 : M₀ *ᵥ γ₀ = θ := by
    rw [h_loc_18427, mulVec_mulVec, Matrix.mul_nonsing_inv M₀ (isUnit_iff_ne_zero.2 hI₀), one_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (show γ₀ ≠ 0 from fun h => h_ne_zero_1249 (by rw [← h_loc_7745, h, mulVec_zero]))
  
  have hτ : card {i : Fin r // i ≠ i₀} ≤ r - 1 := by
    have := Fintype.card_subtype_lt (p := fun i : Fin r => i ≠ i₀) (x := i₀) (by simp)
    rw [Fintype.card_fin] at this
    omega
  have matrix_polynomial_data_1 : 0 < submodule_dimension_bound_of_span a' 6 * L := Nat.mul_pos (genus_bound_pos a' 6) h_lt_325
  obtain ⟨𝒢', ε, c, X', L', h_le_7374, h_mem_1872, -, hs', hc, hT, h_arg_13621⟩ :=
    h_arg_11011 𝒢 a' X (submodule_dimension_bound_of_span a' 6 * L) (2 * A) J {i : Fin r // i ≠ i₀} (fun i => γ₀ i / γ₀ i₀) (by omega)
      (by have := genus_bound_mono a' (show 3 ≤ 10 by norm_num); omega)
      ((h_loc_13610 a' _ _ h_le_7684 (h_le_3904.trans (Nat.le_mul_of_pos_left L (genus_bound_pos a' 6))) matrix_polynomial_data_1).1
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans (genus_factor_power_bound hr h4 hA)))
  have hX' : 2 ≤ X' := h_arg_13621.2.2.2.1
  have h_le_5047 : 𝒢'.s ≤ a' := h_arg_13621.1
  have h_loc_22181 : L ≤ L' := (Nat.le_mul_of_pos_left L (genus_bound_pos a' 6)).trans h_mem_1872
  have h_le_769 : submodule_dimension_bound_of_span a' 6 ≤ L' := (Nat.le_mul_of_pos_right _ h_lt_325).trans h_mem_1872
  have h_le_7679 : a' ≤ L' := h_le_3904.trans h_loc_22181
  have h_lt_1178 : 0 < L' := h_lt_325.trans_le h_loc_22181
  have h_loc_1652 := ((h_loc_8440 ℚ 𝒢' a' X' L').2.2.2.2.2.2 _ _ h_arg_13621).2
  have h_le_3465 : L' + submodule_dimension_bound_of_span a' 6 ≤ 2 * A * L' :=
    calc L' + submodule_dimension_bound_of_span a' 6 ≤ L' + L' := Nat.add_le_add_left h_le_769 _
      _ = 2 * 1 * L' := by ring
      _ ≤ 2 * A * L' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hA1)
  have h_le_5122 : ∀ L₁ k₁, L₁ + submodule_dimension_bound_of_span a' k₁ ≤ L' + submodule_dimension_bound_of_span a' 6 → L' ≤ L₁ → 𝒢'.ArithmeticScaleConditions a' X' L₁ k₁ := fun L₁ k₁ h h' =>
    (h_loc_1652 a' L₁ 0 h_le_5047 (h_le_7679.trans h') (h_lt_1178.trans_le h')).2.1 k₁ (h.trans h_le_3465)
  have hc3 : ∀ j, j ≤ 5 → L' + submodule_dimension_bound_of_span a' j + submodule_dimension_bound_of_span a' 1 ≤ L' + submodule_dimension_bound_of_span a' 6 := fun j hj => by
    have h1 := genus_bound_add_le_1 a' j 1
    have h2 : submodule_dimension_bound_of_span a' (max j 1 + 1) ≤ submodule_dimension_bound_of_span a' 6 := genus_bound_mono a' (by omega)
    omega
  have h_le_3805 : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + submodule_dimension_bound_of_span a' j + submodule_dimension_bound_of_span a' j' ≤ L' + submodule_dimension_bound_of_span a' 5 := fun j j' hj hj' => by
    have h1 := genus_bound_add_le_1 a' j j'
    have h2 : submodule_dimension_bound_of_span a' (max j j' + 1) ≤ submodule_dimension_bound_of_span a' 5 := genus_bound_mono a' (by omega)
    omega
  have h_le_8790 : ∀ j, j ≤ 5 → L' + submodule_dimension_bound_of_span a' 5 + submodule_dimension_bound_of_span a' j ≤ L' + submodule_dimension_bound_of_span a' 6 := fun j hj => by
    have h1 := genus_bound_add_le_1 a' 5 j
    have h2 : submodule_dimension_bound_of_span a' (max 5 j + 1) ≤ submodule_dimension_bound_of_span a' 6 := genus_bound_mono a' (by omega)
    omega
  have h_loc_3417 : ∀ h_loc_21800 : Germ ℚ, h_loc_21800.z.val 0 = 0 := fun h_loc_21800 => by
    simp only [w_arith.V.FieldValuedPoint.val, h_loc_21800.z.A.zero_mem, ↓reduceDIte]
    exact map_zero h_loc_21800.z.φ
  have h_loc_14555 : ∀ h_loc_21800 : Germ ℚ, h_loc_21800.z.val 1 = 1 := fun h_loc_21800 => by
    simp only [w_arith.V.FieldValuedPoint.val, h_loc_21800.z.A.one_mem, ↓reduceDIte]
    exact map_one h_loc_21800.z.φ
  obtain ⟨n₁, v', u', hB', hlift, h_arg_4136⟩ :=
    h_arg_13647 𝒢 𝒢' ε X' L' (Fin r) β v u hX' ⟨independent_triple_mono (by omega) h_le_7374 h_loc_22181 h_arg_3720.1, h_arg_3720.2⟩
  have h_loc_3484 : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y) := fun y i => (hlift y).1 i
  have hnew : ∀ y i, v' (.inr i) (ε.j y) = 0 := fun y i => (hlift y).2.1 i
  have h_loc_14181 : 𝒢.ArithmeticScaleConditions a' X L 2 := (h_loc_13610 a' L 0 h_le_7684 h_le_3904 h_lt_325).2.1 2 (extension_size_le _ (genus_bound_mono a' (by norm_num)))
  have h_loc_12629 : 𝒢.IndependentTriple X L v := weighted_valuation_extension_compatibility h_arg_3720.1 Sum.inl Sum.inl_injective
  have hfU : 𝒢.ScaleSeparationBounds a' X L f := scale_separation_bounds_mono (by omega) (by omega) le_rfl le_rfl backward_orbit_weight.1
  have h_mem_1102 : ∀ i l, v i (f l) ∈ 𝒢.z.A := fun i l =>
    ((h_loc_8440 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (v i) h_loc_14181 (hfR l) (fun m => h_loc_12629.2 i m)).1
  have h_loc_17403 : ∀ l, 𝒢'.EquivariantDomainMap X' L' (ε.j (f l)) := fun l =>
    h_loc_24591.1 ℚ ℚ 𝒢 𝒢' ε X' L' _ (equivariant_domain_map_mono_1 (by omega) h_le_7374 h_loc_22181 (hfR l))
  have hfv' : ∀ l, 𝒢'.z.val (ε.j (f l)) = 𝒢.z.val (f l) := fun l => (embedding_mem_and_val_eq ε (hfR l).1).2
  have h_loc_20705 : 𝒢'.ScaleSeparationBounds a' X' L' (ε.j ∘ f) := ⟨by omega, fun l => ⟨h_loc_17403 l, by simp [hfv', hx]⟩⟩
  have hfne : ∀ l, ε.j (f l) ≠ 0 := fun l h0 => (h_loc_20705.2 l).2 (by simp [h0, h_loc_3417])
  set g₀ : Fin r → 𝒢'.K := fun i => if h : i = i₀ then 1 else c ⟨i, h⟩ with hg₀
  have h_loc_4135 : ∀ i, 𝒢'.EquivariantDomainMap X' L' (g₀ i) := fun i => by
    by_cases h : i = i₀
    · simpa [hg₀, h] using equivariant_domain_map_of_growth (𝒢 := 𝒢') (L := L') hX'
    · simpa [hg₀, h] using (hc ⟨i, h⟩).1
  have h_loc_9535 : 𝒢'.z.val ∘ g₀ = (γ₀ i₀)⁻¹ • γ₀ := funext fun i => by
    by_cases h : i = i₀
    · subst h
      simp [hg₀, inv_mul_cancel₀ hi₀, h_loc_14555]
    · simp [hg₀, h, (hc ⟨i, h⟩).2, div_eq_inv_mul]
  have h_loc_2012 : 𝒢'.IndependentTriple X' L' v' := weighted_valuation_extension_compatibility hB'.1 Sum.inl Sum.inl_injective
  
  obtain ⟨norm_leading_coeff_mul_le, valuation_det_le_of_span, b, hbF, h_loc_21399, h_le_2503⟩ := hCB 𝒢' a' X' L' (Fin r) (Fin r ⊕ Fin n₁) (ε.j ∘ f ∘ I₀) g₀ v'
    (h_le_5122 L' 4 (by have := genus_bound_mono a' (show 4 ≤ 6 by norm_num); omega) le_rfl)
    ⟨by simp; omega, fun i => h_loc_20705.2 (I₀ i)⟩ h_loc_4135 h_loc_2012 (h_arg_4136 hInv) ⟨i₀, by simp [hg₀]⟩
    (fun y => nonzero_jacobian_minor_coordinate_estimate ε f I₀ v v' h_loc_8440 h_loc_14181 h_loc_12629 hfU h_loc_3484 hI₀ y)
    (fun d hd h => vanishing_coordinate_jacobian_estimate ε f I₀ v v' h_loc_8440 h_loc_14181 h_loc_12629 hfU h_loc_3484 hnew hI₀ c hT d hd
      (fun i => by
        have := (h i).1
        rw [div_eq_zero_iff] at this
        exact this.resolve_right (hfne (I₀ i)))
      (fun i => by simpa [hg₀, i.2] using (h i.1).2))
  set R := 2 * r * a * k with h_loc_18331
  have hlo_118 : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos hr) ha0) hk
  set Y := a + r * (a * (2 * R + 1)) ^ r with hY
  have h_le_8482 : a * (2 * R + 1) ≤ Y :=
    ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_left _ _)
  have h_le_7321 : Y ≤ a' := (Nat.le_mul_of_pos_left Y (by omega)).trans h_loc_15676
  have h_le_2244 : R ≤ a' := ((Nat.le_succ_of_le (Nat.le_mul_of_pos_left R two_pos)).trans (Nat.le_mul_of_pos_left _ ha0)).trans (h_le_8482.trans h_le_7321)
  have h_le_3972 : 3 * card (Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_fin]
    have : 3 * r ≤ (2 * a + 5) * Y :=
      calc 3 * r ≤ 5 * a := by omega
        _ ≤ (2 * a + 5) * a := Nat.mul_le_mul_right a (by omega)
        _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (Nat.le_add_right a _)
    exact (this.trans h_loc_15676).trans (Nat.lt_two_pow_self).le
  set g : Fin r → 𝒢'.K := fun i => reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I₀) g₀ (v' (.inl i)) with hg
  have hgA := fun i => reflected_derivation_of_integral_coordinates ε f I₀ v v' h_loc_8440 h_loc_14181 h_loc_12629 hfU h_loc_3484 g₀ (fun i => (h_loc_4135 i).1) i
  have h_loc_6259 : 𝒢'.z.val ∘ g = (γ₀ i₀)⁻¹ • θ := funext fun i => by
    rw [Function.comp_apply, (hgA i).2, h_loc_9535, mulVec_smul, ← h_loc_3537, h_loc_7745]
  have h_loc_24338 : 𝒢'.z.val ∘ (ε.j ∘ f) = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have h_loc_21031 : 𝒢'.exists_complementary_rank_minor (v' ∘ Sum.inl) (ε.j ∘ f) = 𝒢.exists_complementary_rank_minor v f := by
    ext i l
    simp only [Germ.exists_complementary_rank_minor, Matrix.of_apply, Function.comp_apply, h_loc_3484]
    exact (embedding_mem_and_val_eq ε (h_mem_1102 i l)).2
  obtain ⟨n, f', h_arg_10620, h_arg_13528, hγ⟩ := h_mem_1944 𝒢' a' X' (L' + submodule_dimension_bound_of_span a' 3) R ((2 * a + 4) * J) ι (Fin r) (ε.j ∘ f)
    (v' ∘ Sum.inl) g (h_le_5122 _ 4 (by have := h_le_3805 3 4 (by norm_num) (by norm_num); have := genus_bound_mono a' (show 5 ≤ 6 by norm_num); omega) (by omega))
    h_le_2244 (scale_separation_bounds_mono (by omega) le_rfl le_rfl (by omega) h_loc_20705)
    (independent_triple_mono (by omega) le_rfl (by omega) (weighted_valuation_extension_compatibility h_loc_2012 Sum.inl Sum.inl_injective))
    (fun i => derivation_scale_estimate_1 h_loc_8440 _ _ _ (h_le_5122 L' 2 (by have := genus_bound_mono a' (show 2 ≤ 6 by norm_num); omega) le_rfl)
      h_le_3972 (fun i => h_loc_17403 _) h_loc_4135 (fun m => h_loc_2012.2 _ m))
    (fun I hI => by
      rw [h_loc_24338, h_loc_21031] at hI ⊢
      rw [h_loc_6259, mulVec_smul, logHeight_smul_eq_logHeight _ (inv_ne_zero hi₀)]
      exact h_loc_19600 I hI)
  
  have trace_nondegenerate : L' + submodule_dimension_bound_of_span a' 3 + submodule_dimension_bound_of_span a' 4 ≤ L' + submodule_dimension_bound_of_span a' 5 := h_le_3805 3 4 (by norm_num) (by norm_num)
  have hcc : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + submodule_dimension_bound_of_span a' j + submodule_dimension_bound_of_span a' j' ≤ L' + submodule_dimension_bound_of_span a' 6 := fun j j' hj hj' => by
    have := h_le_3805 j j' hj hj'
    have := genus_bound_mono a' (show 5 ≤ 6 by norm_num)
    omega
  set L₂ := L' + submodule_dimension_bound_of_span a' 5 with hL₂
  have h_le_36 : L' ≤ L₂ := Nat.le_add_right _ _
  set F : ι ⊕ Fin n → 𝒢'.K := Sum.elim (ε.j ∘ f) f' with hF
  have hγ' : ∀ I, (jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I).det ≠ 0 → ∃ γ : Fin r → 𝒢'.K,
      (∀ i, 𝒢'.EquivariantDomainMap X' L₂ (γ i)) ∧
      𝒢'.z.val ∘ γ = (γ₀ i₀)⁻¹ • ((jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I)⁻¹ *ᵥ θ) ∧
      (∀ i, reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I) γ (v' (.inl i)) = g i) ∧ field_family_pair_condition R F γ := fun I hI => by
    obtain ⟨γ, h_loc_19848, h_loc_15973, h_loc_4771, hγt⟩ := hγ I (by rwa [h_loc_24338, h_loc_21031])
    refine ⟨γ, fun i => equivariant_domain_map_mono_1 (by omega) le_rfl trace_nondegenerate (h_loc_19848 i), ?_, h_loc_4771, ?_⟩
    · rw [h_loc_15973, h_loc_24338, h_loc_21031, h_loc_6259, mulVec_smul]
    · intro l e he
      rcases hγt l e he with h | ⟨m, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨.inr m, hm⟩
  have hcF : ∀ i, c i ∈ Set.range F ∨ c i + 1 ∈ Set.range F := by
    obtain ⟨γ, -, -, h_loc_4771, hγt⟩ := hγ' I₀ hI₀
    have h_le_1456 : γ = g₀ := nonzero_minor_pairing_estimate ε f I₀ v v' h_loc_8440 h_loc_14181 h_loc_12629 hfU h_loc_3484 hI₀ γ g₀ h_loc_4771
    rw [h_le_1456] at hγt
    intro i
    simpa [hg₀, i.2] using mem_range_or_succ_mem_range hlo_118 F g₀ i₀ (by simp [hg₀]) hγt i.1 i.2
  obtain ⟨S, hSo, h_loc_22687⟩ := h_loc_20689 ι (𝒢.z.val ∘ f) R
  have h_loc_13380 : 𝒢'.ArithmeticScaleConditions a' X' L₂ 4 := h_le_5122 L₂ 4 (h_le_8790 4 (by norm_num)) h_le_36
  have hn : n ≤ r * (a * (2 * R + 1)) ^ r := by
    have := h_arg_10620.1
    simp only [Fintype.card_fin] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h_le_3730) _))
  have hne_107 : ∀ l, 𝒢'.EquivariantDomainMap X' L₂ (F l) ∧ 𝒢'.z.val (F l) ≠ 0 := by
    rintro (l | l)
    · exact ⟨equivariant_domain_map_mono_1 (by omega) le_rfl h_le_36 (h_loc_17403 l), (h_loc_20705.2 l).2⟩
    · exact ⟨equivariant_domain_map_mono_1 (by omega) le_rfl trace_nondegenerate (h_arg_10620.2 l).1, (h_arg_10620.2 l).2⟩
  have h_loc_24323 : 𝒢'.ScaleSeparationBounds a' X' L₂ F := ⟨by simp; omega, hne_107⟩
  have h_loc_24251 : 𝒢'.IndependentTriple X' L₂ b :=
    independent_triple_mono (by omega) le_rfl (by have := genus_bound_mono a' (show 4 ≤ 5 by norm_num); omega) hbF
  have h_loc_6200 : 𝒢'.IndependentTriple X' (L' + submodule_dimension_bound_of_span a' 4) v' := independent_triple_mono (by omega) le_rfl (Nat.le_add_right _ _) h_loc_2012
  have h_mem_1908 : ∀ y, b y ∈ Submodule.span 𝒢'.K (Set.range v') := fun y => by
    rw [← h_loc_21399]
    exact Submodule.subset_span ⟨y, rfl⟩
  obtain ⟨N, h_loc_19003, h_le_2509⟩ := independent_triple_of_polynomial_family h_le_2234 (h_le_5122 _ 2 (hcc 4 2 (by norm_num) (by norm_num)) (Nat.le_add_right _ _))
    h_loc_6200 hbF.2 h_mem_1908
  have h_le_907 : card ((Fin r ⊕ Fin n₁) ⊕ β) ≤ a' := by
    rw [Fintype.card_sum, hB'.2]
    exact h_le_5047
  have h_loc_7488 : 𝒢'.IndependentTriple X' L₂ (Sum.elim v' u') := independent_triple_mono (by omega) le_rfl h_le_36 hB'.1
  have h_linIndep_24 : LinearIndependent ℚ (𝒢'.exists_complementary_rank_minor (Sum.elim v' u') F).row :=
    derivation_family_transport h_loc_8440 h_le_2234 ε f F Sum.inl (fun l => rfl) v u v' u' hlift c hT hcF h_loc_14181 h_loc_13380
      (by omega) hfR h_arg_3720 ⟨h_loc_7488, hB'.2⟩ (fun i => equivariant_domain_map_mono_1 (by omega) le_rfl h_le_36 (hc i).1) h_linIndep_22
  have h_loc_12334 := derivation_mem_span_of_family_bound h_loc_8440 (⟨h_loc_7488, hB'.2⟩ : 𝒢'.derivation_family_bound X' L₂ v' u')
  have h_linIndep_58 : LinearIndependent ℚ (𝒢'.exists_complementary_rank_minor b F).row :=
    arithmetic_scale_derivation_bound h_loc_8440 h_le_2234 h_loc_13380 h_le_907 h_loc_24251 h_loc_7488 (fun l => (hne_107 l).1) (fun i => h_loc_12334 _) h_linIndep_24
  
  have h_loc_20802 : 𝒢'.ArithmeticScaleConditions a' X' L₂ 2 := h_le_5122 L₂ 2 (h_le_8790 2 (by norm_num)) h_le_36
  have h_mem_1801 : ∀ m l, v' m (F l) ∈ 𝒢'.z.A := fun m l =>
    ((h_loc_8440 ℚ 𝒢' a' X' L₂).2.2.2.2.2.1 (F l) (v' m) h_loc_20802 (hne_107 l).1 (fun i => h_loc_7488.2 (.inl m) i)).1
  have h_ne_zero_17 : ∀ i l, 𝒢'.z.val (ε.j (v i (f l))) = 𝒢.z.val (v i (f l)) := fun i l => (embedding_mem_and_val_eq ε (h_mem_1102 i l)).2
  have huF : 𝒢.IndependentTriple X L u := weighted_valuation_extension_compatibility h_arg_3720.1 Sum.inr Sum.inr_injective
  have hul : ∀ i l, 𝒢'.z.val (ε.j (u i (f l))) = 𝒢.z.val (u i (f l)) := fun i l =>
    (embedding_mem_and_val_eq ε ((h_loc_8440 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (u i) h_loc_14181 (hfR l) (fun m => huF.2 i m)).1).2
  set P : Matrix (Fin r ⊕ Fin n₁) (Fin r) ℚ := Matrix.of fun m a => if m = Sum.inl a then 1 else 0 with h_loc_20177
  have hP : (𝒢'.exists_complementary_rank_minor v' F).submatrix id Sum.inl = P * 𝒢.exists_complementary_rank_minor v f := by
    ext (m | m) l
    · simp [h_loc_20177, Matrix.mul_apply, Germ.exists_complementary_rank_minor, hF, h_loc_3484, h_ne_zero_17]
    · simp [h_loc_20177, Matrix.mul_apply, Germ.exists_complementary_rank_minor, hF, hnew, h_loc_3417]
  have h_loc_14659 : (𝒢'.exists_complementary_rank_minor u' F).submatrix id Sum.inl =
      (0 : Matrix β (Fin r) ℚ) * 𝒢.exists_complementary_rank_minor v f + (1 : Matrix β β ℚ) * (𝒢.exists_complementary_rank_minor u f).submatrix (Equiv.refl β) id := by
    ext m l
    simp [Germ.exists_complementary_rank_minor, hF, (hlift _).2.2, hul]
  have hω : ∀ m, reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I₀) g₀ (v' m) ∈ 𝒢'.z.A ∧
      γ₀ i₀ * 𝒢'.z.val (reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I₀) g₀ (v' m)) = (P *ᵥ θ) m := by
    rintro (m | m)
    · refine ⟨(hgA m).1, ?_⟩
      have hgm : 𝒢'.z.val (reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I₀) g₀ (v' (.inl m))) = (γ₀ i₀)⁻¹ * θ m := congrFun h_loc_6259 m
      rw [hgm, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      simp [h_loc_20177, mulVec, dotProduct]
    · have h0 : reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I₀) g₀ (v' (.inr m)) = 0 := by simp [reflected_polynomial_derivation_bound, hnew]
      rw [h0, h_loc_3417]
      exact ⟨𝒢'.z.A.zero_mem, by simp [h_loc_20177, mulVec, dotProduct]⟩
  have h_loc_12859 := contracting_expansion_reindex F Sum.inl (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) θ (Real.exp (-Λ)) hθ (fun l => (hfv' l).symm)
    v' P hP h_mem_1801 (ε.j ∘ f ∘ I₀) g₀ (γ₀ i₀) hω b N (fun y m => (h_loc_19003 y m).1) h_le_2509
  have hper : ∀ w, ∃ (I : Fin r → ι ⊕ Fin n) (γ : Fin r → 𝒢'.K),
      (∀ y, reflected_polynomial_derivation_bound (F ∘ I) γ (b y) = reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I₀) g₀ (b y)) ∧ field_family_pair_condition R F γ ∧
      ∀ i, 𝒢'.EquivariantDomainMap X' L₂ (γ i) ∧ (rational_place_norm w (γ₀ i₀ * 𝒢'.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
        ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢'.z.val (F (I i)))| ≤ R := fun w => by
    obtain ⟨I, hI, h_loc_21518⟩ := contracting_expansion_estimate hPL h_loc_12207 automorphic_norm_condition_holds _ _ θ _ hx h_linIndep_46 hθ w
    obtain ⟨γ, h_loc_19848, h_loc_15973, h_loc_4771, hγt⟩ := hγ' I hI
    refine ⟨Sum.inl ∘ I, γ, fun y => derivation_span_congr _ _ _ _ v' (fun m => ?_) (h_mem_1908 y), hγt,
      fun i => ⟨h_loc_19848 i, ?_, fun q hq => ?_⟩⟩
    · rcases m with m | m
      · exact h_loc_4771 m
      · simp [reflected_polynomial_derivation_bound, hnew, hF]
    · have h_loc_4694 : 𝒢'.z.val (γ i) = (γ₀ i₀)⁻¹ * ((jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I)⁻¹ *ᵥ θ) i :=
        congrFun h_loc_15973 i
      rw [h_loc_4694, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      exact h_loc_21518 i
    · simpa [hF, hfv'] using hSo q hq (I i)
  have h_loc_16109 := h_le_7729 𝒢' a' X' L₂ R norm_leading_coeff_mul_le valuation_det_le_of_span (ι ⊕ Fin n) (Fin r) F (ε.j ∘ f ∘ I₀) g₀ b (γ₀ i₀) Λ S h_loc_13380 h_loc_24323
    ⟨by simp; omega, fun i => ⟨equivariant_domain_map_mono_1 (by omega) le_rfl h_le_36 (h_loc_17403 _), (h_loc_20705.2 _).2⟩⟩
    (fun i => equivariant_domain_map_mono_1 (by omega) le_rfl h_le_36 (h_loc_4135 i)) h_loc_24251 h_linIndep_58 h_le_2503 hi₀ hlo_118 h_loc_12859 hper
  
  have hxF : (𝒢'.z.val ∘ F) ∘ Sum.inl = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have continuous_matrix_eq : rational_matrix_bound_3 (𝒢'.z.val ∘ F) (𝒢'.exists_complementary_rank_minor v' F) (𝒢'.exists_complementary_rank_minor u' F) G :=
    h_loc_23519.1 ι (ι ⊕ Fin n) (Fin r) (Fin r ⊕ Fin n₁) β β (𝒢'.z.val ∘ F) Sum.inl (𝒢.exists_complementary_rank_minor v f) (𝒢.exists_complementary_rank_minor u f)
      (𝒢'.exists_complementary_rank_minor v' F) (𝒢'.exists_complementary_rank_minor u' F) P 0 1 (Equiv.refl β) G G le_rfl hP h_loc_14659 (by simp) (by rw [hxF]; exact h_loc_4582)
  have h_loc_12793 := derivation_change_of_basis_2 𝒢' b v' N F h_le_2509 (fun y m => (h_loc_19003 y m).1) h_mem_1801
  have differential_eq : rational_matrix_bound_3 (𝒢'.z.val ∘ F) (𝒢'.exists_complementary_rank_minor b F) (𝒢'.exists_complementary_rank_minor u' F) G :=
    h_loc_23519.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.exists_complementary_rank_minor v' F) (𝒢'.exists_complementary_rank_minor u' F) (𝒢'.exists_complementary_rank_minor b F) (𝒢'.exists_complementary_rank_minor u' F)
      (N.map 𝒢'.z.val) 0 1 (Equiv.refl β) G G le_rfl (by simpa using h_loc_12793) (by simp) (by simp) continuous_matrix_eq
  have hσ : Matrix.fromRows (𝒢'.exists_complementary_rank_minor (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.exists_complementary_rank_minor (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F) =
      (𝒢'.exists_complementary_rank_minor b F).submatrix (Equiv.sumAssoc _ _ _).symm id := by
    ext (i | i | i) l <;> rfl
  have lift_compatibility_1 := h_loc_23519.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.exists_complementary_rank_minor b F) (𝒢'.exists_complementary_rank_minor u' F)
    (Matrix.fromRows (𝒢'.exists_complementary_rank_minor (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.exists_complementary_rank_minor (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.exists_complementary_rank_minor u' F)
    (Matrix.of fun y m => if m = (Equiv.sumAssoc _ _ _).symm y then (1 : ℚ) else 0) 0 1
    (Equiv.refl β) G G le_rfl (by rw [Matrix.submatrix_id_id, hσ]; exact row_submatrix_eq_selector_mul _ _) (by simp) (by simp) differential_eq
  have hΨ : LinearIndependent 𝒢'.K (Sum.elim b u') :=
    linear_independent_sum_of_span_eq hbF.1 h_loc_21399 hB'.1.1
  set Φ : (Fin norm_leading_coeff_mul_le ⊕ (Fin valuation_det_le_of_span ⊕ Unit)) ⊕ β → Derivation ℚ 𝒢'.K 𝒢'.K :=
    Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inl) (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr))) u' with hΦ
  set e₁ := Equiv.sumCongr (Equiv.sumAssoc (Fin norm_leading_coeff_mul_le) (Fin valuation_det_le_of_span) Unit).symm (Equiv.refl β) with he₁
  have h_loc_1375 : Φ = Sum.elim b u' ∘ e₁ := by
    funext z
    rcases z with (i | i | i) | i <;> rfl
  have h_loc_21889 : 𝒢'.IndependentTriple X' L₂ Φ := by
    refine ⟨h_loc_1375 ▸ hΨ.comp e₁ e₁.injective, ?_⟩
    rintro ((i | i | i) | i) m
    exacts [h_loc_24251.2 _ m, h_loc_24251.2 _ m, h_loc_24251.2 _ m, h_loc_7488.2 (.inr i) m]
  have h_loc_4438 : 𝒢'.exists_complementary_rank_minor Φ F = Matrix.fromRows (Matrix.fromRows (𝒢'.exists_complementary_rank_minor (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.exists_complementary_rank_minor (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.exists_complementary_rank_minor u' F) := by
    ext ((i | i | i) | i) l <;> rfl
  have h_linIndep : LinearIndependent ℚ (𝒢'.exists_complementary_rank_minor Φ F).row :=
    arithmetic_scale_derivation_bound h_loc_8440 h_le_2234 h_loc_13380 h_le_907 h_loc_21889 h_loc_7488 (fun l => (hne_107 l).1) (fun i => h_loc_12334 _) h_linIndep_24
  rw [h_loc_4438] at h_linIndep
  have integral_extension_eq := h_mem_251 (ι ⊕ Fin n) (Fin norm_leading_coeff_mul_le) (Fin valuation_det_le_of_span ⊕ Unit) β (𝒢'.z.val ∘ F) _ _ (𝒢'.exists_complementary_rank_minor u' F) G _
    (fun l => (hne_107 l).2) h_linIndep lift_compatibility_1 h_loc_16109
  set antilinear_part_eq := (Fintype.equivFin ((Fin valuation_det_le_of_span ⊕ Unit) ⊕ β)).symm with h_loc_19195
  set u'' : Fin (card ((Fin valuation_det_le_of_span ⊕ Unit) ⊕ β)) → Derivation ℚ 𝒢'.K 𝒢'.K :=
    fun i => Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) u' (antilinear_part_eq i) with hu''
  have h_loc_5843 : 𝒢'.exists_complementary_rank_minor u'' F = (Matrix.fromRows (𝒢'.exists_complementary_rank_minor (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)
      (𝒢'.exists_complementary_rank_minor u' F)).submatrix antilinear_part_eq id := by
    ext i l
    simp only [Matrix.submatrix_apply, id, hu'', Germ.exists_complementary_rank_minor, Matrix.of_apply]
    generalize antilinear_part_eq i = z
    rcases z with (z | z) | z <;> rfl
  have hcards : card (Fin norm_leading_coeff_mul_le) + card (Fin valuation_det_le_of_span ⊕ Unit) + card β = 𝒢'.s := by
    have h1 := card_eq_of_independent_span_eq hbF.1 h_loc_2012.1 h_loc_21399
    have h2 := hB'.2
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1 h2 ⊢
    omega
  have h_loc_15795 : k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin norm_leading_coeff_mul_le) + card (Fin valuation_det_le_of_span ⊕ Unit) + card β + 1) ^ 2) ≤ submodule_dimension_bound_of_span a' 10 := by
    have h1 : card (Fin norm_leading_coeff_mul_le) + card (Fin valuation_det_le_of_span ⊕ Unit) + card β + 1 ≤ a' + 1 := by omega
    have h2 : k ≤ a' + 1 := by omega
    calc k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin norm_leading_coeff_mul_le) + card (Fin valuation_det_le_of_span ⊕ Unit) + card β + 1) ^ 2)
        ≤ (a' + 1) * (9 * (a' + 1) ^ 2 + 4 * (a' + 1) ^ 2) :=
          Nat.mul_le_mul h2 (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)) _)
      _ = 13 * (a' + 1) ^ 3 := by ring
      _ ≤ 1000 ^ 3 * (a' + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ = submodule_dimension_bound_of_span a' 3 := by rw [submodule_dimension_bound_of_span]; ring
      _ ≤ submodule_dimension_bound_of_span a' 10 := genus_bound_mono a' (by norm_num)
  have h_loc_2815 : rational_matrix_bound_3 (𝒢'.z.val ∘ F) (𝒢'.exists_complementary_rank_minor (b ∘ Sum.inl ∘ Sum.inl) F) (𝒢'.exists_complementary_rank_minor u'' F)
      (G + min Λ (r * Λ) - 2 * J / k) := by
    refine rational_matrix_bound_antitone (h_loc_23519.1 _ _ _ _ _ _ (𝒢'.z.val ∘ F) id _ _ (𝒢'.exists_complementary_rank_minor (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.exists_complementary_rank_minor u'' F) 1 0 1 antilinear_part_eq _ _ le_rfl (by simp) (by simp [h_loc_5843]) (by simp) integral_extension_eq) ?_
    have hc : valuation_det_le_of_span + 2 ≤ 2 * r := by simpa using h_le_2503.rank.2
    have h_loc_11 : ((2 * r * a * k : ℕ) : ℝ) * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * (a * J) :=
      h_loc_22687.trans (by simpa using mul_le_mul_of_nonneg_left backward_orbit_weight.2 (by norm_num : (0 : ℝ) ≤ 2))
    have h_le_4501 := blo_104 _ h_loc_15795
    have := weighted_minimum_sum_bound (G := G) (Λ := Λ) hr hc ha0 hk h_loc_11 (C₁ := 9 * ((a' : ℝ) + 1) ^ 2)
      (C₂ := 4 * (((card (Fin norm_leading_coeff_mul_le) + card (Fin valuation_det_le_of_span ⊕ Unit) + card β + 1 : ℕ) : ℝ)) ^ 2) (by positivity) (by positivity)
      (by push_cast at h_le_4501 ⊢; linarith)
    push_cast at this ⊢
    linarith
  
  have h_loc_5890 : 𝒢'.Wro_100 a' X' L₂ (A * L₂) J :=
    (h_loc_1652 a' L₂ (A * L₂) h_le_5047 (h_le_7679.trans h_le_36) (h_lt_1178.trans_le h_le_36)).1
      (calc A * L₂ ≤ A * (L' + L') :=
            Nat.mul_le_mul_left A (Nat.add_le_add_left ((genus_bound_mono a' (by norm_num)).trans h_le_769) L')
        _ = 2 * A * L' := by ring)
  have hrR : ((r * R : ℕ) : ℝ) ≤ J := by
    have h1 : a' ≤ submodule_dimension_bound_of_span a' 1 := le_genus_bound_of_span_1 le_rfl
    have h2 : r * R ≤ submodule_dimension_bound_of_span a' 1 * submodule_dimension_bound_of_span a' 1 := Nat.mul_le_mul (by omega) (by omega)
    exact blo_104 _ (h2.trans ((genus_bound_add a' 1 1).symm.le.trans (genus_bound_mono a' (by norm_num))))
  have hn' : a + (2 * a + 5) * n ≤ a' :=
    calc a + (2 * a + 5) * n ≤ (2 * a + 5) * (a + n) := by
          rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left a (by omega)) _
      _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a' := h_loc_15676
  have h_loc_16021 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans (blo_104 0 (Nat.zero_le _))
  have h_loc_13657 : 𝒢'.IterateUpperBound a' X' L₂ J F := by
    refine ⟨h_loc_24323, ?_⟩
    rw [Fintype.sum_sum_type]
    refine sum_le_mul_parameter_bound h_loc_16021 ?_ ?_ hrR hn'
    · simpa [hF, hfv'] using backward_orbit_weight.2
    · refine (Finset.sum_le_sum (g := fun _ => (2 * (a : ℝ) + 4) * J + r * R) fun m _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      simpa [hF] using h_arg_13528 m
  have hDF : LinearIndependent ℚ (𝒢'.exists_complementary_rank_minor 𝒢'.D F).row :=
    arithmetic_scale_derivation_bound h_loc_8440 h_le_2234 h_loc_13380 h_le_907 (independent_triple_of_integral_condition h_loc_8440 𝒢' hX') h_loc_7488 (fun l => (hne_107 l).1)
      (fun i => h_loc_12334 _) h_linIndep_24
  set e₂ := (Equiv.sumCongr (Equiv.refl (Fin norm_leading_coeff_mul_le)) antilinear_part_eq).trans (Equiv.sumAssoc _ _ _).symm with he₂
  have hΦ₂ : Sum.elim (b ∘ Sum.inl ∘ Sum.inl) u'' = Φ ∘ e₂ := by
    funext z
    rcases z with z | z
    · rfl
    · simp only [Function.comp_apply, he₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, hu'', Sum.elim_inr]
      generalize antilinear_part_eq z = w
      rcases w with w | w <;> rfl
  have h_loc_25181 : 𝒢'.matrix_independence_condition_6 a' X' L₂ J F (b ∘ Sum.inl ∘ Sum.inl) u'' := by
    refine ⟨h_loc_13657, hDF, ⟨hΦ₂ ▸ weighted_valuation_extension_compatibility h_loc_21889 e₂ e₂.injective, ?_⟩, h_le_2503.left_span_condition⟩
    simp only [Fintype.card_fin, Fintype.card_sum] at hcards ⊢
    omega
  set upper_half_plane_twist := (Fintype.equivFin (ι ⊕ Fin n)).symm with heF
  refine ⟨𝒢', X', L₂, card (ι ⊕ Fin n), norm_leading_coeff_mul_le, card ((Fin valuation_det_le_of_span ⊕ Unit) ⊕ β), F ∘ upper_half_plane_twist, b ∘ Sum.inl ∘ Sum.inl, u'',
    by simpa using h_le_2503.rank.1, h_loc_5890, linear_independence_reindex upper_half_plane_twist h_loc_25181, ?_⟩
  have h1 : 𝒢'.exists_complementary_rank_minor (b ∘ Sum.inl ∘ Sum.inl) (F ∘ upper_half_plane_twist) = (𝒢'.exists_complementary_rank_minor (b ∘ Sum.inl ∘ Sum.inl) F).submatrix id upper_half_plane_twist := rfl
  have h2 : 𝒢'.exists_complementary_rank_minor u'' (F ∘ upper_half_plane_twist) = (𝒢'.exists_complementary_rank_minor u'' F).submatrix id upper_half_plane_twist := rfl
  unfold Germ.linear_independence_bound_5
  rw [h1, h2]
  exact rational_matrix_bound_reindex_1 h_loc_23519 upper_half_plane_twist h_loc_2815

end w_arith.V.number_field_polynomial_2
