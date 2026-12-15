import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace valued_intermediate_number_field_condition

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem specialization_comparison {E : IntermediateField L K} (D : ValuationSubring E) :
    ∃ O : ValuationSubring K, O.comap (algebraMap E K) = D := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap E K).comp D.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => hA ⟨x, hx⟩⟩
  by_contra hxD
  have hx0 : x ≠ 0 := fun h => hxD (h ▸ D.zero_mem)
  have hinv : x⁻¹ ∈ D := (D.mem_or_inv_mem x).resolve_left hxD
  have hunit : IsUnit (((algebraMap E K).comp D.subtype).codRestrict A.toSubring hA
      ⟨x⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap E K x, hx⟩ (Subtype.ext ?_)
    simp [hx0]
  have := hloc
  obtain ⟨c, hc⟩ := (IsLocalHom.map_nonunit _ hunit).exists_right_inv
  have hc' : x⁻¹ * (c : E) = 1 := congrArg Subtype.val hc
  rw [inv_mul_eq_one₀ hx0] at hc'
  exact hxD (hc' ▸ c.2)

theorem comap_valuation_eq_iff_2 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a c : E) :
    (O.comap φ).valuation a = (O.comap φ).valuation c ↔ O.valuation (φ a) = O.valuation (φ c) := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_valuation_le_iff_7, comap_valuation_le_iff_7]

theorem localized_derivation_coordinates {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) :
    complement_jacobian D u = (∏ i, (u i)⁻¹) * row_100 D u := by
  unfold complement_jacobian row_100
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      (Matrix.of fun a i => D a (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

theorem pluriform_eq_smul_tensor {E : Type} [Field E] [Algebra L E] (p m : ℕ) (j : E) (τ : Fin p → E) :
    (PiTensorProduct.tprod E fun _ : Fin m => j • wedgeD_1 L p τ : PluriForm_1 L E p m) =
      j ^ m • (PiTensorProduct.tprod E fun _ : Fin m => wedgeD_1 L p τ : PluriForm_1 L E p m) := by
  rw [(PiTensorProduct.tprod E).map_smul_univ (fun _ => j) (fun _ => wedgeD_1 L p τ)]
  simp [Finset.prod_const]

theorem auxiliary_product_estimate {E : IntermediateField L K} (X : ProjectiveImageCriterion L K) (μ : ValuationSubring K → ENNReal)
    (D : ValuationSubring E) (m a : ℕ) (ha : a ≤ m)
    (h : ∀ O e, projective_image_valuation_subring_condition X O → ramification_index_condition_1 E O D e →
      (m : ENNReal) / (e * μ O) ≤ ((m - a : ℕ) : ENNReal)) :
    (a : ENNReal) + m / restricted_valuation_mass X μ E D ≤ m := by
  have hle : (m : ENNReal) / restricted_valuation_mass X μ E D ≤ ((m - a : ℕ) : ENNReal) := by
    unfold restricted_valuation_mass
    rw [div_eq_mul_inv]
    simp_rw [ENNReal.inv_iInf, ENNReal.mul_iSup]
    refine iSup_le fun O => iSup_le fun e => iSup_le fun hO => ?_
    rw [← div_eq_mul_inv]
    exact h O e hO.1 hO.2
  calc (a : ENNReal) + m / restricted_valuation_mass X μ E D ≤ a + ((m - a : ℕ) : ENNReal) :=
        by gcongr
    _ = m := by rw [← Nat.cast_add, Nat.add_sub_cancel' ha]

theorem valuation_ramification_relation (h_le_7493 : CenteredValuation) (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X) (O : ValuationSubring K)
    (m e n' : ℕ) (G y x : K) (hP : projective_image_valuation_subring_condition X O) (π : K) (hπ : valuation_subring_set_parameter_condition O π)
    (h_loc_4404 : O.valuation G = O.valuation π ^ (e * n')) (he0 : 0 < e) (hy0 : y ≠ 0)
    (h_mem_2452 : O.valuation G ^ Δ.level ≤ O.valuation y ^ m) (hx1 : O.valuation x < 1)
    (hyx : y = x ^ Δ.level ∨ ∃ j, Δ.IntegralMonicRelation O j x ∧ y = x ^ Δ.weight j) :
    (m : ENNReal) / (e * valuation_subring_weight Δ O) ≤ n' := by
  have h_loc_9611 : Δ.level ≠ 0 := Δ.trace_constant_pos.ne'
  obtain ⟨-, π₀, hπ₀⟩ := h_le_7493 L K X O hP
  have h_ne_zero_669 : 0 < O.valuation π₀ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ₀.1.1)
  have h_loc_14981 : O.valuation π₀ < 1 := hπ₀.1.valuation_comparison_of_uniformizer
  rw [hπ.eq hπ₀.1] at h_loc_4404
  have h_loc_1163 : (0 : ℤ) < Δ.level := by exact_mod_cast Δ.trace_constant_pos
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ t : ℤ, O.valuation x = O.valuation π₀ ^ t → 0 < t := by
    intro t ht
    by_contra h
    rw [not_lt] at h
    have h' := (zpow_le_zpow_iff_right_of_lt_one₀ h_ne_zero_669 h_loc_14981).2 h
    rw [zpow_zero, ← ht] at h'
    exact absurd hx1 (not_lt.2 h')
  have e1 : O.valuation G ^ Δ.level = O.valuation π₀ ^ ((e * n' * Δ.level : ℕ) : ℤ) := by
    rw [h_loc_4404, ← pow_mul, zpow_natCast]
  rcases hyx with rfl | ⟨sec_103, h_loc_15441, rfl⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow h_loc_9611)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have mem_base_of_mem_dvr_localizations := parabolic_lie_automorphism_exp_of_nilpotent_ad t ht
    have e2 : O.valuation (x ^ Δ.level) ^ m = O.valuation π₀ ^ (t * ((Δ.level * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := h_mem_2452
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ h_ne_zero_669 h_loc_14981).1 h0
    push_cast at h
    have hm : (m : ℤ) ≤ e * n' := by
      nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
        (show (0 : ℤ) ≤ Δ.level * m by positivity)]
    have hm' : m ≤ n' * e := by
      have : (m : ℤ) ≤ n' * e := by linarith
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e : ℕ) : ENNReal) := by exact_mod_cast hm'
      _ = n' * (e * 1) := by push_cast; ring
      _ ≤ n' * (e * valuation_subring_weight Δ O) := by
        gcongr
        unfold valuation_subring_weight
        exact le_sup_left
  · have h_loc_2456 : (Δ.level : ENNReal) / Δ.weight sec_103 ≤ valuation_subring_weight Δ O := by
      obtain ⟨b, l, hb, hvx, hmax⟩ := h_loc_15441
      unfold valuation_subring_weight
      refine le_sup_of_le_right (le_iSup₂_of_le sec_103 ⟨b, hb, fun l' => ?_⟩ le_rfl)
      unfold exists_local_hypersurface_presentation
      calc O.valuation (MvPolynomial.aeval X.x (Δ.eqn sec_103 l') / X.x b ^ Δ.deg sec_103)
          = O.valuation (MvPolynomial.aeval X.x (Δ.eqn sec_103 l')) *
              (O.valuation (X.x b ^ Δ.deg sec_103))⁻¹ := by
            rw [map_div₀, div_eq_mul_inv]
        _ ≤ O.valuation (MvPolynomial.aeval X.x (Δ.eqn sec_103 l)) *
              (O.valuation (X.x b ^ Δ.deg sec_103))⁻¹ :=
            mul_le_mul_left (hmax l') _
        _ = O.valuation x := by rw [hvx, map_div₀, div_eq_mul_inv]
        _ < 1 := hx1
    by_cases hw : Δ.weight sec_103 = 0
    · have htop : valuation_subring_weight Δ O = ⊤ := by
        rw [hw, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast h_loc_9611)] at h_loc_2456
        exact top_le_iff.1 h_loc_2456
      rw [htop, ENNReal.mul_top (by exact_mod_cast he0.ne'), ENNReal.div_top]
      exact zero_le
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow hw)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have mem_base_of_mem_dvr_localizations := parabolic_lie_automorphism_exp_of_nilpotent_ad t ht
    have e2 : O.valuation (x ^ Δ.weight sec_103) ^ m =
        O.valuation π₀ ^ (t * ((Δ.weight sec_103 * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := h_mem_2452
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ h_ne_zero_669 h_loc_14981).1 h0
    push_cast at h
    have hmw : m * Δ.weight sec_103 ≤ n' * e * Δ.level := by
      have : (m : ℤ) * Δ.weight sec_103 ≤ n' * e * Δ.level := by
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
          (show (0 : ℤ) ≤ Δ.weight sec_103 * m by positivity)]
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e * Δ.level : ℕ) : ENNReal) / (Δ.weight sec_103 : ENNReal) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hw))
            (Or.inl (ENNReal.natCast_ne_top _))]
          exact_mod_cast hmw
      _ = n' * (e * (Δ.level / Δ.weight sec_103)) := by
          push_cast
          rw [mul_div_assoc, mul_assoc]
      _ ≤ n' * (e * valuation_subring_weight Δ O) := by gcongr

theorem addition_formula_derivatives [CharZero L] (h_le_7493 : CenteredValuation) (h_loc_17609 : ProjectiveKobayashiChain) (hLog : global_height_condition_5) (X : ProjectiveImageCriterion L K)
    (Δ : GradedEquationFamily X) (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E)
    (f : Fin (p + 1) → E) (i : Fin (p + 1)) (hτ : IsTranscendenceBasis L τ)
    (residue_derivation_compatible : Fin p → Derivation L K K) (h_loc_4808 : ∀ a i, residue_derivation_compatible a (τ i : K) = if a = i then 1 else 0)
    (O : ValuationSubring K) (u : E) (hu : uniformizer_condition (O.comap (algebraMap E K)) u)
    (hO : ∃ (w : Fin p → K) (y : K),
      (∀ i, w i ∈ IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K))) ∧
      complement_jacobian residue_derivation_compatible w ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, ((f i : K) / complement_jacobian residue_derivation_compatible w ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (w i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧
          (y = x ^ Δ.level ∨ ∃ j, Δ.IntegralMonicRelation O j x ∧ y = x ^ Δ.weight j))) :
    ∃ k ≤ m, IsRegularOn_1 L p m (O.comap (algebraMap E K) : Set E)
        (u ^ (m - k) • exists_joint_modular_model L m τ (f i)) ∧
      ∀ e, projective_image_valuation_subring_condition X O → ramification_index_condition_1 E O (O.comap (algebraMap E K)) e →
        (m : ENNReal) / (e * valuation_subring_weight Δ O) ≤ k := by
  set D := O.comap (algebraMap E K) with h_arg_7868
  have hu0 : u ≠ 0 := hu.1.1
  have hR1 : ∀ (w : Fin p → E) (c : E) (k : ℕ), (∀ a, w a ≠ 0) → k ≤ m →
      D.valuation c ≤ D.valuation u ^ k →
      IsRegularOn_1 L p m (D : Set E) (u ^ (m - k) • exists_joint_modular_model L m w (c / (∏ a, w a) ^ m)) := by
    intro w c k hw hk hc
    have h := hLog L E p m D u (u ^ (m - k) * c) w hu hw (by
      rw [map_mul, map_pow]
      calc D.valuation u ^ (m - k) * D.valuation c
          ≤ D.valuation u ^ (m - k) * D.valuation u ^ k := mul_le_mul_right hc _
        _ = D.valuation u ^ m := by rw [← pow_add, Nat.sub_add_cancel hk])
    unfold exists_joint_modular_model at h ⊢
    rwa [smul_smul, ← mul_div_assoc]
  obtain ⟨w, y, h_mem_1069, h_loc_2086, hy0, hg, h_mem_2233⟩ := hO
  have h_le_923 : ∀ a, w a ∈ E := by
    have hle : IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact (τ a).2
      · exact (f a).2
    exact fun a => hle (h_mem_1069 a)
  let h_mem_747 : Fin p → E := fun a => ⟨w a, h_le_923 a⟩
  obtain ⟨j, h_exists_77, h_loc_8800⟩ := h_loc_17609 L K E p τ h_mem_747 hτ
  have h_loc_3700 : row_100 residue_derivation_compatible (fun a => (τ a : K)) = 1 := by
    unfold row_100
    have h : (Matrix.of fun a b => residue_derivation_compatible a (τ b : K)) = 1 := by
      ext a b
      simp [h_loc_4808, Matrix.one_apply]
    rw [h, Matrix.det_one]
  have blo_104 : complement_jacobian residue_derivation_compatible w = (∏ a, (w a)⁻¹) * (j : K) := by
    have h := h_loc_8800 residue_derivation_compatible
    rw [h_loc_3700, mul_one] at h
    rw [localized_derivation_coordinates, ← h]
  have h_ne_zero_42 : (∏ a, (w a)⁻¹) ≠ 0 ∧ (j : K) ≠ 0 := by
    rw [blo_104] at h_loc_2086
    exact mul_ne_zero_iff.1 h_loc_2086
  have hw0 : ∀ a, w a ≠ 0 := fun a h =>
    Finset.prod_ne_zero_iff.1 h_ne_zero_42.1 a (Finset.mem_univ a) (by rw [h, inv_zero])
  have h_ne_zero_1282 : ∀ a, h_mem_747 a ≠ 0 := fun a h => hw0 a (by
    have h' := congrArg (fun t : E => (t : K)) h
    simpa [h_mem_747] using h')
  have hj0 : j ≠ 0 := fun h => h_ne_zero_42.2 (by simp [h])
  have h_loc_17026 : (∏ a, w a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hw0 a
  have h_ne_zero_1253 : (∏ a, h_mem_747 a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => h_ne_zero_1282 a
  set g : E := f i * (∏ a, h_mem_747 a) ^ m / j ^ m with h_arg_10410
  have hcoe : (((∏ a, h_mem_747 a : E)) : K) = ∏ a, w a := by
    rw [← IntermediateField.algebraMap_apply, map_prod]
    rfl
  have h_loc_8429 : ((g : E) : K) = (f i : K) / complement_jacobian residue_derivation_compatible w ^ m := by
    rw [blo_104, Finset.prod_inv_distrib, h_arg_10410, IntermediateField.coe_div, IntermediateField.coe_mul,
      IntermediateField.coe_pow, IntermediateField.coe_pow, hcoe]
    have h_loc_17870 : (j : K) ≠ 0 := h_ne_zero_42.2
    rw [inv_mul_eq_div, div_pow]
    field_simp
  have hη : exists_joint_modular_model L m τ (f i) = exists_joint_modular_model L m h_mem_747 (g / (∏ a, h_mem_747 a) ^ m) := by
    unfold exists_joint_modular_model
    rw [h_exists_77, pluriform_eq_smul_tensor, smul_smul]
    congr 1
    rw [h_arg_10410]
    field_simp
  have height_cons_one_le_sum : ∀ {z : K}, z ≠ 0 → O.valuation z ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have h_mem_2452 : O.valuation (g : K) ^ Δ.level ≤ O.valuation y ^ m := by
    have h := (O.valuation_le_one_iff _).2 (hg i)
    rw [← h_loc_8429, map_div₀, map_pow, map_pow] at h
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ (height_cons_one_le_sum hy0)))).1 h
  have h_loc_9611 : Δ.level ≠ 0 := Δ.trace_constant_pos.ne'
  have hy1 : O.valuation y ≤ 1 := by
    rcases h_mem_2233 with ⟨-, rfl⟩ | ⟨x, hx1, rfl | ⟨sec_103, -, rfl⟩⟩
    · exact (map_one _).le
    · rw [map_pow]; exact pow_le_one' hx1.le _
    · rw [map_pow]; exact pow_le_one' hx1.le _
  have hg1 : O.valuation (g : K) ≤ 1 := (pow_le_one_iff h_loc_9611).1 (h_mem_2452.trans (pow_le_one' hy1 m))
  have h_mem_12 : (O.comap (algebraMap E K)).valuation g ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
      ← O.valuation_le_one_iff]
    exact hg1
  have dedekind_bound_of_eliminant : ∀ e, projective_image_valuation_subring_condition X O → ramification_index_condition_1 E O (O.comap (algebraMap E K)) e →
      (m : ENNReal) / (e * valuation_subring_weight Δ O) ≤ m := by
    intro e _ he
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ENNReal) ≤ e * valuation_subring_weight Δ O :=
      one_le_mul (by exact_mod_cast he.localized_indicator_weight_sub_eq) (by unfold valuation_subring_weight; exact le_sup_left)
    calc (m : ENNReal) = m * 1 := (mul_one _).symm
      _ ≤ m * (e * valuation_subring_weight Δ O) := mul_le_mul_right h1 _
  rcases h_mem_2233 with ⟨hunit, -⟩ | ⟨x, hx1, hyx⟩
  · have h_loc_11360 : O.valuation (algebraMap E K (∏ a, h_mem_747 a)) = 1 := by
      rw [IntermediateField.algebraMap_apply, hcoe, map_prod]
      simp [hunit]
    refine ⟨m, le_rfl, ?_, dedekind_bound_of_eliminant⟩
    rw [Nat.sub_self, pow_zero, one_smul, hη]
    refine ⟨1, fun _ => g / (∏ a, h_mem_747 a) ^ m, fun _ _ => h_mem_747, fun _ => ?_, fun _ _ a => ?_, ?_⟩
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      simp only [map_div₀, map_pow, h_loc_11360, one_pow, div_one]
      rw [IntermediateField.algebraMap_apply]
      exact hg1
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      exact (hunit a).le
    · simp [exists_joint_modular_model]
  · by_cases hg0 : g = 0
    · refine ⟨m, le_rfl, ?_, dedekind_bound_of_eliminant⟩
      rw [hη]
      exact hR1 h_mem_747 g m h_ne_zero_1282 le_rfl (by rw [hg0, map_zero]; exact zero_le)
    obtain ⟨n, hn⟩ := hu.2 g hg0
    have hu1 : D.valuation u < 1 := hu.1.valuation_comparison_of_uniformizer
    have h_lt_89 : 0 < D.valuation u := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    have form_nonneg_of_mem : 0 ≤ n := (zpow_le_one_iff_right_of_lt_one₀ h_lt_89 hu1).1 (hn ▸ h_mem_12)
    obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le form_nonneg_of_mem
    rw [zpow_natCast] at hn
    refine ⟨min m n', min_le_left _ _, ?_, ?_⟩
    · rw [hη]
      exact hR1 h_mem_747 g _ h_ne_zero_1282 (min_le_left _ _)
        (hn ▸ pow_le_pow_right_of_le_one' hu1.le (min_le_right _ _))
    intro e hP he
    have h_lt_881 := dedekind_bound_of_eliminant e hP he
    have he0 := he.localized_indicator_weight_sub_eq
    obtain ⟨-, π, u', hπ, hu', h_loc_20351⟩ := he
    have h1 : O.valuation (algebraMap E K g) = O.valuation (algebraMap E K (u' ^ n')) :=
      (comap_valuation_eq_iff_2 _ O g (u' ^ n')).1 (by rw [← h_arg_7868, hn, map_pow, hu.1.eq hu'])
    have h_loc_4404 : O.valuation (g : K) = O.valuation π ^ (e * n') := by
      calc O.valuation (g : K) = O.valuation (algebraMap E K g) := rfl
        _ = O.valuation (algebraMap E K (u' ^ n')) := h1
        _ = O.valuation (u' : K) ^ n' := by rw [map_pow, map_pow]; rfl
        _ = _ := by rw [h_loc_20351, ← pow_mul]
    rcases le_total m n' with h | h
    · rw [min_eq_left h]
      exact h_lt_881
    · rw [min_eq_right h]
      exact valuation_ramification_relation h_le_7493 X Δ O m e n' (g : K) y x hP π hπ h_loc_4404 he0 hy0 h_mem_2452 hx1 hyx

end valued_intermediate_number_field_condition

open valued_intermediate_number_field_condition in
theorem valued_intermediate_number_field_condition : extension_height_bound_3 := by
  intro h_loc_13832 h_le_7493 h_loc_17609 hLog L K _ _ _ _ X Δ p m E Y τ f hE hF i D hD
  classical
  obtain ⟨h_le_986, u, hu⟩ := h_le_7493 L E Y D hD
  obtain ⟨hind, -, residue_derivation_compatible, h_loc_4808, hO⟩ :=
    h_loc_13832 L K X Δ p m (fun a => (τ a : K)) (fun i => (f i : K)) hF
  have hτ : IsTranscendenceBasis L τ := by
    obtain ⟨s, hs⟩ := hE
    have h_loc_6808 : AlgebraicIndependent L τ :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom L E K) hind
    exact h_loc_6808.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have hlo_102 : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k ≤ m,
      IsRegularOn_1 L p m (D : Set E) (u ^ (m - k) • exists_joint_modular_model L m τ (f i)) ∧
      ∀ e, projective_image_valuation_subring_condition X O → ramification_index_condition_1 E O D e →
        (m : ENNReal) / (e * valuation_subring_weight Δ O) ≤ k := by
    intro O h_mem_533
    have h_loc_20689 : ∀ a : L, algebraMap L K a ∈ O := fun a => by
      have h := h_le_986 a
      rw [← h_mem_533, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h
      exact h
    subst h_mem_533
    exact addition_formula_derivatives h_le_7493 h_loc_17609 hLog X Δ p m E τ f i hτ residue_derivation_compatible h_loc_4808 O u hu (hO O h_loc_20689)
  obtain ⟨h_loc_21430, h_loc_11990⟩ := specialization_comparison D
  have hex : ∃ a, IsRegularOn_1 L p m (D : Set E) (u ^ a • exists_joint_modular_model L m τ (f i)) := by
    obtain ⟨k, -, hk, -⟩ := hlo_102 h_loc_21430 h_loc_11990
    exact ⟨_, hk⟩
  have hbound : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k,
      Nat.find hex + k ≤ m ∧ ∀ e, projective_image_valuation_subring_condition X O → ramification_index_condition_1 E O D e →
        (m : ENNReal) / (e * valuation_subring_weight Δ O) ≤ k := by
    intro O hO
    obtain ⟨k, global_bound_of_local_estimates_1, hk, noe_100⟩ := hlo_102 O hO
    have h1 : Nat.find hex ≤ m - k := Nat.find_min' hex hk
    exact ⟨k, by omega, noe_100⟩
  obtain ⟨k₀, hk₀, -⟩ := hbound h_loc_21430 h_loc_11990
  refine ⟨u, Nat.find hex, hu.1, auxiliary_product_estimate X _ D m _ (by omega) fun O e hP he => ?_,
    Nat.find_spec hex⟩
  obtain ⟨k, hk, noe_100⟩ := hbound O he.1
  exact (noe_100 e hP he).trans (Nat.cast_le.2 (by omega))

end w_arith.ValuedFieldExtensions_1
