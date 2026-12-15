import P.ResidueBasisLifts_M39371
import P.Place_M37035

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial NumberField DenseRationalPlaceSystem

section MarkedSubalgebraFamily
variable {E E₁ : Type} [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Algebra E E₁]

private theorem exists_finite_place_above (v : FinitePlace E) :
    ∃ v₁ : FinitePlace E₁, v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 E) (𝓞 E₁)) := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨P, hP, h_loc_14659⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E₁)
    v.maximalIdeal.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have eva_108 : P ≠ ⊥ := by
    rintro rfl
    apply v.maximalIdeal.ne_bot
    rw [← h_loc_14659]
    exact Ideal.comap_bot_of_injective _ hinj
  refine ⟨FinitePlace.mk ⟨P, hP, eva_108⟩, ?_⟩
  rw [FinitePlace.maximalIdeal_mk]
  exact h_loc_14659

private theorem finite_place_restriction_compatibility {F : Type} [Field F] [NumberField F] [Algebra F E] [Algebra F E₁]
    [IsScalarTower F E E₁] (S : Set (FinitePlace F)) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) (wed_100 : v ∉ exists_field_extension_of_integral E S) :
    v₁ ∉ exists_field_extension_of_integral E₁ S := by
  rintro ⟨w, hw, hw'⟩
  exact wed_100 ⟨w, hw, by rw [← h, Ideal.under_under]; exact hw'⟩

private theorem finite_place_restriction_eq_pow (hR : absolute_value_valuation_compatibility) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) :
    ∃ k : ℕ, 0 < k ∧ ∀ y : E, v₁ (algebraMap E E₁ y) = v y ^ k := by
  obtain ⟨w, k, hk, ⟨w', hw', hw⟩, ten_101⟩ := (hR E₁ v₁).2 E
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  obtain rfl : w' = v :=
    (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hw.symm.trans h))
  exact ⟨k, hk, ten_101⟩
end MarkedSubalgebraFamily

section Integers
variable {L : Type} [Field L] [NumberField L]

private def finite_place_valuation_subring_2 (v : FinitePlace L) : ValuationSubring L where
  carrier := {y | v y ≤ 1}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le v a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' y := by
    by_cases h : v y ≤ 1
    · exact Or.inl h
    · right
      show v y⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

private theorem mem_finite_place_ring_iff (v : FinitePlace L) (y : L) : y ∈ finite_place_valuation_subring_2 v ↔ v y ≤ 1 := Iff.rfl

private theorem valuation_eq_one_iff_finite_place_eq_one (v : FinitePlace L) (y : L) :
    (finite_place_valuation_subring_2 v).valuation y = 1 ↔ v y = 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hO : ∀ t, (finite_place_valuation_subring_2 v).valuation t ≤ 1 ↔ v t ≤ 1 := fun t =>
    ((finite_place_valuation_subring_2 v).valuation_le_one_iff t).trans (mem_finite_place_ring_iff v t)
  constructor
  · intro h
    have h1 : v y ≤ 1 := (hO y).1 h.le
    have h2 : v y⁻¹ ≤ 1 := (hO y⁻¹).1 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    have hmul : v y * v y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy, map_one]
    calc (1 : ℝ) = v y * v y⁻¹ := hmul.symm
      _ ≤ v y * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = v y := mul_one _
  · intro h
    have h1 := (hO y).2 h.le
    have h2 := (hO y⁻¹).2 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    calc (1 : _) = (finite_place_valuation_subring_2 v).valuation y * (finite_place_valuation_subring_2 v).valuation y⁻¹ := by
          rw [← map_mul, mul_inv_cancel₀ hy, map_one]
      _ ≤ (finite_place_valuation_subring_2 v).valuation y * 1 := by gcongr
      _ = _ := mul_one _
end Integers

theorem dedekind_polynomial_bound : polynomial_elimination_condition_10 := by
  intro _ h_loc_8485 h_loc_5310 h_arg_13901 Q F E _ _ _ _ _ x x' S hL hM hG v wed_100 hW
  obtain ⟨h_loc_14615, h_arg_1806, E₁, _, _, _, _, _, _, ν, hν, hx⟩ := hM
  obtain ⟨v₁, hv₁⟩ := exists_finite_place_above (E₁ := E₁) v
  obtain ⟨k, hk, ten_101⟩ := finite_place_restriction_eq_pow h_loc_5310 v v₁ hv₁
  have h_loc_21026 := finite_place_restriction_compatibility S v v₁ hv₁ wed_100
  set ρ := algebraMap E E₁ with hρ
  have h_loc_1194 : v₁ (Q.W : E₁) = 1 := by rw [← map_natCast ρ, ten_101, hW, one_pow]
  obtain ⟨-, -, hS⟩ := h_loc_8485 Q E E₁ ρ x' ν hL h_loc_14615 hν
  obtain ⟨hsplit, -, -⟩ := hS h_arg_1806
  have h_loc_19747 : algebraMap F E₁ ∘ x = Q.eval_weighted_homogeneous_scale ν (ρ ∘ x') := hx
  rw [← h_loc_19747] at hsplit
  obtain ⟨μ, hμ, z₁, hz₁, hint, hδ, h_loc_19963⟩ := hG E₁ hsplit v₁ h_loc_21026 h_loc_1194
  set μ' := algebraMap F E₁ μ * ν with h_arg_8528
  have hμ' : μ' ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hμ) hν
  have eval_weighted_homogeneous_smul_1 : algebraMap F E₁ ∘ Q.eval_weighted_homogeneous_scale μ x = Q.eval_weighted_homogeneous_scale μ' (ρ ∘ x') := by
    funext q
    have hq := congrFun h_loc_19747 q
    simp only [Function.comp_apply, System.eval_weighted_homogeneous_scale] at hq ⊢
    rw [map_mul, map_zpow₀, hq, h_arg_8528, mul_zpow, mul_assoc]
  rw [eval_weighted_homogeneous_smul_1] at hz₁
  obtain ⟨h_arg_4981, -, hS₁⟩ := h_loc_8485 Q E E₁ ρ x' μ' hL h_loc_14615 hμ'
  obtain ⟨-, h_loc_17562, -⟩ := hS₁ h_arg_1806
  rw [h_loc_17562] at hz₁
  obtain ⟨z, hz, rfl⟩ := hz₁
  set O := finite_place_valuation_subring_2 v₁
  have com_102 : ∀ y, O.valuation y = 1 ↔ v₁ y = 1 := valuation_eq_one_iff_finite_place_eq_one v₁
  obtain ⟨⟨p, hpd, hp1⟩, hunit⟩ := hL.unit E₁ _ O h_arg_4981 ((com_102 _).2 h_loc_1194) _
    (by rw [h_loc_17562]; exact ⟨z, hz, rfl⟩)
    (fun q => (mem_finite_place_ring_iff v₁ _).2 (hint q)) (by obtain ⟨l, hl⟩ := hδ; exact ⟨l, (com_102 _).2 hl⟩)
  rw [com_102] at hp1
  simp only at hp1 hint h_loc_19963 hunit
  have hwp : 0 < Q.wt p := hL.weights.2.2 p hpd
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Q.wt p = n := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hwp.le).symm⟩
  have form_nonneg_of_mem : n ≠ 0 := by rintro rfl; simp at hn; omega
  have h_loc_21870 : v₁ (n : E₁) = 1 := by
    have hdvd : (n : ℤ) ∣ (Q.W : ℤ) := hn ▸ hL.weights.2.1 p hwp.ne'
    obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.1 hdvd
    have hna : IsNonarchimedean (v₁ : E₁ → ℝ) := FinitePlace.add_le v₁
    have h1 : v₁ (n : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    have h2 : v₁ (m : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    rw [hm, Nat.cast_mul, map_mul] at h_loc_1194
    refine le_antisymm h1 ?_
    by_contra hle
    have hlt := lt_of_not_ge hle
    have : v₁ (n : E₁) * v₁ (m : E₁) < 1 := by
      calc v₁ (n : E₁) * v₁ (m : E₁) ≤ v₁ (n : E₁) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ < 1 := by rw [mul_one]; exact hlt
    linarith
  refine ⟨z, hz, p, hpd, fun h0 => ?_, fun a ha => ?_⟩
  · rw [System.eval_weighted_homogeneous_scale, Function.comp_apply, h0, map_zero, mul_zero, map_zero] at hp1
    exact zero_ne_one hp1
  set η := μ' * ρ a with h_arg_14563
  have h_loc_20184 : η ^ n = Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2) p := by
    rw [System.eval_weighted_homogeneous_scale, Function.comp_apply, ← ha, hn, zpow_natCast, zpow_natCast, h_arg_14563, mul_pow, map_pow]
  have h_le_3447 : v₁ η = 1 := by
    have h := hp1
    rw [← h_loc_20184, map_pow] at h
    exact (pow_eq_one_iff_of_nonneg (by positivity) form_nonneg_of_mem).1 h
  have hlt_103 : η ≠ 0 := fun h => by simp [h] at h_le_3447
  have h_subset_79 : ρ a ≠ 0 := by
    intro h; apply hlt_103; rw [h_arg_14563, h, mul_zero]
  have hz' : ρ ∘ Q.eval_weighted_homogeneous_scale a⁻¹ z.2 = Q.eval_weighted_homogeneous_scale η⁻¹ (Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2)) := by
    funext q
    simp only [Function.comp_apply, System.eval_weighted_homogeneous_scale, map_mul, map_zpow₀, map_inv₀]
    rw [h_arg_14563, ← mul_assoc, ← mul_zpow]
    congr 2
    field_simp
  obtain ⟨l, hl⟩ := hunit η⁻¹ ((com_102 _).2 (by rw [map_inv₀, h_le_3447, inv_one]))
  rw [com_102] at hl
  have h_loc_1292 : ∀ q, v₁ (Q.eval_weighted_homogeneous_scale η⁻¹ (Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2)) q) = v₁ (Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2) q) := by
    intro q
    show v₁ (η⁻¹ ^ Q.wt q * Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2) q) = _
    rw [map_mul, map_zpow₀, map_inv₀, h_le_3447, inv_one, one_zpow, one_mul]
  refine ⟨fun q => ?_, ⟨l, ?_⟩, ?_⟩
  · have h1 : v₁ (ρ (Q.eval_weighted_homogeneous_scale a⁻¹ z.2 q)) ≤ 1 := by
      rw [show ρ (Q.eval_weighted_homogeneous_scale a⁻¹ z.2 q) = (ρ ∘ Q.eval_weighted_homogeneous_scale a⁻¹ z.2) q from rfl, hz', h_loc_1292]
      exact hint q
    rw [ten_101] at h1
    exact (pow_le_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  · have h1 : v₁ (ρ (aeval (Q.eval_weighted_homogeneous_scale a⁻¹ z.2) (Q.δ z.1 l))) = 1 := by
      rw [hρ, ← MvPolynomial.aeval_algebraMap_apply, ← hρ, hz']
      exact hl
    rw [ten_101] at h1
    exact (pow_eq_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  have hc : Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2) p ∈ IntermediateField.adjoin F (Set.range (Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2))) :=
    IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
  have hT : adjoin_values_realized_in_base F v₁ (insert η (Set.range (Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2)))) := by
    refine h_arg_13901 F E₁ v₁ _ η (Polynomial.X ^ n - Polynomial.C (Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2) p)) h_loc_19963
      (Polynomial.monic_X_pow_sub_C _ form_nonneg_of_mem) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) form_nonneg_of_mem
      · rw [sub_zero]
        exact ⟨one_mem _, by rw [map_one]⟩
      · rw [zero_sub]
        exact ⟨neg_mem hc, by rw [map_neg_eq_map, hp1]⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, by rw [map_zero]; exact zero_le_one⟩
    · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, h_loc_20184, sub_self]
    · rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, h_le_3447, one_pow,
        mul_one, h_loc_21870]
  intro b hb
  have h_mem_1331 : η ∈ IntermediateField.adjoin F (insert η (Set.range (Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2)))) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hμ0 : algebraMap F E₁ μ ≠ 0 := (map_ne_zero _).2 hμ
  have is_unit_of_matrix_base_change : IsScalarTower.toAlgHom F E E₁ b ∈
      IntermediateField.adjoin F (insert η (Set.range (Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2)))) := by
    have hb' : IsScalarTower.toAlgHom F E E₁ b ∈ (IntermediateField.adjoin F
        (Set.range (Fin.append (Q.eval_weighted_homogeneous_scale a⁻¹ x') (Q.eval_weighted_homogeneous_scale a⁻¹ z.2)))).map (IsScalarTower.toAlgHom F E E₁) :=
      ⟨b, hb, rfl⟩
    rw [IntermediateField.adjoin_map] at hb'
    refine (IntermediateField.adjoin_le_iff.2 ?_) hb'
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · rw [Fin.append_left]
      have hq := congrFun h_loc_19747 q
      simp only [Function.comp_apply, System.eval_weighted_homogeneous_scale] at hq
      have h_loc_21336 : IsScalarTower.toAlgHom F E E₁ (Q.eval_weighted_homogeneous_scale a⁻¹ x' q) =
          η⁻¹ ^ Q.wt q * algebraMap F E₁ (μ ^ Q.wt q * x q) := by
        rw [IsScalarTower.toAlgHom_apply, System.eval_weighted_homogeneous_scale, map_mul, map_mul, map_zpow₀, map_zpow₀, ← hρ, hq, map_inv₀,
          ← mul_assoc, ← mul_assoc, ← mul_zpow, ← mul_zpow]
        congr 2
        rw [h_arg_14563, h_arg_8528]
        field_simp
      rw [h_loc_21336]
      exact mul_mem (zpow_mem (inv_mem h_mem_1331) _) (IntermediateField.algebraMap_mem _ _)
    · rw [Fin.append_right]
      have h_loc_1489 : IsScalarTower.toAlgHom F E E₁ (Q.eval_weighted_homogeneous_scale a⁻¹ z.2 q) = Q.eval_weighted_homogeneous_scale η⁻¹ (Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2)) q := by
        rw [IsScalarTower.toAlgHom_apply, ← hρ]
        exact congrFun hz' q
      rw [h_loc_1489]
      show η⁻¹ ^ Q.wt q * Q.eval_weighted_homogeneous_scale μ' (ρ ∘ z.2) q ∈ _
      exact mul_mem (zpow_mem (inv_mem h_mem_1331) _)
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨q, rfl⟩))
  obtain ⟨c, hc⟩ := hT _ is_unit_of_matrix_base_change
  refine ⟨c, ?_⟩
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply F E E₁, ← hρ, ten_101, ten_101] at hc
  exact (pow_left_inj₀ (by positivity) (by positivity) hk.ne').1 hc

end w_arith.PolynomialLinearAlgebra_1.Cone
