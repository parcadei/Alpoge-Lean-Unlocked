module

public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma padic_curve_relation_refl (W : WeierstrassCurve ℤ_[p]) : padic_curve_relation W W :=
  ⟨0, 0, 0, by rw [← VariableChange.one_def, one_smul]⟩

private lemma padic_curve_relation_trans {W W' W'' : WeierstrassCurve ℤ_[p]} (h : padic_curve_relation W W')
    (h' : padic_curve_relation W' W'') : padic_curve_relation W W'' := by
  obtain ⟨r, s, t, rfl⟩ := h
  obtain ⟨r', s', t', rfl⟩ := h'
  refine ⟨r' + r, s' + s, t' + r' * s + t, ?_⟩
  rw [← mul_smul]
  congr 1
  ext <;> simp [VariableChange.mul_def]

private lemma discriminant_eq_of_padic_curve_relation {W W' : WeierstrassCurve ℤ_[p]}
    (h : padic_curve_relation W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma padic_pow_dvd_iff_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma exists_related_star_model (exists_square_parameter_configuration : curve_prime_local_condition) (noe_100 : weierstrass_prime_property_1) (d : ℕ) :
    ∀ (n : ℕ) (W : WeierstrassCurve ℤ_[p]), 1 ≤ n → HasStarOrders_1 W n → W.Δ ≠ 0 →
      W.Δ.valuation < n + d →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (k : ℕ), padic_curve_relation W W' ∧
        has_reduction_type W' (.h_arg_5960 (k + 1)) := by
  induction d with
  | zero =>
    intro n W hn hW hΔ wed_100
    have := (padic_pow_dvd_iff_le_valuation hΔ _).1 (noe_100 p W n hn hW).1
    omega
  | succ d ih =>
    intro n W hn hW hΔ wed_100
    by_cases ht : SatisfiesStarCondition_1 W n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨W, k, padic_curve_relation_refl W, hW, ht⟩
    · obtain ⟨W', hW', h_arg_11270⟩ := exists_square_parameter_configuration p W n hn hW ht
      have h_loc_21985 := discriminant_eq_of_padic_curve_relation hW'
      obtain ⟨W'', k, h_loc_16231, hk⟩ :=
        ih (n + 1) W' (by omega) h_arg_11270 (by rwa [h_loc_21985]) (by rw [h_loc_21985]; omega)
      exact ⟨W'', k, padic_curve_relation_trans hW' h_loc_16231, hk⟩

theorem local_ideal_reduction_lemma : local_reduction_condition := by
  intro hcusp h_loc_16882 scaled_root_bound exists_square_parameter_configuration noe_100 p _ W hΔ
  have complex_function_pairing : ∀ W' : WeierstrassCurve ℤ_[p], padic_curve_relation W W' → ∀ κ, has_reduction_type W' κ →
      ∃ W'' : WeierstrassCurve ℤ_[p], padic_curve_relation W W'' ∧
        ((∃ κ, has_reduction_type W'' κ) ∨ HasCoefficientOrders_1 W'' 1 2 3 4 6) :=
    fun W' h κ hκ => ⟨W', h, Or.inl ⟨κ, hκ⟩⟩
  by_cases h_loc_2456 : (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄
  swap
  · refine complex_function_pairing W (padic_curve_relation_refl W) (.h_arg_4673 W.Δ.valuation)
      ⟨(padic_pow_dvd_iff_le_valuation hΔ _).2 le_rfl, by rw [padic_pow_dvd_iff_le_valuation hΔ]; omega, ?_⟩
    by_contra! h
    exact h_loc_2456 ⟨by simpa using (padic_pow_dvd_iff_le_valuation hΔ 1).2 (by omega), h.2⟩
  obtain ⟨W₁, h₁, hc⟩ := hcusp p W h_loc_2456.1 h_loc_2456.2
  by_cases h₆ : (p : ℤ_[p]) ^ 2 ∣ W₁.a₆
  swap
  · exact complex_function_pairing W₁ h₁ .h_arg_11857 ⟨hc, h₆⟩
  by_cases h₈ : (p : ℤ_[p]) ^ 3 ∣ W₁.b₈
  swap
  · exact complex_function_pairing W₁ h₁ .h_arg_12436 ⟨hc, h₆, h₈⟩
  by_cases h_loc_19943 : (p : ℤ_[p]) ^ 3 ∣ W₁.b₆
  swap
  · exact complex_function_pairing W₁ h₁ .h_arg_4618 ⟨hc, h₆, h₈, h_loc_19943⟩
  obtain ⟨W₂, h₂, ho₂⟩ := h_loc_16882 p W₁ hc h₆ h₈ h_loc_19943
  replace h₂ := padic_curve_relation_trans h₁ h₂
  by_cases hd : (p : ℤ_[p]) ^ 7 ∣ cubicDisc_1 W₂
  swap
  · exact complex_function_pairing W₂ h₂ (.h_arg_5960 0) ⟨ho₂, hd⟩
  obtain ⟨W₃, h₃, h_arg_6788⟩ := (scaled_root_bound p W₂).1 ho₂ hd
  replace h₃ := padic_curve_relation_trans h₂ h₃
  have h_loc_13144 : W₃.Δ = W.Δ := discriminant_eq_of_padic_curve_relation h₃
  by_cases ha₂ : (p : ℤ_[p]) ^ 2 ∣ W₃.a₂
  swap
  · obtain ⟨h_arg_13741, k, h₄, hk⟩ := exists_related_star_model exists_square_parameter_configuration noe_100 W.Δ.valuation 1 W₃ le_rfl
      ⟨h_arg_6788, ha₂⟩ (by rwa [h_loc_13144]) (by rw [h_loc_13144]; omega)
    exact complex_function_pairing h_arg_13741 (padic_curve_relation_trans h₃ h₄) _ hk
  have h_loc_5088 : HasCoefficientOrders_1 W₃ 1 2 2 3 4 := ⟨h_arg_6788.1, ha₂, h_arg_6788.2.2⟩
  by_cases hb : (p : ℤ_[p]) ^ 5 ∣ W₃.b₆
  swap
  · exact complex_function_pairing W₃ h₃ .h_arg_2413 ⟨h_loc_5088, hb⟩
  obtain ⟨h_arg_13741, h₄, h_arg_1874⟩ := (scaled_root_bound p W₃).2 h_loc_5088 hb
  replace h₄ := padic_curve_relation_trans h₃ h₄
  by_cases h_loc_8915 : (p : ℤ_[p]) ^ 4 ∣ h_arg_13741.a₄
  swap
  · exact complex_function_pairing h_arg_13741 h₄ .h_arg_3775 ⟨h_arg_1874, h_loc_8915⟩
  have h_loc_11126 : HasCoefficientOrders_1 h_arg_13741 1 2 3 4 5 :=
    ⟨h_arg_1874.1, h_arg_1874.2.1, h_arg_1874.2.2.1, h_loc_8915, h_arg_1874.2.2.2.2⟩
  by_cases h_ne_zero_923 : (p : ℤ_[p]) ^ 6 ∣ h_arg_13741.a₆
  swap
  · exact complex_function_pairing h_arg_13741 h₄ .h_arg_14552 ⟨h_loc_11126, h_ne_zero_923⟩
  exact ⟨h_arg_13741, h₄, Or.inr ⟨h_arg_1874.1, h_arg_1874.2.1, h_arg_1874.2.2.1, h_loc_8915, h_ne_zero_923⟩⟩

end Corollaries_1.ConductorCount_1
