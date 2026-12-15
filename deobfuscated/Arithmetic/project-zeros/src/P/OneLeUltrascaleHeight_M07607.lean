module
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SeparatedScaleBounds_M23067
public import P.ResidueConditionMono_M52460
public import P.WtNonneg_M99748

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

variable {w : com_125.FlatUltrafilterModel}

theorem rational_box_error_estimate {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {a b : σ → RootEnumerationCertificate} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ}
    (S : RationalBoxApproximation_1 w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em) {D' R' o' ν' e' U' δ' h_arg_8699 h_arg_14256 em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ h_arg_8699) (hΛ : h_arg_11968 ≤ h_arg_14256) (hem : em ≤ em') :
    ∃ S' : RationalBoxApproximation_1 w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' h_arg_8699 WeightedIrreducibilityBounds h_arg_14256 em', S'.y = S.y := by
  obtain ⟨ζ, hζ, h_loc_19040⟩ := S.mab_100
  refine ⟨{ y := S.y
            rat := FiniteIndexData.cartier_image_condition_mono S.rat hR hD ho
            exists_uniform_weight_power_bound := S.exists_uniform_weight_power_bound.trans hν
            mab_100 := ⟨ζ, hζ, fun X hX => (h_loc_19040 X hX).trans
              (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
            abv := ScaledFiltrationCompatibility.residue_condition_mono hU hδ S.abv
            upper := fun ζ₁ hζ₁ => FiniteIndexData.family_le_mono (S.upper ζ₁ hζ₁)
              (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
            mod := FiniteIndexData.analytic_matrix_bounds_mono S.mod hΛ hem }, rfl⟩

theorem box_approximation_mono {sc : RationalUltrascale} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} (S : UniformModulusBoxApproximation w sc h η σ₀ g q D R o ε lo U δ) {D' R' o' ε' U' δ' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U) (hδ : δ ≤ δ') :
    Nonempty (UniformModulusBoxApproximation w sc h η σ₀ g q D' R' o' ε' lo U' δ') := by
  obtain ⟨s', hs'⟩ := ScaledFiltrationCompatibility.RationalBoxApproximation.mono hD hR ho hε S.st
  exact ⟨{ st := s', abv := by rw [hs']; exact ScaledFiltrationCompatibility.residue_condition_mono hU hδ S.abv }⟩

theorem ultrascale_parameter_bounds_mono {c c' : ℕ} {Θ scale_eq_1 : ℝ} {sc : RationalUltrascale} {h η : ℝ} {M M' : ℕ} (S : UltrascaleParameterBounds c Θ sc h η M)
    (hc : c' ≤ c) (hΘ : Θ ≤ scale_eq_1) (h_ne_zero_973 : scale_eq_1 ^ c' ≤ sc.T) (hM : (M' : ℝ) ≤ scale_eq_1) : UltrascaleParameterBounds c' scale_eq_1 sc h η M' := by
  exact ⟨S.ge.trans hΘ, h_ne_zero_973, hM, S.eta.trans hΘ, S.log_growth_bound_1.trans hΘ, S.hT.trans hΘ, S.coeff_gap_sub_one, S.error_le_inv_two_pow,
    S.measure_eq_of_bound⟩

theorem card_indexed_configuration (m r : ℕ) (Λ : Type) [Fintype Λ] (hr : r < m) :
    Fintype.card (indexed_configuration m r Λ) = Fintype.card Λ * (r + 1) := by
  have e : indexed_configuration m r Λ ≃ Λ × Fin (r + 1) :=
    { toFun := fun α => (α.1.1, ⟨(α.1.2 : ℕ) + r - m, by have := α.1.2.isLt; omega⟩)
      invFun := fun β => ⟨(β.1, ⟨(β.2 : ℕ) + m - r, by have := β.2.isLt; omega⟩), by
        have := β.2.isLt
        show m ≤ (β.2 : ℕ) + m - r + r
        omega⟩
      left_inv := fun α => by
        obtain ⟨⟨l, s⟩, hs⟩ := α
        have hs' : m ≤ (s : ℕ) + r := hs
        have := s.isLt
        exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)))
      right_inv := fun β => by
        obtain ⟨l, t⟩ := β
        have := t.isLt
        exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

theorem sum_root_weights_bound {σ : Type} [Fintype σ] (a : σ → RootEnumerationCertificate) (ha : ∀ α j k, a α j k ≤ 1) {η : ℝ} (hη : 0 < η)
    (h_le_3447 : η ≤ 1 / 10000) (m : ℕ) : ∑ α, RootEnumerationCertificate.wt (a α) η m 0 (integer_scale η) ≤ Fintype.card σ * m := by
  have hw : (integer_scale η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold integer_scale
    exact (Int.ceil_lt_add_one _).le
  have h2 : (integer_scale η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hw hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (integer_scale η * η) ≤ 2 := by
    calc Real.exp (integer_scale η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]
  have hnn : (0 : ℤ) ≤ integer_scale η := by
    unfold integer_scale
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have bounded_field_representation_one : ∀ α, RootEnumerationCertificate.wt (a α) η m 0 (integer_scale η) ≤ m := fun α => by
    have h := root_weight_le_exp_sub_one (a α) (ha α) hη.le m hnn
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  calc ∑ α, RootEnumerationCertificate.wt (a α) η m 0 (integer_scale η) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => bounded_field_representation_one α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem one_le_ultrascale_height {ce c : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h : ℝ} (hs : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h) : 1 ≤ sc.Y := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_3732 : 1 ≤ h := (one_le_pow₀ pol_110).trans hs.scale_pow_le_2
  have h_loc_16353 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_loc_2689 : sc.lo ≤ sc.Y := le_trans (sc.exists_computable_growth_exponent P hP).1 (sc.exists_computable_growth_exponent P hP).2
  exact ((one_le_pow₀ h_loc_16353).trans hs.lower_scale_ge).trans h_loc_2689

theorem log_scale_bounds_1 {ce c : ℕ} {B x Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ} {M : ℕ} (hs : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h)
    (hS : UltrascaleParameterBounds c Θ sc h η M) (hc : 1 ≤ c) :
    100 ≤ sc.T ∧ sc.T ≤ h ∧ Real.exp 1 ≤ sc.Y ∧ (sc.n : ℝ) ≤ Θ ∧ Real.log sc.T ≤ Θ := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have h_loc_2794 : sc.T ≤ h := (le_self_pow₀ pol_110 hc0).trans hs.scale_pow_le_2
  have h_le_3732 : 1 ≤ h := pol_110.trans h_loc_2794
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_loc_2689 : sc.lo ≤ sc.Y := le_trans (sc.exists_computable_growth_exponent P hP).1 (sc.exists_computable_growth_exponent P hP).2
  have h_loc_16353 : 100 ≤ h * sc.T := by nlinarith [sc.hundred_le_thirtieth_power]
  have ten_101 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) hc0
  have hY : 100 ≤ sc.Y := by linarith [hs.lower_scale_ge]
  have he : Real.exp 1 ≤ sc.Y := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hY
  have h_loc_3706 : 1 ≤ Real.log sc.Y := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hn : (sc.n : ℝ) ≤ Θ := (le_mul_of_one_le_right (Nat.cast_nonneg _) h_loc_3706).trans hS.log_growth_bound_1
  have h_loc_4601 : Real.log sc.T ≤ Θ := (Real.log_le_log adj_101 (by nlinarith)).trans hS.hT
  exact ⟨sc.hundred_le_thirtieth_power, h_loc_2794, he, hn, h_loc_4601⟩

theorem neg_mul_error_le_rpow {c : ℕ} {Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ} {M : ℕ} (hS : UltrascaleParameterBounds c Θ sc h η M) (k : ℕ)
    (hk : 19683 * k ≤ c) : prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ Θ ^ (-(k : ℝ)) := by
  have h_le_3767 : 0 < Θ := by linarith [hS.ge]
  have h_le_5806 : 1 ≤ Θ := by linarith [hS.ge]
  have h_loc_18456 : 0 < Θ ^ c := pow_pos h_le_3767 c
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  have ten_101 : ((1 / 3 : ℝ) ^ 9) = 1 / 19683 := by norm_num
  rw [ten_101]
  calc sc.T ^ (-(1 / 19683 : ℝ)) ≤ (Θ ^ c) ^ (-(1 / 19683 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h_loc_18456 hS.pow_le (by norm_num)
    _ = Θ ^ (-((c : ℝ) / 19683)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767.le]
        congr 1
        ring
    _ ≤ Θ ^ (-(k : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le h_le_5806
        have : (19683 * k : ℝ) ≤ c := by exact_mod_cast hk
        linarith

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights
