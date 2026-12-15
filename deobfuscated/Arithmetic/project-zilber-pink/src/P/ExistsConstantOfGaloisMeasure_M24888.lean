module
public import P.GaloisFieldMeasureCondition_M09036
public import P.InvariantPairApproximation_M30483
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.IndexedPresentationEstimate_M75752
public import P.ExistsMeasureApproximationExponent_M99242
public import P.BalancedEstimateApply_M99927
public import P.FamilyBoundComponent_M17937
public import P.FiniteWeightedFiberBound_M12591

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1.ScaleParameters

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bounded_filtration_of_scale_interval {C : ℕ} (hC : ∀ (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.extension_set_of_finset ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : indexed_polynomial_family_parameter_condition) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.BoundedFiltration (lam ^ C) Y → w.parameter_size_condition ω Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ → Y ^ n * lam ^ C ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.EquivariantApproximation ω β q n (bal_100 j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset)
    (hW : w.finite_ball_scale_bound c sc g sc.T) (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q)
    (h_loc_17165 : (q : ℝ) ≤ Real.exp sc.T) (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.EquivariantApproximation sc.ω β q sc.n (bal_100 (j + 1) (g.tendsto_centered_value_log i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨⟨hK, h_loc_12435, hβ, hlo, hΛ, -, -, -⟩, h_loc_15047, h_le_7833⟩ := hW
  obtain ⟨h7, h_loc_2689, h_le_4595⟩ := ultrascale_basic_bounds_1 sc
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_1056 := g.beta_condition
  have hη := g.inv_sq_pos
  have h_loc_19548 : C ≤ c := by nlinarith
  have det_ne_zero_1 : k * C ≤ c := by omega
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) hβ
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_ne_85 : (1 : ℝ) ≤ w.extension_set_of_finset := le_trans (by norm_num) w.radial_contraction.hundred
  have h_lt_1085 : w.extension_set_of_finset ≤ sc.T := le_trans (le_self_pow₀ h_ne_85 (by norm_num)) h_le_7833
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with homogeneous_pred
  have h_le_5226 : g.β ≤ lam := le_mul_of_one_le_right h_ne_zero_1056.le (Real.one_le_exp (by positivity))
  have h_le_3911 : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) h_loc_12435) h_ne_zero_1056.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ pol_110 (by omega))
  have h_le_1244 : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ pol_110 det_ne_zero_1) (le_trans hβ h_le_5226)
  have h_loc_18885 : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) h_le_3911 C) (pow_le_pow_right₀ h_mem_2083 h_loc_19548)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.scale_eq_4])
    have h2 := g.scale_eq_4
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [homogeneous_pred, mul_assoc, ← Real.exp_add]; ring_nf
  have h_le_6593 : 0 < lam := by positivity
  have h_loc_3903 : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
    nlinarith [sc.log_bound_eq]
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 det_ne_zero_1)
  have J := hC w β (sc.T ^ k) polynomial_relation_iff (le_trans h_lt_1085 (le_self_pow₀ pol_110 (by omega))) sc.n (j + 1) lam lam
    (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans h_le_4595 (le_self_pow₀ pol_110 (by omega))) j.2 h_le_1244 (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right h_le_6593 (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans h_loc_18885 hlo) (sc.exists_computable_growth_exponent P hP).1, (sc.exists_computable_growth_exponent P hP).2⟩)
    (FlatUltrafilterModel.parameter_size_condition.mono w hinv h_loc_15047)
    (le_trans h_loc_3903 (le_self_pow₀ pol_110 (by omega)))
    (le_trans h_loc_18885 hΛ)
    (le_trans (mul_le_mul_of_nonneg_left h_loc_18885 (by positivity)) hq)
    (le_trans h_loc_17165 (Real.exp_le_exp.2 (le_self_pow₀ pol_110 (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := FlatUltrafilterModel.EquivariantApproximation.mono w J le_rfl (mul_le_mul_of_nonneg_right h_le_3911 (by positivity)) le_rfl le_rfl
    le_rfl
  exact ⟨J'⟩

theorem galois_measure_of_principle (h : galois_equivariant_approximation_condition L) : galois_field_measure_condition L := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w β sc g hW a q _ ha hg harnack_imaginary_part hq h_loc_17165
  have h_cont_126 : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, h_loc_2689, h_le_4595⟩ := ultrascale_basic_bounds_1 sc
  have hω : w.GeneratedFunctionAlgebra sc.ω := hW.2.1.2.1
  have h_ne_85 : (1 : ℝ) ≤ w.extension_set_of_finset := le_trans (by norm_num) w.radial_contraction.hundred
  have h_lt_1085 : w.extension_set_of_finset ≤ sc.T := le_trans (le_self_pow₀ h_ne_85 (by norm_num)) hW.2.2
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans (w.card_domain_le_bound) h_lt_1085
  have J : ∀ p : Fin g.K × Fin sc.n, w.EquivariantApproximation sc.ω β q sc.n (bal_100 (p.2 + 1) (g.tendsto_centered_value_log p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (bounded_filtration_of_scale_interval hC (c₁ + 3) _ (by omega) h_cont_126 w β sc g hW q hq h_loc_17165 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with h_loc_21112
  set R₀ := X ^ C with h_arg_3195
  set relation_witness_compatible := sc.T ^ c₁ with h_arg_11010
  have hX : relation_witness_compatible * sc.T ^ 3 = X := by rw [h_arg_11010, h_loc_21112, pow_add]
  have hme_102 : 1 ≤ relation_witness_compatible := one_le_pow₀ pol_110
  have hX1 : 1 ≤ X := one_le_pow₀ pol_110
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨⟨hK, -, hβ, -, hΛ, -, -, -⟩, -, -⟩ := hW
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := bounded_indices_estimate (K₀ := w.extension_set_of_finset) hT hX hme_102 hR h_le_1699 hK0 hK form_nonneg_of_mem h_le_4595 (by linarith) h_lt_1085
  have h_loc_7910 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
    rw [h_arg_3195, h_loc_21112, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  have h_mem_2083 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_le_1699) _
  have h_le_8613 : g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤
      (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by omega)) (by positivity)
  have h_le_6439 : (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := le_rfl
  have h_le_2560 : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (mul_nonneg hK0 form_nonneg_of_mem)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith
  have h_le_1860 : ((g.K : ℝ) * sc.n + 1) * (R₀ + 2) ≤ 6 * sc.T ^ 2 * R₀ := by nlinarith
  have h_loc_24386 : 0 < X := by positivity
  have hle_124 : 0 ≤ Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have p2 : (1 : ℝ) ≤ 2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2))
    exact one_le_mul_of_one_le_of_one_le p2 hX1
  have h_loc_15926 : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith
  have h_loc_20888 : (Fintype.card w.D : ℝ) * (8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + w.extension_set_of_finset * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (relation_witness_compatible⁻¹ / 10) ^ 3) ≤ sc.ω.Λ := by
    rw [h_le_2560]
    have hB0 : (0 : ℝ) ≤ ((g.K : ℝ) * sc.n + 1) * (g.β * sc.T * R₀) + w.extension_set_of_finset * ((g.K : ℝ) * sc.n + 1) *
        (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) * Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) :=
      add_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg h_loc_15926 (by positivity)) (by positivity)) hle_124)
    have hM := quadratic_size_estimate hT hX hme_102 hR h_le_1699 hN1 hN2 (by positivity) h_le_1860 hB0 s2
    refine le_trans (mul_le_mul h_loc_24193 hM (by positivity) (by linarith)) ?_
    refine le_trans ?_ (le_trans h_le_8613 (le_trans h_le_6439 hΛ))
    rw [h_loc_7910]
    have a1 : sc.T ^ 22 ≤ sc.T ^ 40 := pow_le_pow_right₀ pol_110 (by norm_num)
    have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
    have : sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
      calc sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
        _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
    calc sc.T * (g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4) = g.β * (sc.T ^ 22 * R₀ ^ 3 * X ^ 4) := by ring
      _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := FlatUltrafilterModel.equivariant_approximation_family w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => bal_100 ((p.2 : ℕ) + 1) (g.tendsto_centered_value_log p.1)) cf J hω (inv_pos.2 h_loc_24386).le
    (fun p _ => family_bound_component p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (harnack_imaginary_part _ _)) hR
    (by positivity) (inv_pos.2 h_loc_24386) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl ((mul_div_assoc _ _ _).trans_le h_loc_20888)
  have h_loc_24996 : (fun m μ => ∑ p ∈ (Finset.univ : Finset (Fin g.K × Fin sc.n)),
      cf p * bal_100 ((p.2 : ℕ) + 1) (g.tendsto_centered_value_log p.1) m μ) = a := by
    funext m μ
    rw [hg.sum_scale_differences ha m μ, Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_range]
    rfl
  have J₂ := h_loc_24996 ▸ J₁
  have h_loc_7209 : X ^ 4 ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    refine le_trans ?_ h_mem_2083
    rw [h_loc_7910]
    calc X ^ 4 ≤ X ^ 8 * 1 * 1 := by rw [mul_one, mul_one]; exact pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by gcongr <;> exact one_le_pow₀ (by assumption)
  have h_mem_2368 : (sc.T ^ (4 * c₁ + 4))⁻¹ = (relation_witness_compatible ^ 4 * sc.T ^ 4)⁻¹ := by rw [h_arg_11010, ← pow_mul, ← pow_add]; ring_nf
  have hq' : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ (X ^ 4)⁻¹ := by
    intro P hP
    have tan_101 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_iff₀ tan_101, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_loc_19448 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.exists_computable_growth_exponent P hP).2 _
    calc ((P : ℕ) : ℝ) ^ sc.n * X ^ 4 ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
          mul_le_mul h_loc_19448 h_loc_7209 (by positivity) (by positivity)
      _ ≤ q := hq
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h_le_1176 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
    have hl : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.exists_computable_growth_exponent P hP).2
    exact le_trans (mul_le_mul_of_nonneg_left hl form_nonneg_of_mem) sc.log_bound_eq
  have hτ1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [h_loc_21112, ← pow_mul]; exact pow_le_pow_right₀ pol_110 (by omega)
  have hτ2 : 2 * (sc.T ^ (4 * c₁ + 4))⁻¹ ≤ 1 := by
    have : (2 : ℝ) ≤ sc.T ^ (4 * c₁ + 4) := le_trans (by linarith) (le_self_pow₀ pol_110 (by omega))
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  obtain ⟨finite_index_family_1, -⟩ := FlatUltrafilterModel.EquivariantApproximation.indexed_presentation_estimate w hω J₂ ha harnack_imaginary_part hτ1 hτ2 hq' hh
  have hk := inverse_scale_le hT hme_102
  rw [← h_mem_2368] at hk
  rw [h_le_2560] at finite_index_family_1
  refine Exists.elim (FlatUltrafilterModel.EquivariantApproximation.mono w finite_index_family_1 (R' := sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40))
    (B' := g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40)) (e' := (sc.T ^ c₁)⁻¹) (ε' := (sc.T ^ c₁)⁻¹)
    ?_ ?_ ?_ le_rfl ?_) fun h_arg_12348 _ => ⟨h_arg_12348⟩
  · refine le_trans s1 ?_
    rw [h_loc_7910]
    have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
    have h1 : sc.T ^ 3 ≤ sc.T ^ 40 := pow_le_pow_right₀ pol_110 (by norm_num)
    have h2 : R₀ ≤ R₀ ^ 4 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
    have h4 : R₀ ≤ R₀ ^ 4 * X ^ 8 := le_trans h2 (le_mul_of_one_le_right (by positivity) h3)
    calc sc.T ^ 3 * R₀ ≤ sc.T ^ 40 * (R₀ ^ 4 * X ^ 8) := mul_le_mul h1 h4 (by linarith) (pow_nonneg adj_101 _)
      _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
  · refine le_trans s2 ?_
    rw [h_loc_7910]
    have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
    have hβ : 0 ≤ g.β := g.beta_condition.le
    have h1 : sc.T ^ 10 ≤ sc.T ^ 40 := pow_le_pow_right₀ pol_110 (by norm_num)
    have h2 : R₀ ^ 2 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h3 : X ≤ X ^ 8 := by simpa using pow_le_pow_right₀ hX1 (show 1 ≤ 8 by norm_num)
    have h_le_389 : 0 ≤ R₀ ^ 2 := by positivity
    have h_loc_24386 : 0 ≤ X := by linarith
    have hA : 0 ≤ g.β * sc.T ^ 40 := mul_nonneg hβ (pow_nonneg adj_101 _)
    have hB : 0 ≤ g.β * sc.T ^ 40 * R₀ ^ 4 := mul_nonneg hA (by positivity)
    calc g.β * sc.T ^ 10 * R₀ ^ 2 * X ≤ g.β * sc.T ^ 40 * R₀ ^ 4 * X ^ 8 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) h2 h_le_389 hA) h3 h_loc_24386 hB
      _ = g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by ring
  · linarith
  · linarith

theorem exists_constant_of_galois_measure (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : galois_field_measure_condition L) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.finite_ball_scale_bound c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], nonnegative_function_family_bound sc.n a → g.is_ball_bound a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.InvariantPairApproximation sc β q a) :=
  exists_measure_approximation_exponent L h

end com_125.Field.Quantitative_1
