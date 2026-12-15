module
public import P.AevalMemIntermediateField_M82309

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (w : HeightOneSpectrum (𝓞 L))
  (R : Subring K) (τ : R →+* MvPowerSeries (Fin g) L) (h_loc_23724 : Valuation K ℤᵐ⁰)
  (h_loc_18647 : ∀ r : R, h_loc_23724 (r : K) = power_series_valuation (w.valuation L) (τ r))

include h_loc_18647 in
theorem valuation_algebra_map_1 (hR : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R)
    (h_loc_13545 : ∀ (c : L) (h : algebraMap L K c ∈ R), w.valuation L c ≤ 1 → τ ⟨_, h⟩ = MvPowerSeries.C c) (c : L) :
    h_loc_23724 (algebraMap L K c) = w.valuation L c := by
  have hint : ∀ c, w.valuation L c ≤ 1 → h_loc_23724 (algebraMap L K c) = w.valuation L c := by
    intro c hc
    have h1 : power_series_valuation_bound_1 (w.valuation L) (MvPowerSeries.C c : MvPowerSeries (Fin g) L) (w.valuation L c) := by
      simpa using valuation_bound_const_mul (valuation_bound_one (v := w.valuation L) (g := g)) c
    have := h_loc_18647 ⟨_, hR c hc⟩
    rw [h_loc_13545 c _ hc, h1.power_series_valuation_eq] at this
    exact this
  by_cases hc : w.valuation L c ≤ 1
  · exact hint c hc
  · have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hinv : w.valuation L c⁻¹ ≤ 1 := ((Valuation.one_lt_val_iff _ hc0).1 (lt_of_not_ge hc)).le
    have := hint c⁻¹ hinv
    rw [map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

variable {q : ℤᵐ⁰} (hq : q < 1) (h_diff_5 : ∀ r, character_scale_condition (w.valuation L) q (τ r))

include h_loc_18647 hq h_diff_5 in
theorem exists_base_element_of_equal_value [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (com_102 : ∀ c : L, h_loc_23724 (algebraMap L K c) = w.valuation L c) (x : K) :
    ∃ c : L, h_loc_23724 x = h_loc_23724 (algebraMap L K c) := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨α, hα⟩ := (power_series_bound_of_character_scale hq (h_diff_5 r)).2
  have hG := power_series_bound_of_character_scale hq (h_diff_5 s)
  obtain ⟨β, hβ⟩ := hG.2
  refine ⟨MvPowerSeries.coeff α (τ r) / MvPowerSeries.coeff β (τ s), ?_⟩
  rw [map_div₀ (algebraMap L K), map_div₀ h_loc_23724, map_div₀ h_loc_23724, com_102, com_102, hα, hβ]
  exact congrArg₂ (· / ·) (h_loc_18647 r) (h_loc_18647 s)

def truncate_series (N : ℕ) (H : MvPowerSeries (Fin g) L) : MvPolynomial (Fin g) L :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)).filter (fun α => α.degree < N),
    MvPolynomial.monomial α (MvPowerSeries.coeff α H)

omit [NumberField L] in
theorem truncation_coeff_eq_if (N : ℕ) (H : MvPowerSeries (Fin g) L) (α : Fin g →₀ ℕ) :
    (truncate_series N H).coeff α = if α.degree < N then MvPowerSeries.coeff α H else 0 := by
  classical
  simp only [truncate_series, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hd : α.degree < N
  · have hmem : α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N) := by
      rw [Finset.mem_Iic, Finsupp.le_def]
      intro j
      have : α j ≤ α.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simpa using (this.trans hd.le)
    simp [hd, hmem]
  · simp [hd]

include h_loc_18647 in
theorem integrality_of_scaled_evaluations (T : Fin g → K) {π : L} (hπ : π ≠ 0)
    (com_102 : ∀ c : L, h_loc_23724 (algebraMap L K c) = w.valuation L c)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    (P : MvPolynomial (Fin g) L) :
    power_series_valuation_bound_1 (w.valuation L) (P : MvPowerSeries (Fin g) L) (h_loc_23724 (MvPolynomial.aeval T P)) := by
  obtain ⟨k₀, hk⟩ := hS P
  obtain ⟨z, hlo_158, h_lt_6⟩ := hk k₀ le_rfl
  obtain ⟨a, ha⟩ := exists_power_series_valuation_bound_1 (w.valuation L) P
  have h := h_loc_18647 z
  rw [hlo_158, h_lt_6, (valuation_bound_const_mul ha _).power_series_valuation_eq, map_mul, com_102] at h
  have eva_108 : w.valuation L (π ^ k₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  rwa [mul_left_cancel₀ eva_108 h]

include h_loc_18647 hq h_diff_5 in
theorem valuation_specialization_of_injective [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (com_102 : ∀ c : L, h_loc_23724 (algebraMap L K c) = w.valuation L c) (T : Fin g → K)
    (h_loc_17349 : ∀ P : MvPolynomial (Fin g) L,
      power_series_valuation_bound_1 (w.valuation L) (P : MvPowerSeries (Fin g) L) (h_loc_23724 (MvPolynomial.aeval T P)))
    {π : L} (hπ : π ≠ 0)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    {x : K} (hx : h_loc_23724 x ≤ 1) :
    ∃ (B A : MvPolynomial (Fin g) L) (b : L), b ≠ 0 ∧ h_loc_23724 (MvPolynomial.aeval T B) = w.valuation L b ∧
      h_loc_23724 (MvPolynomial.aeval T A) ≤ w.valuation L b ∧
      h_loc_23724 (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) < w.valuation L b := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [show algebraMap R K r = (r : K) from rfl, show algebraMap R K s = (s : K) from rfl] at hx ⊢
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsK : (s : K) ≠ 0 := by simpa using hs0
  have hF := power_series_bound_of_character_scale hq (h_diff_5 r)
  have hG := power_series_bound_of_character_scale hq (h_diff_5 s)
  have hbv : power_series_valuation (w.valuation L) (τ s) ≠ 0 := fun h => hinj s hs0 (hG.valuation_bound_zero_iff.1 h)
  obtain ⟨α₀, hα₀⟩ := hG.2
  have analytic_polynomial_condition_of_special_linear : MvPowerSeries.coeff α₀ (τ s) ≠ 0 := by
    intro h
    apply hbv
    rw [← hα₀, h, map_zero]
  have hrs : power_series_valuation (w.valuation L) (τ r) ≤ power_series_valuation (w.valuation L) (τ s) := by
    rw [map_div₀, h_loc_18647 r, h_loc_18647 s] at hx
    exact (div_le_one₀ (zero_lt_iff.2 hbv)).1 hx
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hbv)
  simp only [Units.val_mk0] at hN
  set bv := power_series_valuation (w.valuation L) (τ s)
  have h_loc_18716 : ∀ H : MvPowerSeries (Fin g) L, character_scale_condition (w.valuation L) q H → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (H - (truncate_series N H : MvPowerSeries (Fin g) L))) < bv := by
    intro H hH α
    rw [map_sub, MvPolynomial.coeff_coe, truncation_coeff_eq_if]
    split_ifs with hd
    · rw [sub_self, map_zero]
      exact zero_lt_iff.2 hbv
    · rw [sub_zero]
      exact (hH α).trans_lt ((pow_le_pow_right_of_le_one' hq.le (not_lt.1 hd)).trans_lt hN)
  have hle : ∀ (H : MvPowerSeries (Fin g) L) (a : ℤᵐ⁰), power_series_valuation_bound_1 (w.valuation L) H a → a ≤ bv → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (truncate_series N H : MvPowerSeries (Fin g) L)) ≤ bv := by
    intro H a ha hab α
    rw [MvPolynomial.coeff_coe, truncation_coeff_eq_if]
    split_ifs
    · exact (ha.1 α).trans hab
    · rw [map_zero]
      exact zero_le'
  have h_loc_22652 := hle (τ s) bv hG le_rfl
  have h_loc_241 := hle (τ r) _ hF hrs
  have h_lt_1151 : α₀.degree < N := by
    by_contra h
    have := (h_diff_5 s α₀).trans (pow_le_pow_right_of_le_one' hq.le (not_lt.1 h))
    rw [hα₀] at this
    exact absurd hN (not_lt.2 this)
  have hBmax : power_series_valuation_bound_1 (w.valuation L) (truncate_series N (τ s) : MvPowerSeries (Fin g) L) bv :=
    ⟨h_loc_22652, α₀, by rw [MvPolynomial.coeff_coe, truncation_coeff_eq_if, if_pos h_lt_1151, hα₀]⟩
  have h_loc_15781 : h_loc_23724 (MvPolynomial.aeval T (truncate_series N (τ s))) = bv := (h_loc_17349 _).plane_interpolation_bound hBmax
  have h_le_2198 : h_loc_23724 (MvPolynomial.aeval T (truncate_series N (τ r))) ≤ bv := by
    obtain ⟨α, hα⟩ := (h_loc_17349 (truncate_series N (τ r))).2
    rw [← hα]
    exact h_loc_241 α
  refine ⟨truncate_series N (τ s), truncate_series N (τ r), _, analytic_polynomial_condition_of_special_linear, h_loc_15781.trans hα₀.symm, hα₀.symm ▸ h_le_2198, ?_⟩
  rw [hα₀]
  obtain ⟨finite_intersection_property, h_loc_22556⟩ := hS (truncate_series N (τ s))
  obtain ⟨pow_mul_unit_identity, h_loc_24641⟩ := hS (truncate_series N (τ r))
  obtain ⟨projective_reduction_family, h_arg_4637, h_arg_8743⟩ := h_loc_22556 (max finite_intersection_property pow_mul_unit_identity) (le_max_left _ _)
  obtain ⟨projective_filtration_family, h_arg_6162, h_arg_7180⟩ := h_loc_24641 (max finite_intersection_property pow_mul_unit_identity) (le_max_right _ _)
  have hm0 : w.valuation L (π ^ max finite_intersection_property pow_mul_unit_identity) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  have height_ratio_le : (s : K) * ((r : K) / s) = r := by field_simp
  have h_loc_12289 : ((projective_reduction_family * r - projective_filtration_family * s : R) : K) = algebraMap L K (π ^ max finite_intersection_property pow_mul_unit_identity) * (s : K) *
      (MvPolynomial.aeval T (truncate_series N (τ s)) * ((r : K) / s) - MvPolynomial.aeval T (truncate_series N (τ r))) := by
    push_cast
    rw [h_arg_4637, h_arg_6162]
    simp only [map_pow]
    linear_combination (-(algebraMap L K π ^ max finite_intersection_property pow_mul_unit_identity * MvPolynomial.aeval T (truncate_series N (τ s)))) * height_ratio_le
  have h_loc_4787 : τ (projective_reduction_family * r - projective_filtration_family * s) = MvPowerSeries.C (π ^ max finite_intersection_property pow_mul_unit_identity) *
      ((truncate_series N (τ s) : MvPowerSeries (Fin g) L) * τ r - (truncate_series N (τ r) : MvPowerSeries (Fin g) L) * τ s) := by
    rw [map_sub, map_mul, map_mul, h_arg_8743, h_arg_7180]
    ring
  have h_ne_zero_1195 : bv * bv ≠ 0 := mul_ne_zero hbv hbv
  have h_loc_18036 : h_loc_23724 ((projective_reduction_family * r - projective_filtration_family * s : R) : K) < w.valuation L (π ^ max finite_intersection_property pow_mul_unit_identity) * (bv * bv) := by
    obtain ⟨γ, hγ⟩ := (power_series_bound_of_character_scale hq (h_diff_5 (projective_reduction_family * r - projective_filtration_family * s))).2
    rw [h_loc_18647, ← hγ, h_loc_4787, MvPowerSeries.coeff_C_mul, map_mul]
    refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.2 hm0)
    have local_valuation_transfer_of_variable_family : (truncate_series N (τ s) : MvPowerSeries (Fin g) L) * τ r -
        (truncate_series N (τ r) : MvPowerSeries (Fin g) L) * τ s =
        (truncate_series N (τ s) : MvPowerSeries (Fin g) L) * (τ r - truncate_series N (τ r)) -
          (truncate_series N (τ r) : MvPowerSeries (Fin g) L) * (τ s - truncate_series N (τ s)) := by ring
    rw [local_valuation_transfer_of_variable_family, map_sub]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ h_ne_zero_1195 fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (h_loc_22652 p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (h_loc_18716 _ (h_diff_5 r) p.2) (zero_lt_iff.2 hbv))
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ h_ne_zero_1195 fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (h_loc_241 p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (h_loc_18716 _ (h_diff_5 s) p.2) (zero_lt_iff.2 hbv))
  rw [h_loc_12289, map_mul, map_mul, com_102, h_loc_18647 s] at h_loc_18036
  by_contra has_independent_restrictions
  push_neg at has_independent_restrictions
  have := mul_le_mul' (le_refl (w.valuation L (π ^ max finite_intersection_property pow_mul_unit_identity) * bv)) has_independent_restrictions
  exact absurd h_loc_18036 (not_lt.2 (by rw [← mul_assoc]; exact this))

end w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition
