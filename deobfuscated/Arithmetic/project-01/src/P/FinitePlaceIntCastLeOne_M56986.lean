import P.DominatedFunctional_M79335
import P.PolynomialAbsoluteValueConditionHolds_M35560

noncomputable section
namespace w_arith.RelativeForm_1
open Polynomial NumberField Module w_arith.One

private theorem fiber_sum_scalar_mul {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : finsum_over_fiber_eq_base_add_ite x₀ (π • u) = algebraMap k F π * finsum_over_fiber_eq_base_add_ite x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [finsum_over_fiber_eq_base_add_ite]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem extended_substitution_smul {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k) (f : MvPolynomial (Fin d) ℚ) :
    extended_substitution t (π • u) f = π * extended_substitution t u f := by
  simp only [extended_substitution, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem extended_substitution_vanishes {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : extended_substitution t u f = 0 := by
  simp only [extended_substitution, h, div_zero]

private theorem finite_place_is_nonarchimedean_1 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem finite_place_int_cast_le_one_2 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (finite_place_is_nonarchimedean_1 v)

theorem finite_place_height_bound_of_place_bounds : absolute_value_condition_16 := by
  intro hSB h_loc_12620 k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 h_loc_24063 hπ h_exists_154 hc hint
  obtain ⟨m, hm, h_loc_2631⟩ := h_loc_24063
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have lie_103 : 0 < N := zero_lt_one.trans hN1
  have h_le_522 : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have h_loc_9626 : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have exists_bounded_automorphy_factor_1 : P (finsum_over_fiber_eq_base_add_ite x₀ u) * P (algebraMap k F π) = P (finsum_over_fiber_eq_base_add_ite x₀ (π • u)) := by
    rw [fiber_sum_scalar_mul, map_mul, mul_comm]
  by_cases uniformizer_ne_zero_1 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [uniformizer_ne_zero_1]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (h_le_522 _) (h_le_522 _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have h_ne_zero_994 : w π = N⁻¹ := by
    rw [(h_loc_12620 k w).1 π uniformizer_ne_zero_1, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := h_exists_154 π
  have hbound : ∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (extended_substitution (projective_coefficient_polynomial k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [extended_substitution_smul, h_loc_2631]
    refine pow_le_one₀ (h_loc_9626 _) ?_
    by_cases ha : MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f = 0
    · simp [extended_substitution_vanishes _ _ _ ha]
    have h := hint f hf ha
    set L := extended_substitution (projective_coefficient_polynomial k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (finite_place_int_cast_le_one_2          w o) (h_loc_9626 _) lie_103.le
            _ = N := mul_one N
    rw [map_mul, h_ne_zero_994]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 lie_103.le)
      _ = 1 := inv_mul_cancel₀ lie_103.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ (Or.inl (finite_place_is_nonarchimedean_1 P)) hbound
  refine ⟨by rw [exists_bounded_automorphy_factor_1]; exact h1, fun q hq hdi_100 h_loc_3991 => ?_⟩
  obtain ⟨h_loc_13632, h2b⟩ := h2 q hq hdi_100 h_loc_3991
  refine ⟨by rw [exists_bounded_automorphy_factor_1]; exact h_loc_13632, fun hx => ?_⟩
  rw [exists_bounded_automorphy_factor_1]
  have h_loc_12649 : P (d.factorial : F) = 1 :=
    w_arith.RelativeForm_1.polynomial_absolute_value_condition_holds_1 F P.1 q d.factorial hq (finite_place_is_nonarchimedean_1 P) h_loc_3991
      (by rw [hq.dvd_factorial, not_le]; exact hdi_100)
  have h_loc_24908 : w (d.factorial : k) = 1 := by
    have h := h_loc_2631 (d.factorial : k)
    rw [map_natCast, h_loc_12649] at h
    exact (pow_eq_one_iff_of_nonneg (h_loc_9626 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [h_loc_2631, map_mul, h_ne_zero_994]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 lie_103.le) (h_loc_9626 _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 lie_103.le)
      _ = 1 := inv_mul_cancel₀ lie_103.ne'
  intro f hf ha
  have h_loc_11950 : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f) =
      order w (MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f) := by
    have eva_108 : (d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have wed_100 := (h_loc_12620 k w).1 _ eva_108
    rw [map_mul, map_pow, h_loc_24908, one_pow, one_mul, (h_loc_12620 k w).1 _ ha] at wed_100
    have := zpow_right_injective₀ lie_103 hN1.ne' wed_100
    omega
  refine ⟨order w (MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [h_loc_2631, (h_loc_12620 k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [extended_substitution_smul, h_loc_2631, show π * extended_substitution (projective_coefficient_polynomial k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f) : k) = π * (extended_substitution (projective_coefficient_polynomial k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f) : k)) by rw [h_loc_11950]; ring,
      map_mul, h_ne_zero_994]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 lie_103.le) (h_loc_9626 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 lie_103.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end w_arith.RelativeForm_1
