module

public import P.BoundedAdjointLattice_M95141

@[expose] public section

namespace Corollaries_1

open Real

private theorem log_curve_height_ge_one (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (complex_curve_height (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h_loc_7337 : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : complex_curve_height (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [complex_curve_height, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have h_loc_15676 : (864 : ℝ) ≤ complex_curve_height (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private theorem conductor_le_of_torsion_bound (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ weierstrass_model A B) (N : ℕ)
    (hN : ∀ s : Finset (weierstrass_model A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    weierstrass_conductor W ≤ N := by
  unfold weierstrass_conductor
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

theorem weierstrass_finite_l_series_formula : curve_lseries_analytic_condition := by
  intro h_mem_2554 hCoeff h_arg_10203 h_arg_4630 h_arg_1165 h_loc_18763 h_loc_21809 h_loc_1609 r k δ hδ
  obtain ⟨C₁, hC₁⟩ := h_arg_4630 r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := h_arg_1165 (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, h_loc_13037⟩ := h_loc_1609 k
  obtain ⟨N₀, hN₀⟩ := h_loc_21809
  obtain ⟨_, _, hSM⟩ := h_loc_18763
  have h_le_3171 : 0 ≤ max C₁ 0 := le_max_right _ _
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro W L M f G θ h_mem_328 hG hθ P hP
  obtain ⟨hΔ, stable_subspace_of_commuting_span, -, hM, hf⟩ := h_mem_328
  have hE := h_mem_2554 W hΔ stable_subspace_of_commuting_span
  have h_loc_24000 := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := h_arg_10203 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ stable_subspace_of_commuting_span
  have hT : weierstrass_conductor (W.baseChange ℚ) ≤ N₀ := conductor_le_of_torsion_bound _ e N₀ (hN₀ A B hdisc)
  have h_mem_2487 := (hC₂ W hΔ stable_subspace_of_commuting_span).1
  have hR := h_loc_13037 W hΔ stable_subspace_of_commuting_span P hP
  have exh_100 := log_curve_height_ge_one W hΔ
  have first_period_eq : 0 < M := hM
  have h_lt_1269 : (0 : ℝ) < M := by exact_mod_cast first_period_eq
  have h_le_1119 : (0 : ℝ) < weierstrass_conductor_1 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd first_period_eq
  have hNM : (weierstrass_conductor_1 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd first_period_eq hdvd
  have ten_101 : (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + δ / 2)) :=
    Real.rpow_le_rpow_of_nonpos h_le_1119 hNM (by linarith)
  have hsplit :
      (M : ℝ) ^ (1 / 2 + θ + δ) = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) := by
    rw [← Real.rpow_add h_lt_1269]
    congr 1
    ring
  have hinv : (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) = 1 := by
    rw [← Real.rpow_add h_lt_1269, add_neg_cancel, Real.rpow_zero]
  have hp1 : 0 < (M : ℝ) ^ (θ + δ / 2) := Real.rpow_pos_of_pos h_lt_1269 _
  have h_loc_12475 : c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ real_curve_invariant (W.map (Int.castRingHom ℝ)) :=
    (mul_le_mul_of_nonneg_left ten_101 hc₂.le).trans h_mem_2487
  have hR' : c₃ ≤ point_family_regulator (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (complex_curve_height (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ exh_100
    nlinarith
  have hA : c₂ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * real_curve_invariant (W.map (Int.castRingHom ℝ)) := by
    calc c₂ * (M : ℝ) ^ (θ + δ / 2)
        = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
            (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [show (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
              (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) = (M : ℝ) ^ (θ + δ / 2) * c₂ *
              ((M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2))) by ring, hinv]
          ring
      _ ≤ _ := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left h_loc_12475 (by positivity)
  have hlo_102 : c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * real_curve_invariant (W.map (Int.castRingHom ℝ)) *
        point_family_regulator (W.baseChange ℚ) P := by
    have h_le_1239 : 0 ≤ c₂ * (M : ℝ) ^ (θ + δ / 2) := by positivity
    calc c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) = (c₂ * (M : ℝ) ^ (θ + δ / 2)) * c₃ := by ring
      _ ≤ _ := mul_le_mul hA hR' hc₃.le (h_le_1239.trans hA)
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ‖iteratedDeriv r G 1‖ / r.factorial ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) :=
    (div_le_self (norm_nonneg _) hfac).trans
      (h_loc_24000.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp1.le))
  have h2 : (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have h_le_5097 : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  calc ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (mul_nonneg h_le_3171 hp1.le)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2)) := by
        rw [div_mul_eq_mul_div, eq_div_iff h_le_5097.ne']
        ring
    _ ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * ((M : ℝ) ^ (1 / 2 + θ + δ) *
          real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P) :=
        mul_le_mul_of_nonneg_left hlo_102 (div_nonneg (mul_nonneg h_le_3171 (sq_nonneg _)) h_le_5097.le)
    _ = _ := by ring

end Corollaries_1
