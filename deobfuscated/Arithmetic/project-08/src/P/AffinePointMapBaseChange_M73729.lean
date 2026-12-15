module
public import P.WeierstrassCurveOfJParameter_M49856

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace DedekindWeierstrass_1

private lemma valuation_two_three_of_twelve {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (h12 : w.valuation L 12 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have := w.valuation_le_one (K := L) (2 : 𝓞 L)
    convert this using 2; rfl
  have h3 : w.valuation L 3 ≤ 1 := by
    have := w.valuation_le_one (K := L) (3 : 𝓞 L)
    convert this using 2; rfl
  have h_loc_17291 : w.valuation L 2 * (w.valuation L 2 * w.valuation L 3) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num; exact h12
  have h23 : w.valuation L 2 * w.valuation L 3 ≤ 1 := mul_le_one' h2 h3
  have hb : w.valuation L 2 * w.valuation L 3 = 1 := by
    refine le_antisymm h23 ?_
    have := mul_le_of_le_one_left' (a := w.valuation L 2 * w.valuation L 3) h2
    rwa [h_loc_17291] at this
  have ha : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    have := mul_le_of_le_one_right' (a := w.valuation L 2) h3
    rwa [hb] at this
  refine ⟨ha, ?_⟩
  rw [ha, one_mul] at hb
  exact hb

private lemma affine_point_map_base_change {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (weighted_norm_bound_descent : WeierstrassCurve L) (P : weighted_norm_bound_descent.toAffine.Point) :
    (Affine.Point.map (W' := weighted_norm_bound_descent) (Algebra.ofId L L')
      (P : (weighted_norm_bound_descent.baseChange L).toAffine.Point)).xRep 0 =
      algebraMap L L' (P.xRep 0) := by
  cases P with
  | zero =>
    change ((0 : (weighted_norm_bound_descent.baseChange L').toAffine.Point)).xRep 0 = algebraMap L L' 1
    rw [Affine.Point.xRep_zero, map_one]; rfl
  | some h => rfl

private lemma x_rep_eq_of_apply_zero_eq {K : Type} [Field K] {W : WeierstrassCurve K}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some hP' =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some hQ' =>
      simp only [Affine.Point.xRep_some] at h ⊢
      simpa using h

lemma exceptional_j_valuation_case {L : Type} [Field L] [NumberField L] (weighted_norm_bound_descent : WeierstrassCurve L)
    (w : HeightOneSpectrum (𝓞 L)) (T : weighted_norm_bound_descent.toAffine.Point) (l : ℕ) (j₀ : ℤ) (θ ρ : L)
    (h_mem_2233 : (j₀ = 1728 ∧ ρ = -1 ∧ w.valuation L weighted_norm_bound_descent.c₄ ^ 3 = w.valuation L weighted_norm_bound_descent.Δ) ∨
      (j₀ = 0 ∧ ρ = θ ∧ w.valuation L weighted_norm_bound_descent.c₆ ^ 2 = w.valuation L weighted_norm_bound_descent.Δ))
    (h12 : w.valuation L 12 = 1) (adj_101 : T ≠ 0) (pol_110 : T.xRep 0 ≠ 1)
    (h_loc_4601 : l • T ≠ 0)
    (int_109 : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * weighted_norm_bound_descent.b₂) ^ 6 <
      w.valuation L weighted_norm_bound_descent.Δ) :
    ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
      (e : ℕ) (t₀ : L') (C : VariableChange L')
      (ε : (C • weighted_norm_bound_descent.baseChange L').toAffine.Point ≃+ (weighted_norm_bound_descent.baseChange L').toAffine.Point)
      (T' : (C • weighted_norm_bound_descent.baseChange L').toAffine.Point), 0 < e →
      (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
      C • weighted_norm_bound_descent.baseChange L' = weierstrass_curve_of_j_parameter j₀ t₀ →
      (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
      (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
        w'.valuation L' ((l • T').xRep 0 - weierstrass_coordinate_1 j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1 := by
  intro L' _ _ _ w' e t₀ C ε T' he wed_100 hC hε hT'
  have hf : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  obtain ⟨h2, h3⟩ := valuation_two_three_of_twelve w h12
  have hu : (C.u : L') ≠ 0 := C.u.ne_zero
  have hb2 : (C • weighted_norm_bound_descent.baseChange L').b₂ = 0 := by
    rw [hC]; unfold weierstrass_curve_of_j_parameter; split_ifs <;> simp [WeierstrassCurve.b₂]
  rw [variableChange_b₂] at hb2
  have hb2' : (weighted_norm_bound_descent.baseChange L').b₂ = algebraMap L L' weighted_norm_bound_descent.b₂ := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  have hr : 12 * C.r = - algebraMap L L' weighted_norm_bound_descent.b₂ := by
    have hu' : ((C.u⁻¹ : L'ˣ) : L') ^ 2 ≠ 0 := pow_ne_zero _ (C.u⁻¹).ne_zero
    have := (mul_eq_zero.mp hb2).resolve_left hu'
    rw [hb2'] at this
    linear_combination this
  have hlo_132 : T' ≠ 0 := by
    rintro rfl
    apply pol_110
    apply hf
    rw [← hT', map_zero, Affine.Point.xRep_zero, map_one]
    rfl
  set iterated_bound_of_le : (weighted_norm_bound_descent.baseChange L').toAffine.Point :=
    Affine.Point.map (W' := weighted_norm_bound_descent) (Algebra.ofId L L') (T : (weighted_norm_bound_descent.baseChange L).toAffine.Point) with h_mem_1944
  have h_ne_158 : ∀ P : (weighted_norm_bound_descent.baseChange L).toAffine.Point,
      Affine.Point.map (W' := weighted_norm_bound_descent) (Algebra.ofId L L') P = 0 → P = 0 := by
    intro P hP
    apply Affine.Point.map_injective (W' := weighted_norm_bound_descent) (Algebra.ofId L L')
    rw [hP, Affine.Point.map_zero]
  have h_ne_zero_581 : iterated_bound_of_le ≠ 0 := fun h => adj_101 (h_ne_158 _ h)
  have h_ne_zero_752 : ε T' ≠ 0 := by
    intro h; apply hlo_132; exact ε.injective (h.trans (map_zero ε).symm)
  have hxr : (ε T').xRep = iterated_bound_of_le.xRep := by
    apply x_rep_eq_of_apply_zero_eq h_ne_zero_752 h_ne_zero_581
    rw [hT', h_mem_1944, affine_point_map_base_change]
  have projection_intertwines_matrix := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  have h_loc_11370 : l • iterated_bound_of_le = Affine.Point.map (W' := weighted_norm_bound_descent) (Algebra.ofId L L')
      ((l • T : weighted_norm_bound_descent.toAffine.Point) : (weighted_norm_bound_descent.baseChange L).toAffine.Point) := by
    rw [h_mem_1944]
    exact (map_nsmul (Affine.Point.map (W' := weighted_norm_bound_descent) (Algebra.ofId L L')) l
      (T : (weighted_norm_bound_descent.baseChange L).toAffine.Point)).symm
  have h_le_70 : ε (l • T') = l • iterated_bound_of_le ∨ ε (l • T') = -(l • iterated_bound_of_le) := by
    rw [map_nsmul]
    rcases projection_intertwines_matrix with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h, smul_neg])
  have h_ne_zero_649 : l • iterated_bound_of_le ≠ 0 := by
    rw [h_loc_11370]; intro h; exact h_loc_4601 (h_ne_158 _ h)
  have h_ne_zero_1162 : l • T' ≠ 0 := by
    intro h
    rw [h, map_zero] at h_le_70
    rcases h_le_70 with h' | h'
    · exact h_ne_zero_649 h'.symm
    · exact h_ne_zero_649 (neg_eq_zero.mp h'.symm)
  have hxl : (ε (l • T')).xRep 0 = algebraMap L L' ((l • T).xRep 0) := by
    have : (ε (l • T')).xRep = (l • iterated_bound_of_le).xRep := by
      rcases h_le_70 with h | h
      · rw [h]
      · rw [h, Affine.Point.xRep_neg]
    rw [this, h_loc_11370, affine_point_map_base_change]
  have e1 := hε _ h_ne_zero_1162
  have e2 := hε _ hlo_132
  rw [hxl] at e1
  rw [hT'] at e2
  have hv' : ∀ x : L, w.valuation L x = 1 → w'.valuation L' (algebraMap L L' x) = 1 := by
    intro x hx; rw [wed_100, hx, one_pow]
  have abv_100 : w.valuation L 6 = 1 := by
    have : (6 : L) = 2 * 3 := by norm_num
    rw [this, map_mul, h2, h3, one_mul]
  have h_le_5589 : w'.valuation L' 6 = 1 := by
    have := hv' 6 abv_100; rwa [map_ofNat] at this
  have h_loc_13680 : w'.valuation L' 12 = 1 := by
    have := hv' 12 h12; rwa [map_ofNat] at this
  have h_loc_5603 : w'.valuation L' (C.u : L') ^ 12 = w.valuation L weighted_norm_bound_descent.Δ ^ e := by
    rcases h_mem_2233 with ⟨rfl, -, hc⟩ | ⟨rfl, -, hc⟩
    · have hlo_110 : (C • weighted_norm_bound_descent.baseChange L').c₄ = 1296 := by
        rw [hC]; unfold weierstrass_curve_of_j_parameter; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄]; norm_num
      rw [variableChange_c₄] at hlo_110
      have h_loc_1302 : (weighted_norm_bound_descent.baseChange L').c₄ = algebraMap L L' weighted_norm_bound_descent.c₄ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      rw [h_loc_1302] at hlo_110
      have key : algebraMap L L' weighted_norm_bound_descent.c₄ = 6 ^ 4 * (C.u : L') ^ 4 := by
        have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
        linear_combination (C.u : L') ^ 4 * hlo_110 - algebraMap L L' weighted_norm_bound_descent.c₄ *
          (((C.u⁻¹ : L'ˣ) : L') ^ 3 * (C.u : L') ^ 3 + ((C.u⁻¹ : L'ˣ) : L') ^ 2 * (C.u : L') ^ 2 +
            ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') + 1) * hinv
      have := congrArg (w'.valuation L') key
      rw [wed_100, map_mul, map_pow, map_pow, h_le_5589, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 3 e, pow_mul, this, ← pow_mul]
    · have h_loc_21023 : (C • weighted_norm_bound_descent.baseChange L').c₆ = 46656 := by
        rw [hC]; unfold weierstrass_curve_of_j_parameter; simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆]; norm_num
      rw [variableChange_c₆] at h_loc_21023
      have h_loc_10836 : (weighted_norm_bound_descent.baseChange L').c₆ = algebraMap L L' weighted_norm_bound_descent.c₆ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      rw [h_loc_10836] at h_loc_21023
      have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
      have key : algebraMap L L' weighted_norm_bound_descent.c₆ = 6 ^ 6 * (C.u : L') ^ 6 := by
        have h_ne_zero_575 : (((C.u⁻¹ : L'ˣ) : L') * (C.u : L')) ^ 6 = 1 := by rw [hinv, one_pow]
        linear_combination (C.u : L') ^ 6 * h_loc_21023 - algebraMap L L' weighted_norm_bound_descent.c₆ * h_ne_zero_575
      have := congrArg (w'.valuation L') key
      rw [wed_100, map_mul, map_pow, map_pow, h_le_5589, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 2 e, pow_mul, this, ← pow_mul]
  have h_loc_21134 : weierstrass_coordinate_1 j₀ (algebraMap L L' θ) (T'.xRep 0) = algebraMap L L' ρ * T'.xRep 0 := by
    rcases h_mem_2233 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [weierstrass_coordinate_1]
  rw [h_loc_21134]
  set q := (l • T').xRep 0 - algebraMap L L' ρ * T'.xRep 0 with h_arg_8980
  have hq : q * (12 * (C.u : L') ^ 2) = algebraMap L L'
      (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * weighted_norm_bound_descent.b₂) := by
    simp only [h_arg_8980, map_add, map_mul, map_sub, map_ofNat, map_one]
    linear_combination (-12) * e1 + 12 * algebraMap L L' ρ * e2 - (1 - algebraMap L L' ρ) * hr
  have h_le_85 := congrArg (w'.valuation L') hq
  rw [wed_100, map_mul, map_mul, map_pow, h_loc_13680, one_mul] at h_le_85
  have hlt : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * weighted_norm_bound_descent.b₂) ^ e <
      w'.valuation L' (C.u : L') ^ 2 := by
    apply lt_of_pow_lt_pow_left' 6
    rw [← pow_mul, mul_comm e 6, pow_mul, ← pow_mul _ 2 6, h_loc_5603]
    exact pow_lt_pow_left₀ int_109 zero_le he.ne'
  by_contra hcon
  have h1 : 1 ≤ w'.valuation L' q := not_lt.mp hcon
  have := le_mul_of_one_le_left' (a := w'.valuation L' (C.u : L') ^ 2) h1
  rw [h_le_85] at this
  exact absurd hlt (not_lt.mpr this)


end DedekindWeierstrass_1

end Corollaries_1
