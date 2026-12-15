module
public import P.CommonFormallyEtaleHypersurfaceChart_M18985

@[expose] public section

noncomputable section
namespace w_arith.V.ArithmeticReduction
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

namespace AdmissiblePolynomialFamily
variable {γ Φ B : Type} {s : ℕ} {F : Type} [Field F]

theorem log_weighted_ratio (𝓜 : ProjectiveImageCriterion γ s Φ B) (κ : AdmissiblePolynomialFamily Φ B s) (l D : ℕ) (w : AbsoluteValue F ℝ) (v : Φ → F)
    (u : Bool → Fˣ) (wed_100 : ∀ g, v g * v (𝓜.inv g) = 1) :
    Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) = l * Real.log (w (v (𝓜.normalized_coordinate_ratio κ.frame))) + D * Real.log (w (v κ.top)) +
      κ.N * -Real.log (w (u κ.side : F)) := by
  have eva_108 : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using wed_100 g
  have ha : 0 < w (v (𝓜.normalized_coordinate_ratio κ.frame)) := w.pos_iff.2 (eva_108 _)
  have hb : 0 < w (v κ.top) := w.pos_iff.2 (eva_108 _)
  have hc : 0 < w (u κ.side : F) := w.pos_iff.2 (Units.ne_zero _)
  simp only [local_exponent_sum_sub_correction, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀]
  rw [Real.log_mul (mul_pos (pow_pos ha _) (pow_pos hb _)).ne' (pow_pos (inv_pos.2 hc) _).ne',
    Real.log_mul (pow_pos ha _).ne' (pow_pos hb _).ne', Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv]

theorem projective_frame_bound (𝓜 : ProjectiveImageCriterion γ s Φ B) (κ : AdmissiblePolynomialFamily Φ B s) (w : AbsoluteValue F ℝ) (v : Φ → F)
    (u : Bool → Fˣ) (wed_100 : ∀ g, v g * v (𝓜.inv g) = 1) (hf : ∀ g, w (v g) ≤ w (v κ.top))
    (hu : w (u κ.side : F) ≤ 1)
    (h₁ : ∀ i, w (v (𝓜.fr κ.frame i)) * w (u κ.side : F) ^ (-κ.e i) ≤ 1)
    (h₂ : ∀ i, w (u κ.side : F) ^ (κ.e i + κ.ε) ≤ w (v (𝓜.fr κ.frame i))) :
    ∀ i, w (κ.tower_1 𝓜 v u i) ≤ 1 := by
  have eva_108 : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using wed_100 g
  have hpos : ∀ g, 0 < w (v g) := fun g => w.pos_iff.2 (eva_108 g)
  have hinv : ∀ g, w (v (𝓜.inv g)) = (w (v g))⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, wed_100 g, map_one])
  have hf1 : 1 ≤ w (v κ.top) := by
    have h := hf (𝓜.inv κ.top)
    rw [hinv] at h
    have := mul_inv_cancel₀ (hpos κ.top).ne'
    by_contra hlt
    push_neg at hlt
    nlinarith [hpos κ.top]
  rintro ((_ | g) | (_ | i) | i)
  · simp only [tower_1, Sum.elim_inl, Option.elim, one_mul, hinv]
    exact inv_le_one_of_one_le₀ hf1
  · simp only [tower_1, Sum.elim_inl, Option.elim, map_mul, hinv]
    rw [← div_eq_mul_inv, div_le_one (hpos _)]
    exact hf g
  · simpa only [tower_1, Sum.elim_inr, Sum.elim_inl, Option.elim] using hu
  · simp only [tower_1, Sum.elim_inr, Sum.elim_inl, Option.elim, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀]
    exact h₁ i
  · simp only [tower_1, Sum.elim_inr, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hinv]
    rw [inv_mul_eq_div, div_le_one (hpos _)]
    exact h₂ i

end AdmissiblePolynomialFamily

theorem absolute_value_log_bound_1 : absolute_value_condition_44 := by
  intro γ Φ B s 𝓜 l D c W A F _ w v u β f j wed_100 hf hu
  have eva_108 : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using wed_100 g
  have hpos : ∀ g, 0 < w (v g) := fun g => w.pos_iff.2 (eva_108 g)
  have hinv : ∀ g, w (v (𝓜.inv g)) = (w (v g))⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, wed_100 g, map_one])
  have hf1 : 1 ≤ w (v f) := by
    have h := hf (𝓜.inv f)
    rw [hinv] at h
    have := mul_inv_cancel₀ (hpos f).ne'
    by_contra hlt
    push_neg at hlt
    nlinarith [hpos f]
  have h_lt_325 : 0 ≤ Real.log (w (v f)) := Real.log_nonneg hf1
  have habs : ∀ g, |Real.log (w (v g))| ≤ Real.log (w (v f)) := fun g => by
    refine abs_le.2 ⟨?_, Real.log_le_log (hpos g) (hf g)⟩
    have h := Real.log_le_log (hpos _) (hf (𝓜.inv g))
    rw [hinv, Real.log_inv] at h
    linarith
  have hρ : 0 < w (u j : F) := w.pos_iff.2 (Units.ne_zero _)
  have valuation_group_unit : (∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : AdmissiblePolynomialFamily Φ B s, κ.BoundedAdjointLattice l c W A ∧
      (∀ i, w (κ.tower_1 𝓜 v u i) ≤ 1) ∧
      Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) = l * Real.log (w (v (𝓜.normalized_coordinate_ratio β))) + D * Real.log (w (v f)) := by
    intro hξ
    refine ⟨⟨β, f, j, 0, 0, 0⟩, ⟨fun i => by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩,
      AdmissiblePolynomialFamily.projective_frame_bound 𝓜 _ w v u wed_100 hf hu (fun i => by simp [hξ]) (fun i => by simp [hξ]), ?_⟩
    rw [AdmissiblePolynomialFamily.log_weighted_ratio 𝓜 _ l D w v u wed_100]
    simp
  refine ⟨fun h_le_5827 hA => ?_, valuation_group_unit, fun h_le_5827 hA he => ?_⟩
  ·
    have h_le_6593 : 0 < -Real.log (w (u j : F)) := neg_pos.2 (Real.log_neg hρ h_le_5827)
    set lam := -Real.log (w (u j : F))
    let e : Fin s → ℤ := fun i => ⌊-Real.log (w (v (𝓜.fr β i))) / lam⌋
    refine ⟨⟨β, f, j, e, 1, W⟩, ⟨fun i => ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩,
      AdmissiblePolynomialFamily.projective_frame_bound 𝓜 _ w v u wed_100 hf hu (fun i => ?_) (fun i => ?_), ?_⟩
    · have hx := habs (𝓜.fr β i)
      have hlo : -(A : ℤ) ≤ e i := by
        refine Int.le_floor.2 ?_
        rw [le_div_iff₀ h_le_6593]
        push_cast
        have := abs_le.1 hx
        linarith
      have hhi : e i ≤ A := by
        have h1 : (e i : ℝ) ≤ A := by
          refine (Int.floor_le _).trans ?_
          rw [div_le_iff₀ h_le_6593]
          have := abs_le.1 hx
          linarith
        exact_mod_cast h1
      show (e i).natAbs ≤ A
      omega
    · show w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) ≤ 1
      have h1 := (le_div_iff₀ h_le_6593).1 (Int.floor_le (-Real.log (w (v (𝓜.fr β i))) / lam))
      have hp : 0 < w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) := mul_pos (hpos _) (zpow_pos hρ _)
      rw [← Real.log_nonpos_iff hp.le, Real.log_mul (hpos _).ne' (zpow_pos hρ _).ne', Real.log_zpow]
      push_cast
      linarith
    · show w (u j : F) ^ (e i + 1) ≤ w (v (𝓜.fr β i))
      have h1 := (div_lt_iff₀ h_le_6593).1 (Int.lt_floor_add_one (-Real.log (w (v (𝓜.fr β i))) / lam))
      rw [← Real.log_le_log_iff (zpow_pos hρ _) (hpos _), Real.log_zpow]
      push_cast
      linarith
    · rw [AdmissiblePolynomialFamily.log_weighted_ratio 𝓜 _ l D w v u wed_100]
  ·
    have h_le_6593 : 0 < -Real.log (w (u j : F)) := neg_pos.2 (Real.log_neg hρ h_le_5827)
    choose e he using he
    by_cases h0 : e = 0
    · obtain ⟨κ, hadm, h_le_893, h_loc_4271⟩ := valuation_group_unit fun i => by rw [he, h0, Pi.zero_apply, zpow_zero]
      refine ⟨κ, hadm, h_le_893, ?_⟩
      rw [h_loc_4271]
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) h_le_6593.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (c + s)) h_lt_325
      push_cast at this ⊢
      nlinarith
    have five_dimensional_bracket : ∀ i, ((e i).natAbs : ℝ) * -Real.log (w (u j : F)) ≤ Real.log (w (v f)) := fun i => by
      have h := habs (𝓜.fr β i)
      rw [he, Real.log_zpow, abs_mul, abs_of_neg (Real.log_neg hρ h_le_5827)] at h
      rw [Nat.cast_natAbs]
      simpa using h
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 h0
    have h_loc_14055 : -Real.log (w (u j : F)) ≤ Real.log (w (v f)) := by
      have h1 : (1 : ℝ) ≤ (e i₀).natAbs := by exact_mod_cast Int.natAbs_pos.2 hi₀
      exact (le_mul_of_one_le_left h_le_6593.le h1).trans (five_dimensional_bracket i₀)
    refine ⟨⟨β, f, j, e, 0, min (l + c + ∑ i, (e i).natAbs) W⟩, ⟨fun i => ?_, Or.inr (Or.inl ⟨h0, rfl, rfl⟩)⟩,
      AdmissiblePolynomialFamily.projective_frame_bound 𝓜 _ w v u wed_100 hf hu (fun i => ?_) (fun i => ?_), ?_⟩
    · have h1 : ((e i).natAbs : ℝ) * -Real.log (w (u j : F)) ≤ A * -Real.log (w (u j : F)) := (five_dimensional_bracket i).trans hA
      exact_mod_cast le_of_mul_le_mul_right h1 h_le_6593
    · show w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) ≤ 1
      rw [he, ← zpow_add₀ hρ.ne', add_neg_cancel, zpow_zero]
    · show w (u j : F) ^ (e i + 0) ≤ w (v (𝓜.fr β i))
      rw [he, add_zero]
    · rw [AdmissiblePolynomialFamily.log_weighted_ratio 𝓜 _ l D w v u wed_100]
      show l * Real.log (w (v (𝓜.normalized_coordinate_ratio β))) + D * Real.log (w (v f)) +
          ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) * -Real.log (w (u j : F)) ≤ _
      have hN : ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) ≤ l + c + ∑ i, ((e i).natAbs : ℝ) := by
        exact_mod_cast min_le_left _ _
      have hsum : (∑ i, ((e i).natAbs : ℝ)) * -Real.log (w (u j : F)) ≤ s * Real.log (w (v f)) := by
        rw [Finset.sum_mul]
        calc ∑ i, ((e i).natAbs : ℝ) * -Real.log (w (u j : F)) ≤ ∑ _i : Fin s, Real.log (w (v f)) :=
              Finset.sum_le_sum fun i _ => five_dimensional_bracket i
          _ = s * Real.log (w (v f)) := by simp
      have h1 := mul_le_mul_of_nonneg_right hN h_le_6593.le
      have h2 := mul_le_mul_of_nonneg_left h_loc_14055 (Nat.cast_nonneg (α := ℝ) c)
      have key : ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) * -Real.log (w (u j : F)) ≤
          l * -Real.log (w (u j : F)) + c * Real.log (w (v f)) + s * Real.log (w (v f)) := by
        linarith
      push_cast at key ⊢
      linarith

end w_arith.V.ArithmeticReduction
