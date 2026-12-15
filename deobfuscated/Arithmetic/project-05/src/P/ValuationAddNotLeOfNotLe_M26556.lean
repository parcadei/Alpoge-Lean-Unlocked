module
public import P.Bounded_M84184

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core

variable {L : Type} [Field L] [NumberField L]

theorem x_loc_7.valuation_add_not_le_of_not_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) {x y : L} {s : Γ} (hx : v x ≤ s) (hy : ¬ v y ≤ s) : ¬ v (x + y) ≤ s := by
  intro h
  apply hy
  have hxy : x + y - x = y := by ring
  calc v y = v (x + y - x) := by rw [hxy]
    _ ≤ max (v (x + y)) (v x) := v.map_sub _ _
    _ ≤ s := max_le h hx

theorem mul_le_mul_left_of_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (a : Γ) {b c : Γ}
    (h : b ≤ c) : a * b ≤ a * c := by
  gcongr

theorem domain_vector_nat_iff (w : IntegralFieldRealization L) (q n : ℕ) (y : L) :
    domain_vector_condition w q (n : ℤ) y ↔ w.valuation L y ≤ w.valuation L (q : L) ^ n := by
  unfold domain_vector_condition
  rw [zpow_natCast, map_pow]

theorem truncated_geometric_transform : admissible_sequence_family := by
  intro L _ _ G _ w q C r f g₀ C₀ hq hint hC
  set v := w.valuation L
  set t := v (q : L) with ht
  have exc_101 : t ≠ 0 := by
    rw [ht, Valuation.ne_zero_iff]
    exact Nat.cast_ne_zero.mpr hq.1.ne_zero
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    simpa using h
  have h0 : ∀ j g, v (f j g) ≤ 1 := fun j g => by
    have h := hint j g
    unfold domain_vector_condition at h
    simpa using h
  have hC' : ∀ j, ∃ g, ¬ v (f j g) ≤ t ^ C := fun j => by
    obtain ⟨g, hg⟩ := hC j
    exact ⟨g, fun h => hg ((domain_vector_nat_iff w q C _).mpr h)⟩
  have com_102 : ∀ j h (n : ℕ) (g : G), f j (g₀ + q ^ C₀ • (h + q ^ n • g)) =
      f j (g₀ + q ^ C₀ • h) + (q : L) ^ (C₀ + n) * f j g := by
    intro j h n g
    rw [smul_add, smul_smul, ← pow_add, ← add_assoc, map_add, map_nsmul, nsmul_eq_mul]
    push_cast
    ring
  have step : ∀ m, m ≤ r → ∃ h : G, ∀ j : Fin r, j.val < m →
      ¬ v (f j (g₀ + q ^ C₀ • h)) ≤ t ^ (C₀ + m * C) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨h, hh⟩ := ih (Nat.le_of_succ_le hm)
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : C₀ + (m + 1) * C = C₀ + m * C + C := by ring
      have hmono : t ^ (C₀ + (m + 1) * C) ≤ t ^ (C₀ + m * C) :=
        pow_le_pow_right_of_le_one' mem_base_of_mem_dvr_localizations (by rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]; exact Nat.le_add_right _ _)
      let wei_130 : Fin r := ⟨m, hm⟩
      by_cases hme_108 : v (f wei_130 (g₀ + q ^ C₀ • h)) ≤ t ^ (C₀ + (m + 1) * C)
      · obtain ⟨g, hg⟩ := hC' wei_130
        refine ⟨h + q ^ (m * C) • g, fun j hj => ?_⟩
        rw [com_102]
        have h_loc_5629 : v ((q : L) ^ (C₀ + m * C) * f j g) = t ^ (C₀ + m * C) * v (f j g) := by
          rw [map_mul, map_pow]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · intro hle
          have h_loc_18716 : v ((q : L) ^ (C₀ + m * C) * f j g) ≤ t ^ (C₀ + m * C) := by
            rw [h_loc_5629]
            calc t ^ (C₀ + m * C) * v (f j g) ≤ t ^ (C₀ + m * C) * 1 := 
                mul_le_mul_left_of_le _ (h0 j g)
              _ = t ^ (C₀ + m * C) := mul_one _
          have h1 := x_loc_7.valuation_add_not_le_of_not_le v h_loc_18716 (hh j hlt)
          rw [add_comm] at h1
          exact h1 (hle.trans hmono)
        · have hj' : j = wei_130 := Fin.ext heq
          subst hj'
          have h_loc_15676 : ¬ v ((q : L) ^ (C₀ + m * C) * f wei_130 g) ≤ t ^ (C₀ + (m + 1) * C) := by
            rw [h_loc_5629, parabolic_lie_automorphism_exp_of_nilpotent_ad, pow_add t (C₀ + m * C) C]
            intro hle
            apply hg
            have hinv : (t ^ (C₀ + m * C))⁻¹ * t ^ (C₀ + m * C) = 1 :=
              inv_mul_cancel₀ (pow_ne_zero _ exc_101)
            calc v (f wei_130 g) = (t ^ (C₀ + m * C))⁻¹ * (t ^ (C₀ + m * C) * v (f wei_130 g)) := by
                  rw [← mul_assoc, hinv, one_mul]
              _ ≤ (t ^ (C₀ + m * C))⁻¹ * (t ^ (C₀ + m * C) * t ^ C) := 
                  mul_le_mul_left_of_le _ hle
              _ = t ^ C := by rw [← mul_assoc, hinv, one_mul]
          exact x_loc_7.valuation_add_not_le_of_not_le v hme_108 h_loc_15676
      · refine ⟨h, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact fun hle => hh j hlt (hle.trans hmono)
        · have hj' : j = wei_130 := Fin.ext heq
          subst hj'
          exact hme_108
  obtain ⟨h, hh⟩ := step r le_rfl
  refine ⟨h, fun j => ?_⟩
  have hcast : ((C₀ : ℤ) + (r : ℤ) * (C : ℤ)) = ((C₀ + r * C : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, domain_vector_nat_iff]
  exact hh j j.isLt

end w_arith.exists_symplectic_action_with_shift.Loc
