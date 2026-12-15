import P.AdmissibleHeightIndexOfAdaptedBasis_M21329

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open NumberField Module w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness
open AbcStatement_1 (tower_1)

namespace vojta_conjecture_reduction

private theorem exceptional_mono_1 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem number_field_bound_mono_1 {e e' : ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℝ → ℝ} (h : uniform_error_condition e err)
    (he : ∀ g d, e g d ≤ e' g d) (hlo_101 : ∀ g d L, 1 ≤ d → 0 ≤ L → err g d L ≤ err' g d L) :
    uniform_error_condition e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (exceptional_mono_1 (he _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (hlo_101 _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem effective_vojta_of_bounds {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : effective_vojta_conjecture e err)
    (he : ∀ g j d, e g j d ≤ e' g j d) (hlo_101 : ∀ g j d L, 1 ≤ d → 0 ≤ L → err g j d L ≤ err' g j d L) :
    effective_vojta_conjecture e' err' := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (exceptional_mono_1 (he _ _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (hlo_101 _ _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem le_pow_of_le_sq (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le

private theorem two_pow_add_bound {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2 ^ x + 2 ^ y ≤ 2 ^ (x + y) := by
  have h1 : 2 ≤ 2 ^ x := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx
  have h2 : 2 ≤ 2 ^ y := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hy
  rw [pow_add]
  nlinarith

private theorem self_le_tower : ∀ (h x : ℕ), x ≤ tower_1 h x
  | 0, _ => le_rfl
  | h + 1, x => (self_le_tower h x).trans (le_pow_of_le_sq _)

private theorem tower_monotone : ∀ (h : ℕ) {x y : ℕ}, x ≤ y → tower_1 h x ≤ tower_1 h y
  | 0, _, _, hxy => hxy
  | h + 1, _, _, hxy => Nat.pow_le_pow_right (by norm_num) (tower_monotone h hxy)

private theorem add_tower_le_tower_add :
    ∀ (h : ℕ) {x y : ℕ}, 1 ≤ x → 1 ≤ y → tower_1 h x + tower_1 h y ≤ tower_1 h (x + y)
  | 0, _, _, _, _ => le_rfl
  | h + 1, x, y, hx, hy =>
    (two_pow_add_bound (hx.trans (self_le_tower h x)) (hy.trans (self_le_tower h y))).trans
      (Nat.pow_le_pow_right (by norm_num) (add_tower_le_tower_add h hx hy))

private theorem tower_mul_le (h : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    tower_1 (h + 1) x * tower_1 (h + 1) y ≤ tower_1 (h + 1) (x + y) := by
  change 2 ^ tower_1 h x * 2 ^ tower_1 h y ≤ 2 ^ tower_1 h (x + y)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (add_tower_le_tower_add h hx hy)

private theorem double_exp_succ (h x : ℕ) : tower_1 (h + 1) x = tower_1 h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (2 ^ ·) ih

private theorem tower_five_eq_tower_four_pow (x : ℕ) : tower_1 5 x = tower_1 4 (2 ^ x) := double_exp_succ 4 x

private theorem one_le_one_add_log_discr_1 (g k : ℕ) : 1 ≤ submodule_dimension_bound_of_span g k := by
  have : 0 < submodule_dimension_bound_of_span g k := by unfold submodule_dimension_bound_of_span; positivity
  omega

private theorem sum_sq_window_le {g b : ℕ} (h : g ≤ b) :
    10 ^ 4 * (b + 1) ^ 3 + submodule_dimension_bound_of_span g 5 + submodule_dimension_bound_of_span g 4 + 2 * b + 160 ≤ 2 * 10 ^ 15 * (b + 1) ^ 5 := by
  unfold submodule_dimension_bound_of_span
  have hq : 1000 * (g + 1) ≤ 1000 * (b + 1) := by omega
  have hb : b ≤ b + 1 := by omega
  have hp : 1 ≤ b + 1 := by omega
  generalize b + 1 = p at hq hb hp ⊢
  have h5 : (1000 * (g + 1)) ^ 5 ≤ 1000 ^ 5 * p ^ 5 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 5
  have h4 : (1000 * (g + 1)) ^ 4 ≤ 1000 ^ 4 * p ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 4
  have h_le_2079 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have h_le_2910 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have h_lt_190 : p ≤ p ^ 5 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 5 by norm_num)
  nlinarith

private theorem tower_sum_le_tower_three {z z' x y j n : ℕ} (hz : 1 ≤ z) (hz' : 1 ≤ z') (he : z + z' = Nat.log 2 (j + 1) * x + y)
    (h : x + y ≤ n) : tower_1 4 z + tower_1 4 z' ≤ tower_1 3 ((j + 2) ^ n) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 2 := (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  refine (add_tower_le_tower_add 4 hz hz').trans ?_
  rw [he, double_exp_succ 3]
  refine tower_monotone 3 (le_trans ?_ (Nat.pow_le_pow_right (by omega) h))
  rw [pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left (by omega) _)

private theorem scaled_tower_sum_le_tower_three {u c e y j : ℕ} (he : 1 ≤ e) (h : u + (c + 2) + e ≤ y) :
    tower_1 4 (2 ^ u * (2 ^ c + (Nat.log 2 (j + 1) + 1) + 1)) + tower_1 4 e ≤ tower_1 3 ((j + 2) ^ 2 ^ y) := by
  refine tower_sum_le_tower_three (x := 2 ^ u) (y := 2 ^ u * (2 ^ c + 2) + e) (Nat.one_le_iff_ne_zero.mpr (by positivity)) he
    (by ring) ?_
  have h1 : 2 ^ u + 2 ^ u * (2 ^ c + 2) ≤ 2 ^ (u + (c + 2)) := by
    have : 0 < 2 ^ c := by positivity
    rw [pow_add, pow_add]
    nlinarith [Nat.zero_le (2 ^ u), Nat.mul_le_mul_left (2 ^ u) this]
  calc _ ≤ 2 ^ (u + (c + 2)) + 2 ^ e := by
        have := le_pow_of_le_sq e
        omega
    _ ≤ 2 ^ (u + (c + 2) + e) := two_pow_add_bound (by omega) he
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h

private theorem vojta_index_step_bound (g j d : ℕ) :
    degree_growth_bound (g + d) (valuation_index_bound g j) + (d + 1) * tower_1 4 (submodule_dimension_bound_of_span g 4) ≤ vojta_index_bound (g + d) j := by
  have h4 := one_le_one_add_log_discr_1 g 4
  have hm : (d + 1) * tower_1 4 (submodule_dimension_bound_of_span g 4) ≤ tower_1 4 (d + 1 + submodule_dimension_bound_of_span g 4) :=
    (Nat.mul_le_mul_right _ (self_le_tower 4 (d + 1))).trans (tower_mul_le 3 (by omega) h4)
  have hs := sum_sq_window_le (show g ≤ g + d by omega)
  rw [degree_growth_bound, valuation_index_bound, vojta_index_bound]
  generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hs ⊢
  generalize 2 * 10 ^ 15 * (g + d + 1) ^ 5 = y at hs ⊢
  generalize submodule_dimension_bound_of_span g 5 = c at hs ⊢
  generalize submodule_dimension_bound_of_span g 4 = e at hs h4 hm ⊢
  exact (Nat.add_le_add_left hm _).trans (scaled_tower_sum_le_tower_three (by omega) (by omega))

private theorem vojta_index_le_uniform_bound {b j : ℕ} (h : j ≤ b) : vojta_index_bound b j ≤ vojta_parameter_bound b := by
  have hs : j + 2 + 2 * 10 ^ 15 * (b + 1) ^ 5 ≤ 10 ^ 16 * (b + 1) ^ 5 := by
    have : b + 1 ≤ (b + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    generalize (b + 1) ^ 5 = q at this ⊢
    omega
  rw [vojta_index_bound, vojta_parameter_bound]
  generalize 2 * 10 ^ 15 * (b + 1) ^ 5 = y at hs ⊢
  generalize 10 ^ 16 * (b + 1) ^ 5 = z at hs ⊢
  rw [tower_five_eq_tower_four_pow, double_exp_succ 3]
  refine tower_monotone 3 ((Nat.pow_le_pow_left (le_pow_of_le_sq _) _).trans ?_)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul_right _ (le_pow_of_le_sq _)).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hs

private theorem genus_tower_le_next (g : ℕ) : tower_1 3 (submodule_dimension_bound_of_span g 3) ≤ tower_1 4 (submodule_dimension_bound_of_span g 4) := by
  have h : submodule_dimension_bound_of_span g 3 ≤ submodule_dimension_bound_of_span g 4 := by
    unfold submodule_dimension_bound_of_span
    exact Nat.pow_le_pow_right (by positivity) (by norm_num)
  exact (tower_monotone 3 h).trans (le_pow_of_le_sq _)

private theorem add_bounds_with_real_shift {A B C E d : ℕ} (hB : B ≤ C) (h : A + (d + 1) * C ≤ E) :
    A + B ≤ E ∧ ∀ L : ℝ, L + A + ((d * C : ℕ) : ℝ) ≤ L + E := by
  rw [add_mul, one_mul] at h
  refine ⟨by omega, fun L => ?_⟩
  have h' : ((A + d * C : ℕ) : ℝ) ≤ (E : ℝ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_add] at h'
  linarith

end vojta_conjecture_reduction

open vojta_conjecture_reduction in
theorem number_field_log_theorem : vojta_conjecture_reduction := by
  intro hAD h_loc_10976 hBC
  have h : effective_vojta_with_index_bound :=
    effective_vojta_of_bounds (hAD (fun n β d => degree_growth_bound (n + d) β) (fun n β d L => L + degree_growth_bound (n + d) β) h_loc_10976)
      (fun g j d => (add_bounds_with_real_shift (genus_tower_le_next g) (vojta_index_step_bound g j d)).1)
      fun g j d L _ _ => (add_bounds_with_real_shift (genus_tower_le_next g) (vojta_index_step_bound g j d)).2 L
  refine ⟨h, number_field_bound_mono_1 h.vojta_bounds_diagonal (fun g d => ?_) fun g d _ _ _ =>
    add_le_add le_rfl (Nat.cast_le.2 (vojta_index_le_uniform_bound (Nat.le_add_right g d))), hBC⟩
  rw [faltings_coset_bound]
  exact vojta_index_le_uniform_bound (Nat.le_add_right g d)

end w_arith.V.number_field_polynomial_2
