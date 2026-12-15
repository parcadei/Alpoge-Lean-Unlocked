import P.ModelLiftingPrinciples_M62208

section

noncomputable section

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.field_tower_constant_bound
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial NumberField _root_.AbcStatement_1 w_arith.V.EffectiveForm_1
open Fintype (card)

theorem lt_two_pow_1 (x : ℕ) : x < 2 ^ x := by
  induction x with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem two_pow_add_one_le {a : ℕ} (ha : 1 ≤ a) : 2 ^ a + 1 ≤ 2 ^ (81 * a ^ 3) := by
  have h3 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
  have hp := Nat.two_pow_pos a
  calc 2 ^ a + 1 ≤ 2 ^ (a + 1) := by rw [pow_succ]; omega
    _ ≤ 2 ^ (81 * a ^ 3) := Nat.pow_le_pow_right (by norm_num)
        (by generalize a ^ 3 = b at h3 ⊢; omega)

theorem height_factor_pow_le_two_pow_index {a c : ℕ} (ha : 1 ≤ a) (hc : c ≤ tower_1 2 a) :
    (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤ 2 ^ polynomial_height_index (243 * a ^ 3 + 2) := by
  have hT : tower_1 2 a = 2 ^ 2 ^ a := rfl
  have hP : polynomial_height_index (243 * a ^ 3 + 2) = 2 ^ 2 ^ 2 ^ (100 * (243 * a ^ 3 + 2 + 1) ^ 2) := rfl
  rw [hP]
  rw [hT] at hc
  have h_loc_2332 := lt_two_pow_1 a
  have hc1 : c + 1 ≤ 2 ^ (2 ^ a + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos (2 ^ a); generalize 2 ^ 2 ^ a = W at hc this ⊢; omega
  have analytic_germ_condition_holds : 81 * a ^ 3 + 1 ≤ 2 ^ (3 * a + 7) := by
    have h : a ^ 3 ≤ 2 ^ (3 * a) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h_loc_2332.le 3
    have h7 : 2 ^ (3 * a + 7) = 2 ^ (3 * a) * 128 := by rw [pow_add]; norm_num
    rw [h7]; have := Nat.two_pow_pos (3 * a)
    generalize a ^ 3 = Z at h ⊢; generalize 2 ^ (3 * a) = W at h this ⊢; omega
  have hbase : 9 * (c + 1) * (81 * a ^ 3 + 1) ≤ 2 ^ 2 ^ (a + 4) := by
    calc 9 * (c + 1) * (81 * a ^ 3 + 1) ≤ 2 ^ 4 * 2 ^ (2 ^ a + 1) * 2 ^ (3 * a + 7) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hc1) analytic_germ_condition_holds
      _ = 2 ^ (4 + (2 ^ a + 1) + (3 * a + 7)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ 2 ^ (a + 4) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h_lt_382 : 2 ^ (a + 4) = 2 ^ a * 16 := by rw [pow_add]; norm_num
        rw [h_lt_382]; generalize 2 ^ a = X at h_loc_2332 ⊢; omega
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 2 ^ (a + 4) * (8 * a ^ 2) ≤ 2 ^ (3 * a + 7) := by
    have h2 : a ^ 2 ≤ 2 ^ (2 * a) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h_loc_2332.le 2
    calc 2 ^ (a + 4) * (8 * a ^ 2) ≤ 2 ^ (a + 4) * (2 ^ 3 * 2 ^ (2 * a)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by norm_num) h2)
      _ = 2 ^ (3 * a + 7) := by rw [← pow_add, ← pow_add, show a + 4 + (3 + 2 * a) =
                                  3 * a + 7 by omega]
  generalize hN : 100 * (243 * a ^ 3 + 2 + 1) ^ 2 = N
  have haN : 3 * a + 7 ≤ N := by
    have h1 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
    have h2 : 243 * a ^ 3 + 2 + 1 ≤ (243 * a ^ 3 + 2 + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    rw [← hN]; generalize (243 * a ^ 3 + 2 + 1) ^ 2 = Y at h2 ⊢; generalize a ^ 3 =
        Z at h1 h2; omega
  have hN1 := lt_two_pow_1 N
  have h_le_2509 : 3 * a + 7 ≤ 2 ^ 2 ^ N :=
    haN.trans (hN1.le.trans (Nat.pow_le_pow_right (by norm_num) hN1.le))
  calc (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤ (2 ^ 2 ^ (a + 4)) ^ (8 * a ^ 2) :=
        Nat.pow_le_pow_left hbase _
    _ = 2 ^ (2 ^ (a + 4) * (8 * a ^ 2)) := (pow_mul 2 _ _).symm
    _ ≤ 2 ^ 2 ^ (3 * a + 7) := Nat.pow_le_pow_right (by norm_num) parabolic_lie_automorphism_exp_of_nilpotent_ad
    _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ N := Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) h_le_2509)

theorem log_height_int_le_of_abs_le {n : ℤ} {L : ℝ} (hL : 0 ≤ L) (hn : |(n : ℝ)| ≤ Real.exp L) :
    Height.logHeight₁ (n : ℚ) ≤ L := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_natAbs,
    Int.cast_abs, Nat.cast_one]
  calc Real.log (max |(n : ℝ)| 1) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (lt_max_of_lt_right one_pos) (max_le hn (Real.one_le_exp hL))
    _ = L := Real.log_exp L

theorem scaled_exp_neg_le_one {c₁ A ρ u J a : ℝ} (hc : 1 ≤ c₁) (hA : 1 ≤ A) (hρ : ρ ≤ 2 * Real.exp u)
    (hB : 9 * c₁ * A ≤ Real.exp u) (blo_104 : J / (4 * a ^ 2) = 2 * u) :
    4 * c₁ * (A * ρ) * Real.exp (-(J / (4 * a ^ 2))) ≤ 1 := by
  rw [blo_104]
  have hw : Real.exp (-(2 * u)) * (Real.exp u * Real.exp u) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show -(2 * u) + (u + u) = 0 by ring, Real.exp_zero]
  have hw0 := (Real.exp_pos (-(2 * u))).le
  have h_loc_1940 := (Real.exp_pos u).le
  have h_loc_24499 : 0 ≤ c₁ * A := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (mul_nonneg h_loc_24499 hw0),
    mul_nonneg (sub_nonneg.2 hB) (mul_nonneg h_loc_1940 hw0), mul_nonneg (mul_nonneg h_loc_24499 h_loc_1940) hw0]

theorem four_mul_radius_le_exp_half {c₁ A ρ u J a : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c₁) (hA : 1 ≤ A)
    (hρ : ρ ≤ 2 * Real.exp u)
    (hB : 9 * c₁ * A ≤ Real.exp u) (h_loc_3793 : J = 8 * a ^ 2 * u) (hu : 0 < u) : 4 * (A * ρ) ≤
        Real.exp (J / 2) := by
  have h_loc_1940 := (Real.exp_pos u).le
  have h_loc_102 : 9 * A ≤ Real.exp u := le_trans (by nlinarith) hB
  have hsq : Real.exp u * Real.exp u ≤ Real.exp (J / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp, h_loc_3793]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) hu.le,
        mul_nonneg (mul_nonneg (sub_nonneg.2 ha) hu.le) (by linarith : (0 : ℝ) ≤ a)]
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (by linarith : (0 : ℝ) ≤ A),
      mul_nonneg (sub_nonneg.2 h_loc_102) h_loc_1940,
    mul_nonneg h_loc_1940 h_loc_1940]

theorem radius_exp_estimate {a f : ℕ} {c₁ A ρ M J u : ℝ} (ha : 1 ≤ a) (hf : f ≤ a) (hc : 1 ≤ c₁)
    (hA : 1 ≤ A)
    (first_period_eq : 0 ≤ M) (hM : M ≤ Real.exp J) (h_loc_3793 : J = 8 * (a : ℝ) ^ 2 * u) (hu : 0 < u)
    (hρ : Real.exp u ≤ ρ)
    (hB : 9 * c₁ * A ≤ Real.exp u) :
    (8 * c₁ * (A * ρ) + 1) ^ f * (4 * (A * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ (40 * a ^ 2) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have number_field_polynomial_4 : 1 ≤ Real.exp u := Real.one_le_exp hu.le
  have h_le_5827 : 1 ≤ ρ := number_field_polynomial_4.trans hρ
  have h_le_5217 : 1 ≤ A * ρ := by nlinarith
  have hb1 : 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have h1 : 8 * c₁ * (A * ρ) + 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have h2 : 4 * (A * ρ) + 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have ten_101 : (8 * c₁ * (A * ρ) + 1) ^ f ≤ (9 * c₁ * A * ρ) ^ a :=
    (pow_le_pow_left₀ (by nlinarith) h1 f).trans (pow_le_pow_right₀ hb1 hf)
  have hlo_102 : Real.exp u ^ (a + 1) * Real.exp (3 * J) < Real.exp u ^ (38 * a ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_exp]
    push_cast
    rw [h_loc_3793]
    nlinarith [mul_nonneg (sub_nonneg.2 ha') hu.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 ha') hu.le) (by linarith : (0 : ℝ) ≤ a)]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (a + 1) + 38 * a ^ 2 ≤ 40 * a ^ 2 := by nlinarith
  have h_loc_17904 : (0 : ℝ) < ρ ^ (a + 1) := pow_pos (by linarith) _
  have h0 : 0 ≤ (9 * c₁ * A * ρ) ^ a := pow_nonneg (by linarith) _
  calc (8 * c₁ * (A * ρ) + 1) ^ f * (4 * (A * ρ) + 1) * M * Real.exp (2 * J)
      ≤ (9 * c₁ * A * ρ) ^ a * (9 * c₁ * A * ρ) * Real.exp J * Real.exp (2 * J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul ten_101 h2 (by linarith) h0) hM first_period_eq
          (mul_nonneg h0 (by linarith))) (Real.exp_pos _).le
    _ = (9 * c₁ * A) ^ (a + 1) * ρ ^ (a + 1) * Real.exp (3 * J) := by
        rw [show (3 : ℝ) * J = J + 2 * J by ring, Real.exp_add]; ring
    _ ≤ Real.exp u ^ (a + 1) * ρ ^ (a + 1) * Real.exp (3 * J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by nlinarith) hB _) h_loc_17904.le)
          (Real.exp_pos _).le
    _ = ρ ^ (a + 1) * (Real.exp u ^ (a + 1) * Real.exp (3 * J)) := by ring
    _ < ρ ^ (a + 1) * Real.exp u ^ (38 * a ^ 2) := mul_lt_mul_of_pos_left hlo_102 h_loc_17904
    _ ≤ ρ ^ (a + 1) * ρ ^ (38 * a ^ 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hρ _) h_loc_17904.le
    _ = ρ ^ ((a + 1) + 38 * a ^ 2) := (pow_add _ _ _).symm
    _ ≤ ρ ^ (40 * a ^ 2) := pow_le_pow_right₀ h_le_5827 parabolic_lie_automorphism_exp_of_nilpotent_ad

theorem indexed_polynomial_bounded (hL : bombieri_lang_height_conjecture_1) {k g g' : ℕ} {σ Φ : Type}
    {ξ : Φ → MvPolynomial σ ℤ}
    (hξ : ∀ i, Bounded_1 g (ξ i)) (hg : g + 1 ≤ g') (p : Option (Fin k) × Φ ⊕ Fin k × Φ) :
    Bounded_1 g' (lift_polynomial_family_1 k ξ p) := by
  have mono : ∀ {h : ℕ} {P : MvPolynomial (Option (Fin k) × σ) ℤ}, h ≤ g' → Bounded_1 h P →
      Bounded_1 g' P :=
    fun hh hP => (hL _ σ _ _ _ 0).1 hh hP
  have exists_polynomial_lift_with_support : ∀ (q : Option (Fin k)) (P : MvPolynomial σ ℤ), Bounded_1 g P →
      Bounded_1 g (rename (Prod.mk q) P) :=
    fun q P hP => (hL σ (Option (Fin k) × σ) g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP _
  rcases p with p | p
  · exact mono (by omega) (exists_polynomial_lift_with_support _ _ (hξ p.2))
  · show Bounded_1 g' (rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2))
    rw [sub_eq_add_neg]
    have hneg := (hL (Option (Fin k) × σ) σ g 0 (rename (Prod.mk none) (ξ p.2)) 0).2.2.2.2.1
        (exists_polynomial_lift_with_support _ _ (hξ p.2))
    exact mono hg ((hL (Option (Fin k) × σ) σ g 0 _ _).2.2.2.2.2.1 (exists_polynomial_lift_with_support _ _ (hξ p.2)) hneg)

theorem degree_sum_le_cubic {a s f : ℕ} (h : s + f ≤ a) :
    (40 * a ^ 2 + 1) * s + ((40 * a ^ 2 + 1) * f + 40 * a ^ 2 * f) ≤ 81 * a ^ 3 := by
  have h3 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
  have spe_100 : (80 * a ^ 2 + 1) * a = 80 * a ^ 3 + a := by ring
  calc (40 * a ^ 2 + 1) * s + ((40 * a ^ 2 + 1) * f + 40 * a ^ 2 * f) ≤
        (80 * a ^ 2 + 1) * (s + f) := by
        nlinarith [Nat.zero_le (a ^ 2 * s)]
    _ ≤ (80 * a ^ 2 + 1) * a := Nat.mul_le_mul_left _ h
    _ ≤ 81 * a ^ 3 := by rw [spe_100]; linarith

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.field_tower_constant_bound

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial NumberField _root_.AbcStatement_1 w_arith.V.EffectiveForm_1
  CountingFieldsBounds_1.Tow_100.field_tower_constant_bound
open Fintype (card)

theorem field_tower_constant_bound_1 : field_tower_constant_bound := by
  intro hL h_loc_4065 h_loc_10562 a c M m σ Φ _ _ ξ i J e hcard hξ hc hM h_loc_9014 blo_104 he h_loc_7943 h_loc_19040
  have ha : 1 ≤ a := by
    have : 0 < card σ := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h_loc_13168 : (9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1)) ^ (8 * a ^ 2) ≤ J := by
    have h1 : (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤
        (m + 2) ^ polynomial_height_index (243 * a ^ 3 + 2) :=
      (field_tower_constant_bound.height_factor_pow_le_two_pow_index ha hc).trans (Nat.pow_le_pow_left (by omega) _)
    have h2 : (((9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) : ℕ) : ℝ) ≤ J :=
        (Nat.cast_le.mpr h1).trans blo_104
    exact_mod_cast h2
  have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hA1 : (1 : ℝ) ≤ 81 * (a : ℝ) ^ 3 + 1 := by
    linarith [pow_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) 3]
  have hb1 : (1 : ℝ) ≤ 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) := by nlinarith
  have polynomial_differentiation : 0 < a ^ 2 := pow_pos (by omega) 2
  have hn : 8 * a ^ 2 ≠ 0 := by omega
  have hJB : 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) ≤ J := (le_self_pow₀ hb1 hn).trans h_loc_13168
  have h_loc_16021 : 0 < J := by linarith
  have ha0 : (a : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < a).ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = J / (8 * (a : ℝ) ^ 2) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact div_pos h_loc_16021 (by positivity)
  have h_loc_3793 : J = 8 * (a : ℝ) ^ 2 * u := by rw [hu]; field_simp
  have h_ne_zero_1238 : 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) ≤ Real.exp u := by
    refine (pow_le_pow_iff_left₀ (by linarith) (Real.exp_pos u).le hn).mp ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [← h_loc_3793]
    linarith [Real.add_one_le_exp J]
  have differential_compatibility_5 : J / (4 * (a : ℝ) ^ 2) = 2 * u := by rw [hu]; field_simp; ring
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = ⌈Real.exp u⌉₊ := ⟨_, rfl⟩
  have h_le_5827 : Real.exp u ≤ ρ := hρ ▸ Nat.le_ceil _
  have h_le_2977 : (ρ : ℝ) ≤ 2 * Real.exp u := by
    have := Nat.ceil_lt_add_one (Real.exp_pos u).le
    rw [hρ]; linarith [Real.one_le_exp hu0.le]
  have h_lt_112 : 0 < ρ := Nat.one_le_cast.mp ((Real.one_le_exp hu0.le).trans h_le_5827)
  have h_loc_7012 : ∀ j, rational_specialization_condition ξ (c + 1) M fun l => (e j l : ℚ) := by
    intro j v wed_100
    refine h_loc_7943 j v fun p => ⟨?_, (wed_100 p).2⟩
    have h := (wed_100 p).1
    have h0 := abs_nonneg (map_of_equiv_add_smul (fun l => (e j l : ℚ)) v (ξ p))
    push_cast at h
    nlinarith
  have hη : 4 * ((c + 1 : ℕ) : ℝ) * (((81 * a ^ 3 + 1) * ρ : ℕ) : ℝ) * Real.exp
      (-(J / (4 * a ^ 2))) ≤ 1 := by
    push_cast
    exact field_tower_constant_bound.scaled_exp_neg_le_one hc1 hA1 h_le_2977 h_ne_zero_1238 differential_compatibility_5
  obtain ⟨exists_bounded_column_map, hcol⟩ := h_loc_10562 (c + 1) M (40 * a ^ 2) ((81 * a ^ 3 + 1) * ρ) σ Φ ξ _
      (fun j l => (e j l : ℚ))
    (Nat.succ_pos c) (Nat.mul_pos (Nat.succ_pos _) h_lt_112) hη h_loc_7012 h_loc_19040
  have h_loc_12830 : card (Option (Fin (40 * a ^ 2)) × σ) + card
      (Option (Fin (40 * a ^ 2)) × Φ ⊕ Fin (40 * a ^ 2) × Φ)
      ≤ 81 * a ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    exact field_tower_constant_bound.degree_sum_le_cubic hcard
  have hbdd : ∀ p, Bounded_1 (2 ^ (81 * a ^ 3)) (lift_polynomial_family_1 (40 * a ^ 2) ξ p) :=
    field_tower_constant_bound.indexed_polynomial_bounded hL hξ (field_tower_constant_bound.two_pow_add_one_le ha)
  have h_le_6884 : (a : ℝ) ≤ 2 ^ (81 * a ^ 3) := by
    exact_mod_cast (field_tower_constant_bound.lt_two_pow_1 a).le.trans ((Nat.le_succ _).trans
        (field_tower_constant_bound.two_pow_add_one_le ha))
  have h_loc_19600 : ∀ l : Option (Fin (40 * a ^ 2)) × σ, Height.logHeight₁ ((e l.1 l.2 : ℤ) : ℚ) ≤
      2 ^ (81 * a ^ 3) * J :=
    fun l => (field_tower_constant_bound.log_height_int_le_of_abs_le (mul_nonneg (Nat.cast_nonneg a) h_loc_16021.le)
        (he l.1 l.2)).trans
      (mul_le_mul_of_nonneg_right h_le_6884 h_loc_16021.le)
  have hJ' : ((m + 2) ^ polynomial_height_index (3 * (81 * a ^ 3) + 2) : ℕ) ≤ J := by
    rw [show 3 * (81 * a ^ 3) + 2 = 243 * a ^ 3 + 2 by ring]; exact blo_104
  have weierstrass_root_parameters := h_loc_4065 (81 * a ^ 3) m (40 * a ^ 2) M ρ _ (Option (Fin (40 * a ^ 2)) × σ)
    (Option (Fin (40 * a ^ 2)) × Φ ⊕ Fin (40 * a ^ 2) × Φ) (fun l => (e l.1 l.2 : ℚ))
        (lift_polynomial_family_1 (40 * a ^ 2) ξ)
    ⟨fun j => (some j, i), fun j j' h => Option.some_injective _ (congrArg Prod.fst h)⟩ J
        exists_bounded_column_map h_loc_12830
    (by omega) hM hbdd h_loc_19600 hJ'
    (by push_cast; exact field_tower_constant_bound.four_mul_radius_le_exp_half ha' hc1 hA1 h_le_2977 h_ne_zero_1238 h_loc_3793 hu0)
    (by push_cast; exact field_tower_constant_bound.radius_exp_estimate ha (by omega) hc1 hA1
          (Nat.cast_nonneg M) h_loc_9014 h_loc_3793 hu0 h_le_5827 h_ne_zero_1238)
  rcases weierstrass_root_parameters with h | h
  · rw [show 3 * (81 * a ^ 3) + 2 = 243 * a ^ 3 + 2 by ring] at h
    exact h
  · exact absurd h hcol

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
