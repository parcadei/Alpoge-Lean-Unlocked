import P.SharpAbcAllDegrees_M33178

section

open scoped BigOperators
noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open w_arith MvPolynomial NumberField

private lemma six_le_degree_cutoff (d : ℕ) : 6 ≤ degree_cutoff d := by
  unfold degree_cutoff
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

private lemma sixteen_mul_sq_le_degree_cutoff (d : ℕ) : 16 * d ^ 2 ≤ degree_cutoff d := by
  unfold degree_cutoff
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma degree_cutoff_le_pow (d : ℕ) : degree_cutoff d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold degree_cutoff
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma degree_cutoff_product_le_pow (d L : ℕ) :
    4 * (degree_cutoff d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
        2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by
  have hC : degree_cutoff d + 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3)) + 1) := by
    have := degree_cutoff_le_pow d
    have h1 : 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := Nat.one_le_two_pow
    have h2 : 2 ^ (6 * ((d + 3) * (d + 3)) + 1) = 2 ^ (6 * ((d + 3) * (d + 3))) * 2 := pow_succ _ _
    omega
  have hP : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hb : (2 ^ 2 ^ L + 2) ^ 3 + 1 ≤ 2 ^ (3 * 2 ^ L + 4) := by
    have h1 : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
      have h5 : 2 ^ (2 ^ L + 1) = 2 ^ 2 ^ L * 2 := pow_succ _ _
      omega
    have h2 : (2 ^ 2 ^ L + 2) ^ 3 ≤ 2 ^ (3 * 2 ^ L + 3) := by
      calc (2 ^ 2 ^ L + 2) ^ 3 ≤ (2 ^ (2 ^ L + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
        _ = 2 ^ (3 * 2 ^ L + 3) := by rw [← pow_mul]; ring_nf
    have h3 : 1 ≤ 2 ^ (3 * 2 ^ L + 3) := Nat.one_le_two_pow
    have h4 : 2 ^ (3 * 2 ^ L + 4) = 2 ^ (3 * 2 ^ L + 3) * 2 := pow_succ _ _
    omega
  calc 4 * (degree_cutoff d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)
      ≤ 2 ^ 2 * 2 ^ (6 * ((d + 3) * (d + 3)) + 1) * 2 ^ (3 * 2 ^ L + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hC) hb
    _ = 2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by rw [← pow_add, ← pow_add]; ring_nf

private lemma quadratic_add_pow_le_pow (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have h_loc_9582 : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_lt_382 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at h_loc_9582; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma polynomial_complexity_lower_bounds (d n L : ℕ) :
    L + 8 * (d + 3) + 4 * d + 4 ≤ adjusted_degree_complexity_bound d n L ∧ 4 * (n + 2) * degree_cutoff d ≤ adjusted_degree_complexity_bound d n L := by
  have hC := six_le_degree_cutoff d
  unfold adjusted_degree_complexity_bound polynomial_degree_bound_3
  have hA : degree_cutoff d ≤ (degree_cutoff d ^ 3 + 1) ^ 3 :=
    calc degree_cutoff d ≤ degree_cutoff d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ degree_cutoff d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (degree_cutoff d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (degree_cutoff d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc L + 8 * (d + 3) + 4 * d + 4 ≤ 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by omega
      _ ≤ 10 ^ 12 * (degree_cutoff d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1)   := by
        gcongr; omega
  · calc 4 * (n + 2) * degree_cutoff d ≤ 10 ^ 12 * degree_cutoff d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * degree_cutoff d)]
      _ ≤ 10 ^ 12 * (degree_cutoff d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

private lemma mul_succ_le_pow_succ (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

private lemma four_mul_linear_le_product {C b : ℕ} (hC : 2 ≤ C) : 4 * (C + 3 * b + 1) ≤
    4 * (C + 1) * (b + 1) := by
  have : 2 * b ≤ C * b := Nat.mul_le_mul_right b hC
  nlinarith

private lemma two_mul_le_cube {C : ℕ} (hC : 2 ≤ C) : 2 * C ≤ C ^ 3 := by
  have : 2 * 1 ≤ C * C := Nat.mul_le_mul hC (by omega)
  nlinarith

private lemma projective_point_field_condition_mono_1 {σ : Type} {X b c : ℕ} (hX : 1 ≤ X) (hb : b ≤ c) {P : MvPolynomial σ ℤ}
    (h : IntegralPolynomialModel.projective_point_field_condition X b P) : IntegralPolynomialModel.projective_point_field_condition X c P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma log_coeff_le_mul_log {σ : Type} (H : MvPolynomial σ ℤ) (a : σ →₀ ℕ) {X κ : ℕ} (hX : 1 ≤ X)
    (h : ExplicitBounds_1.coefficient_height H ≤ X ^ κ) : w_arith.derivation_finset_prod (H.coeff a) ≤ κ * Real.log X := by
  have h1 : (H.coeff a).natAbs ≤ ExplicitBounds_1.coefficient_height H := by
    by_cases ha : a ∈ H.support
    · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
    · simp [notMem_support_iff.mp ha]
  have h2 : |((H.coeff a : ℤ) : ℝ)| ≤ (X : ℝ) ^ κ := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h1.trans h
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ κ := one_le_pow₀ (by exact_mod_cast hX)
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hX1 h2)

private lemma cast_mul_le_of_le {a T : ℕ} {l J : ℝ} (h : a ≤ T) (hl : 0 ≤ l) (hT : (T : ℝ) * l ≤ J) :
    (a : ℝ) * l ≤ J :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl) hT

private lemma iterated_growth_absorbs_sum {C D B J l : ℝ} (hC : 1 ≤ C) (hD0 : 0 ≤ D) (hD : 16 * D ≤ C)
    (blo_104 : 1 ≤ J)
    (hB : 4 * B * l ≤ J) : 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ C ^ 3 * J := by
  have h_le_3681 : (C + 1) * (J + 1) ≤ 4 * C * J := by nlinarith
  have h1 : (C + 1) * D * (J + 1) ≤ C * C * J / 4 :=
    calc (C + 1) * D * (J + 1) = D * ((C + 1) * (J + 1)) := by ring
      _ ≤ D * (4 * C * J) := mul_le_mul_of_nonneg_left h_le_3681 hD0
      _ = (16 * D) * (C * J) / 4 := by ring
      _ ≤ C * (C * J) / 4 := by gcongr
      _ = C * C * J / 4 := by ring
  have h2 : B * l ≤ J / 4 := by linarith
  have matrix_geometry_identity : C * J ≤ C ^ 3 * J := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  calc 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ 2 * C * (C * C * J / 4 + J / 4) := by
        gcongr
    _ = C ^ 3 * J / 2 + C * J / 2 := by ring
    _ ≤ C ^ 3 * J := by linarith

private lemma parameter_lower_bounds {J l : ℝ} {T n C : ℕ} (hC : 6 ≤ C) (hT : 4 * (n + 2) * C ≤ T)
    (hl : Real.log 2 ≤ l) (blo_104 : (T : ℝ) * l ≤ J) : 2 * (n + 2) * (C : ℝ) ≤ J ∧ 1 ≤ J := by
  have h_loc_5194 := Real.log_two_gt_d9
  have h1 : (4 * (n + 2) * C : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : (T : ℝ) * (1 / 2) ≤ T * l := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_loc_19667 : (2 : ℝ) * 2 * 6 ≤ 2 * (n + 2) * C :=
      mul_le_mul (by linarith) hC' (by norm_num) (by positivity)
  constructor <;> linarith

private lemma height_bound_of_local_bounds {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (h_loc_16021 : 0 ≤ J) (wed_100 : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have h_ne_zero_861 : 0 ≤ A := le_trans (div_nonneg h_loc_16021 (by positivity)) wed_100
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left h_ne_zero_861 hs1
  have h_loc_2946 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have h_le_5179 : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

private lemma card_dimension_estimate {ι : Type} [Fintype ι] (h : ι → ℝ) {C B T d : ℕ} {J l : ℝ}
    (h_loc_5629 : ∀ i, h i ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l)
    (hcard : Fintype.card ι ≤ 2 * C) (hC : 1 ≤ C) (hD : 16 * d ^ 2 ≤ C) (blo_104 : 1 ≤ J) (hl : 0 ≤ l)
    (h_le_5528 : 4 * B ≤ T) (hT : (T : ℝ) * l ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have first_period_eq : 0 ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h_loc_11165 : (Fintype.card ι : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hcard
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hB : ((4 * B : ℕ) : ℝ) * l ≤ J := cast_mul_le_of_le h_le_5528 hl hT
  push_cast at hB ⊢
  calc ∑ i, h i ≤ ∑ _i : ι, (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) :=
        Finset.sum_le_sum fun i _ => by have := h_loc_5629 i; push_cast at this; exact this
    _ = (Fintype.card ι : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        push_cast at first_period_eq
        exact mul_le_mul_of_nonneg_right h_loc_11165 first_period_eq
    _ ≤ (C : ℝ) ^ 3 * J := iterated_growth_absorbs_sum hC' (by positivity) hD' blo_104 (by linarith)

private lemma mul_le_of_scale_bounds {m κ T : ℕ} {c l J : ℝ} (h1 : c ≤ κ * l) (h_le_4108 : m * κ ≤ T) (hl : 0 ≤ l)
    (hT : (T : ℝ) * l ≤ J) : (m : ℝ) * c ≤ J :=
  calc (m : ℝ) * c ≤ m * (κ * l) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((m * κ : ℕ) : ℝ) * l := by push_cast; ring
    _ ≤ J := cast_mul_le_of_le h_le_4108 hl hT

private lemma left_mul_right_apply {X b s r d : ℕ} {a : Fin d → ℚ} (S : IntegralPolynomialModel.RationalShadowApproximation X b s r a)
    (p q : Fin s ⊕ Fin r) :
    ∑ l, (S.left p l : ℚ) * S.right l q = if p = q then 1 else 0 := by
  have := congrFun (congrFun S.inv.1 p) q
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  split_ifs at this ⊢ <;> exact_mod_cast this

private lemma shadow_left_pairing {X b s r d : ℕ} {a : Fin d → ℚ} (S : IntegralPolynomialModel.RationalShadowApproximation X b s r a)
    (w : Fin s → Fin r → ℚ) (c j : Fin s) :
    ∑ l, shadow_coefficient S w c l * (S.left (.inl j) l : ℚ) = if c = j then 1 else 0 := by
  have e : ∀ l, shadow_coefficient S w c l * (S.left (.inl j) l : ℚ) =
      (S.left (.inl j) l : ℚ) * S.right l (.inl c) +
        ∑ i, w c i / S.scale * ((S.left (.inl j) l : ℚ) * S.right l (.inr i)) := by
    intro l
    unfold shadow_coefficient
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, left_mul_right_apply]
  simp only [reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
  exact if_congr eq_comm rfl rfl

private lemma shadow_rows_linear_independent {X b s r d : ℕ} {a : Fin d → ℚ} (S : IntegralPolynomialModel.RationalShadowApproximation X
    b s r a)
    (w : Fin s → Fin r → ℚ) : LinearIndependent ℚ (Matrix.of (shadow_coefficient S w)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 : ∀ l, ∑ c, g c * shadow_coefficient S w c l = 0 := by
    intro l
    have := congrFun hg l
    simpa [Matrix.row, Finset.sum_apply] using this
  calc g j = ∑ c, g c * (if c = j then 1 else 0) := by simp
    _ = ∑ c, g c * ∑ l, shadow_coefficient S w c l * (S.left (.inl j) l : ℚ) := by
        simp_rw [shadow_left_pairing]
    _ = ∑ l, (∑ c, g c * shadow_coefficient S w c l) * (S.left (.inl j) l : ℚ) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [mul_assoc]
    _ = 0 := by simp [h0]

theorem iterate_weight_profile_1 : cone_tangent_specialization_condition := by
  intro analytic_condition_12 h_le_1577 h_loc_9780 h_le_6023 h_loc_3028 h_loc_8905 h_loc_24266 d n L m X s r F _ _ x₀ S hd hx0 hx1 hsr hs hX hL h_arg_10105 h_le_3757
  have h_le_2747 := six_le_degree_cutoff d
  have h_loc_18780 := sixteen_mul_sq_le_degree_cutoff d
  have hbase := degree_cutoff_product_le_pow d L
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := quadratic_add_pow_le_pow d L
  obtain ⟨h_arg_1837, h_loc_8821⟩ := polynomial_complexity_lower_bounds d n L
  have hX1 : 1 ≤ X := by omega
  have h_le_6417 : d ≤ 2 ^ 2 ^ L :=
    calc d ≤ L := by omega
      _ ≤ 2 ^ L := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ 2 ^ L := Nat.lt_two_pow_self.le
  have hdb : d ≤ (2 ^ 2 ^ L + 2) ^ 3 := h_le_6417.trans
      (le_trans (Nat.le_add_right _ 2) (Nat.le_self_pow (by norm_num) _))
  have h_le_1469 : 1 ≤ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L := Nat.one_le_two_pow
  have h_loc_8506 : (4 * (degree_cutoff d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      2 ^ 2 ^ adjusted_degree_complexity_bound d n L :=
    calc (4 * (degree_cutoff d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1)
        ≤ (2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7)) ^ 16 ^ (d + 1) :=
            Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) * 2 ^ (4 * (d + 1))) := by
        rw [← pow_mul, pow_mul 2 4]; norm_num
      _ ≤ 2 ^ (2 ^ (L + 8 * (d + 3)) * 2 ^ (4 * (d + 1))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ parabolic_lie_automorphism_exp_of_nilpotent_ad)
      _ = 2 ^ 2 ^ (L + 8 * (d + 3) + 4 * (d + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_le_8495 : (m + 2) * 2 ^ 2 ^ adjusted_degree_complexity_bound d n L ≤ (m + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L := by
    have := mul_succ_le_pow_succ m (2 ^ 2 ^ adjusted_degree_complexity_bound d n L - 1)
    rwa [Nat.sub_add_cancel h_le_1469] at this
  have pol_110 : m * (4 * (degree_cutoff d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L :=
    le_trans (Nat.mul_le_mul (Nat.le_add_right m 2) h_loc_8506) h_le_8495
  have h_le_4833 : 2 ^ 2 ^ adjusted_degree_complexity_bound d n L ≤ (m + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) h_le_8495
  have polynomial_relation_iff : 4 * (n + 2) * degree_cutoff d ≤ (m + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L :=
    le_trans (le_trans h_loc_8821 (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) h_le_4833
  have combined_bound_eq : 4 * (degree_cutoff d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L := by
    refine le_trans ?_ (le_trans (Nat.le_self_pow (by positivity) _) (h_loc_8506.trans h_le_4833))
    exact four_mul_linear_le_product (by omega)
  have h_diff_62 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have h_le_770 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h_loc_16021 : 0 ≤ AbcStatement_1.ht x₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h_diff_62) h_le_3757
  obtain ⟨hJC, hJ1⟩ := parameter_lower_bounds h_le_2747 polynomial_relation_iff h_le_770 h_le_3757
  by_cases hz : ∃ i, S.exists_embedding_tensor_retraction i = 0
  · obtain ⟨i, hi⟩ := hz
    refine ⟨MvPolynomial.X i, X_ne_zero i,
        ⟨by rw [totalDegree_X]; exact h_le_1469, fun a => ?_⟩, by simp [hi]⟩
    rw [coeff_X]
    split_ifs <;> simp [w_arith.derivation_finset_prod, h_loc_16021]
  simp only [not_exists] at hz
  obtain ⟨S', h_loc_4054, h_loc_14836⟩ := analytic_condition_12 X (2 ^ 2 ^ L) s r d (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) S hX
      (by omega)
  set w : Fin s → Fin r → ℚ := fun c i =>
    -((S'.eqn i).sum fun k P => aeval S'.exists_embedding_tensor_retraction (pderiv c P) * padic_coordinate_eval S' i ^ k) /
      (S'.eqn i).derivative.eval₂ (aeval S'.exists_embedding_tensor_retraction).toRingHom (padic_coordinate_eval S' i) with hw
  have h_loc_6598 : rational_shadow_condition S' w := fun i => ⟨h_loc_14836 i, fun c => by
    simp only [hw]
    rw [mul_div_assoc', mul_neg, neg_div, mul_div_cancel_left₀ _ (h_loc_14836 i), neg_add_cancel]⟩
  obtain ⟨N, ξ, hN, hξ, h_loc_4271⟩ := h_loc_8905 d
  rcases h_le_1577 X _ (degree_cutoff d) s r d N (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) S' w ξ hX hsr hdb h_loc_6598 hξ with
      hrel | h_mem_2144
  ·
    obtain ⟨H, h_ne_zero_173, ⟨h_loc_10253, h_arg_1152⟩, h_loc_19150⟩ := hrel
    rw [← h_loc_4054]
    refine ⟨H, h_ne_zero_173, ⟨h_loc_10253.trans h_loc_8506, fun a => ?_⟩, h_loc_19150⟩
    exact mul_le_of_scale_bounds (log_coeff_le_mul_log H a hX1 h_arg_1152) pol_110 h_diff_62 h_le_3757
  ·
    have hG := h_loc_4271 F x₀ s (Matrix.of (shadow_coefficient S' w)) hd hx0 hx1
      (shadow_rows_linear_independent S' w) h_mem_2144
    have hnz : ∀ i, S'.exists_embedding_tensor_retraction i ≠ 0 := by rw [h_loc_4054]; exact hz
    obtain ⟨r', ρ, x, V, f, hr', h_loc_24528, hρ, h_loc_2086, hx, htan, h_arg_4827, hxf, hxP⟩ :=
      h_loc_9780 X _ (degree_cutoff d) s r d N (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) S' w ξ hX hsr hdb h_loc_6598 hξ hnz
    have hle : AbcStatement_1.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤
        s * (AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| / d) - degree_cutoff d :=
      height_bound_of_local_bounds hs h_loc_16021 h_arg_10105 hJC
    have hG' : matrix_coordinate_bound x V (AbcStatement_1.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
      refine h_loc_3028 (Fin s) _ (Fin s ⊕ Fin r') f x V _ _ hle ?_
      have e1 : x ∘ f = fun i : {i // aeval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (ξ i) ≠ 0} =>
          aeval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (ξ i) :=
        funext fun i => (hxf i).1
      have e2 : V.submatrix id f = Matrix.of
          fun b (i : {i // aeval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (ξ i) ≠ 0}) =>
          ∑ l, aeval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (pderiv l (ξ i)) * Matrix.of (shadow_coefficient S' w) b
              l := by
        ext b i
        simp [Matrix.submatrix_apply, (hxf i).2 b]
      rw [e1, e2]
      exact hG
    have h_loc_5629 : ∀ l, Height.logHeight₁ (x l) ≤
        ((degree_cutoff d + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (AbcStatement_1.ht x₀ + 1) +
          ((degree_cutoff d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1 : ℕ) : ℝ) * Real.log X := by
      intro l
      obtain ⟨P, h_loc_13041, hPl, hPx⟩ := hxP l
      rw [hPx]
      exact h_le_6023 X _ _ d F x₀ P hd hX h_loc_13041 hPl
    have hcard : Fintype.card (Fin s ⊕ Fin r') ≤ 2 * degree_cutoff d := by
      have : 16 * d ≤ 16 * d ^ 2 := Nat.mul_le_mul_left 16 (Nat.le_self_pow two_ne_zero d)
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    have hsum := card_dimension_estimate (fun l => Height.logHeight₁ (x l)) h_loc_5629 hcard
        (by omega) h_loc_18780 hJ1 h_diff_62 combined_bound_eq h_le_3757
    have hk : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
      calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsK : s + r' ≤ degree_cutoff d ^ 3 := by
      have : 2 * degree_cutoff d ≤ degree_cutoff d ^ 3 := two_mul_le_cube (by omega)
      have h2 : s + r' ≤ 2 * degree_cutoff d := by simpa using hcard
      omega
    have h_loc_17569 : ∀ i, IntegralPolynomialModel.projective_point_field_condition X (2 ^ 2 ^ (L + 8 * (d + 3))) (ρ i) ∧ aeval x (ρ i) = 0 :=
        fun i =>
      ⟨projective_point_field_condition_mono_1 hX1 (hbase.trans (Nat.pow_le_pow_right (by norm_num) parabolic_lie_automorphism_exp_of_nilpotent_ad)) (hρ i).1, (hρ i).2⟩
    have hrel := h_loc_24266 (degree_cutoff d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) m
        (by omega) hk s r' X ρ x V
      (AbcStatement_1.ht x₀) hs hr' hsK hX h_loc_17569 h_loc_2086 hx htan h_le_3757 hsum hG'
    have e : (fun i => x (.inl i)) = S.exists_embedding_tensor_retraction := funext fun i => (h_arg_4827 i).trans (congrFun h_loc_4054 i)
    rw [e] at hrel
    exact hrel

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
