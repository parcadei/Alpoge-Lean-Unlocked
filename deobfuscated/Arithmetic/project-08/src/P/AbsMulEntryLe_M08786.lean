module

public import P.WeierstrassValue_M10332

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine Finset

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma nonarchimedean_add_eq_left_of_lt (wed_100 : IsNonarchimedean v) {a b : K} (h : v b < v a) :
    v (a + b) = v a :=
  wed_100.add_eq_left_of_lt v.map_neg h

private lemma nonarchimedean_add_lt_1 (wed_100 : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a < c)
    (hb : v b < c) : v (a + b) < c :=
  (wed_100 a b).trans_lt (max_lt ha hb)

private lemma nonarchimedean_nat_cast_le_one (wed_100 : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 :=
  wed_100.apply_natCast_le_one (by simp) (by simp)

private lemma abs_mul_entry_le (wed_100 : IsNonarchimedean v) (n : ℕ) (a : K) : v (n * a) ≤ v a := by
  rw [map_mul]
  exact mul_le_of_le_one_left (v.nonneg a) (nonarchimedean_nat_cast_le_one wed_100 n)

private lemma valuation_discriminant_eq_b_eight (wed_100 : IsNonarchimedean v) {W : WeierstrassCurve K} (hW : absolute_value_weierstrass_curve_condition v W) :
    v W.Δ = v W.b₈ := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos hb
  have e : W.Δ = -(W.b₂ ^ 2 * W.b₈) + ((9 : ℕ) * (W.b₂ * W.b₄ * W.b₆) +
      -((8 : ℕ) * W.b₄ ^ 3) + -((27 : ℕ) * W.b₆ ^ 2)) := by
    rw [Δ]
    push_cast
    ring
  have h4 : v W.b₄ ^ 2 < v W.b₈ := by nlinarith [v.nonneg W.b₄]
  have abv_100 : v W.b₆ ^ 2 < v W.b₈ := by nlinarith [v.nonneg W.b₆]
  rw [e, nonarchimedean_add_eq_left_of_lt wed_100] <;> simp only [v.map_neg, map_mul, map_pow, h₂, one_pow, one_mul]
  refine nonarchimedean_add_lt_1 wed_100 (nonarchimedean_add_lt_1 wed_100 ((abs_mul_entry_le wed_100 _ _).trans_lt ?_) ?_) ?_
  · rw [map_mul, map_mul, h₂, one_mul]
    nlinarith [v.nonneg W.b₄, v.nonneg W.b₆]
  · rw [v.map_neg]
    refine (abs_mul_entry_le wed_100 _ _).trans_lt ?_
    rw [map_pow]
    nlinarith [v.nonneg W.b₄]
  · rw [v.map_neg]
    refine (abs_mul_entry_le wed_100 _ _).trans_lt ?_
    rwa [map_pow]

private lemma valuation_two_cubic_eq_sq (wed_100 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : absolute_value_weierstrass_curve_condition v W) {x : K} (hlo : √(v W.b₈) < v x) (hhi : v x < 1) :
    v (twoCubic_1 W x) = v x ^ 2 := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have hx : 0 < v x := (Real.sqrt_nonneg _).trans_lt hlo
  have hsq : v W.b₈ < v x ^ 2 := by
    have := pow_lt_pow_left₀ hlo (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (v.nonneg _)] at this
  have e : twoCubic_1 W x = W.b₂ * x ^ 2 + ((4 : ℕ) * x ^ 3 + (2 : ℕ) * (W.b₄ * x) + W.b₆) := by
    unfold twoCubic_1
    push_cast
    ring
  rw [e, nonarchimedean_add_eq_left_of_lt wed_100] <;> simp only [map_mul, map_pow, h₂, one_mul]
  refine nonarchimedean_add_lt_1 wed_100 (nonarchimedean_add_lt_1 wed_100 ((abs_mul_entry_le wed_100 _ _).trans_lt ?_)
    ((abs_mul_entry_le wed_100 _ _).trans_lt ?_)) (h₆.trans_lt hsq)
  · rw [map_pow]
    nlinarith [pow_pos hx 2]
  · rw [map_mul]
    nlinarith [v.nonneg W.b₄]

private lemma valuation_duplication_numerator (wed_100 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : absolute_value_weierstrass_curve_condition v W) {x : K} (hx : 1 ≤ v x) :
    v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = v x ^ 4 := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have h1 : 1 ≤ v x ^ 2 := one_le_pow₀ hx
  have e : x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + (-(W.b₄ * x ^ 2) + -((2 : ℕ) * (W.b₆ * x)) + -W.b₈) := by
    push_cast
    ring
  rw [e, nonarchimedean_add_eq_left_of_lt wed_100] <;> simp only [map_pow]
  refine nonarchimedean_add_lt_1 wed_100 (nonarchimedean_add_lt_1 wed_100 ?_ ?_) ?_ <;> rw [v.map_neg]
  · rw [map_mul, map_pow]
    nlinarith [v.nonneg W.b₄]
  · refine (abs_mul_entry_le wed_100 _ _).trans_lt ?_
    rw [map_mul]
    nlinarith [v.nonneg W.b₆]
  · nlinarith

private lemma valuation_double_x_identity [DecidableEq K] (wed_100 : IsNonarchimedean v)
    {W : WeierstrassCurve K} (hW : absolute_value_weierstrass_curve_condition v W) {P : W.toAffine.Point} (hP : P ≠ 0)
    (h_le_2847 : P + P ≠ 0) (hx : 1 ≤ v (P.xRep 0)) :
    v (twoCubic_1 W (P.xRep 0)) * v ((P + P).xRep 0) = v (P.xRep 0) ^ 4 := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have hy : y ≠ W.toAffine.negY x y := fun hy ↦ h_le_2847 (Point.add_self_of_Y_eq hy)
    have hψ : twoCubic_1 W x ≠ 0 := (den_duplication_eq_zero_iff h.1).not.mpr hy
    simp only [Point.xRep_add_self_of_Y_ne h hy, Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
    rw [← valuation_duplication_numerator wed_100 hW hx, ← map_mul]
    congr 1
    exact mul_div_cancel₀ _ hψ

private lemma one_le_x_of_local_height_eq_one {W : WeierstrassCurve K} (hW : absolute_value_weierstrass_curve_condition v W)
    {P : W.toAffine.Point} (h : local_point_height v W P = 1) : 1 ≤ v (P.xRep 0) := by
  have hs : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hW.2.2.2.1)
  by_contra hlt
  rw [not_le] at hlt
  have : local_point_height v W P < 1 := max_lt (min_lt_of_left_lt hlt) hs
  exact this.ne h

private lemma valuation_x_eq_local_height {W : WeierstrassCurve K} {P : W.toAffine.Point}
    (hlo : √(v W.b₈) < local_point_height v W P) (hhi : local_point_height v W P < 1) :
    v (P.xRep 0) = local_point_height v W P := by
  unfold local_point_height at hlo hhi ⊢
  rw [max_eq_left (le_of_lt (lt_max_iff.mp hlo |>.resolve_right (lt_irrefl _)))] at hhi ⊢
  rw [min_eq_left (by by_contra h; rw [min_eq_right (not_le.mp h).le] at hhi; exact hhi.false)]

private lemma double_mod_mem {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {k : ℕ} (hk : k ∈ Ico 1 p) :
    2 * k % p ∈ Ico 1 p := by
  rw [mem_Ico] at hk ⊢
  refine ⟨Nat.pos_of_ne_zero fun h ↦ ?_, Nat.mod_lt _ hp.pos⟩
  rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h2 | hk'
  · exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
  · exact absurd (Nat.le_of_dvd (by omega) hk') (by omega)

private lemma double_mod_inj_on {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Set.InjOn (fun k ↦ 2 * k % p) (Ico 1 p) := by
  intro a ha b hb hab
  simp only [coe_Ico, Set.mem_Ico] at ha hb
  have hc : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have := Nat.ModEq.cancel_left_of_coprime hc hab
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this

private lemma prod_double_mod_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (g : ℕ → ℝ) :
    ∏ k ∈ Ico 1 p, g (2 * k % p) = ∏ k ∈ Ico 1 p, g k := by
  rw [← prod_image (double_mod_inj_on hp hp3)]
  congr 1
  refine eq_of_subset_of_card_le (fun j hj ↦ ?_) (card_image_of_injOn (double_mod_inj_on hp hp3)).ge
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
  exact double_mod_mem hp hp3 hk

theorem weierstrass_absolute_value_condition : weierstrass_local_condition_17 := by
  intro h_loc_19450 h_arg_14534 K _ v W wed_100 hW p T hp hp3 hT
  classical
  set β := v W.b₈
  have h_ne_zero_1056 : 0 < β := v.pos hW.2.2.2.2
  have h_le_1699 : β < 1 := hW.2.2.2.1
  have hs1 : √β ≤ 1 := Real.sqrt_le_one.mpr h_le_1699.le
  set f : ℕ → ℝ := fun k ↦ local_point_height v W (k • T) with hf
  have eq_zero_of_ne_nonzero : f 0 = 1 := by simp [hf, local_point_height, hW.2.2.2.1.le]
  have f_p : f p = 1 := by simp [hf, ← hT, addOrderOf_nsmul_eq_zero, local_point_height, hW.2.2.2.1.le]
  have h_le_6907 : ∀ k, √β ≤ f k ∧ f k ≤ 1 := fun k ↦
    ⟨le_max_right _ _, max_le (min_le_right _ _) hs1⟩
  have h_loc_7166 : ∀ k, ({f (k + 2), f k} : Multiset ℝ) =
      {min (f (k + 1)) (f 1) / max (f (k + 1)) (f 1),
        max (f (k + 1) * f 1) (β / (f (k + 1) * f 1))} := by
    intro k
    have h := h_loc_19450 K v W wed_100 hW ((k + 1) • T) T (f (k + 1)) (f 1) rfl (by simp [hf])
    rw [succ_nsmul T k, add_sub_cancel_right, ← succ_nsmul, ← succ_nsmul] at h
    exact h
  have h_ne_zero_1058 : ∀ k ∈ Ico 1 p, k • T ≠ 0 := fun k hk ↦
    nsmul_ne_zero_of_lt_addOrderOf (by have := (mem_Ico.mp hk).1; omega) (hT ▸ (mem_Ico.mp hk).2)
  have hΔ : v W.Δ = β := valuation_discriminant_eq_b_eight wed_100 hW
  have h_loc_12721 : v (torsion_point_invariant W p T) =
      (∏ k ∈ Ico 1 p, v (twoCubic_1 W ((k • T).xRep 0))) ^ 2 / β ^ (p - 1) := by
    rw [torsion_point_invariant, map_div₀, map_pow, map_pow, map_prod, hΔ]
  rcases h_arg_14534 β p f h_ne_zero_1056 h_le_1699 hp hp3 eq_zero_of_ne_nonzero f_p h_le_6907 h_loc_7166 with szp_100 | ⟨combine_arithmetic_bounds, height_bound_prod⟩
  · left
    set g : ℕ → ℝ := fun k ↦ v ((k • T).xRep 0)
    have hg : ∀ k ∈ Ico 1 p, 1 ≤ g k := fun k _ ↦ one_le_x_of_local_height_eq_one hW (szp_100 k)
    have key : ∀ k ∈ Ico 1 p,
        v (twoCubic_1 W ((k • T).xRep 0)) * g (2 * k % p) = g k ^ 4 := by
      intro k hk
      have h2 : k • T + k • T = (2 * k % p) • T := by
        rw [← add_nsmul, ← two_mul, ← hT, mod_addOrderOf_nsmul]
      have := valuation_double_x_identity wed_100 hW (h_ne_zero_1058 k hk)
        (h2 ▸ h_ne_zero_1058 _ (double_mod_mem hp hp3 hk)) (hg k hk)
      rwa [h2] at this
    have height_bound_prod := prod_congr rfl key
    rw [prod_mul_distrib, prod_pow, prod_double_mod_prime hp hp3] at height_bound_prod
    set M := ∏ k ∈ Ico 1 p, g k
    have hM : 1 ≤ M := one_le_prod₀ hg
    have hD : 1 ≤ ∏ k ∈ Ico 1 p, v (twoCubic_1 W ((k • T).xRep 0)) := by
      have hD' : ∏ k ∈ Ico 1 p, v (twoCubic_1 W ((k • T).xRep 0)) = M ^ 3 := by
        refine mul_right_cancel₀ (by positivity : M ≠ 0) ?_
        rw [height_bound_prod]
        ring
      rw [hD']
      exact one_le_pow₀ hM
    rw [h_loc_12721, div_mul_cancel₀ _ (by positivity)]
    exact one_le_pow₀ hD
  · right
    have hψ : ∀ k ∈ Ico 1 p, v (twoCubic_1 W ((k • T).xRep 0)) = f k ^ 2 := by
      intro k hk
      obtain ⟨hlo, hhi⟩ := combine_arithmetic_bounds k hk
      have hx := valuation_x_eq_local_height hlo hhi
      rw [valuation_two_cubic_eq_sq wed_100 hW (hx ▸ hlo) (hx ▸ hhi), hx]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : p ^ 2 - 1 = p * (p - 1) + (p - 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [add_tsub_cancel_right]
      ring_nf
      omega
    rw [h_loc_12721, prod_congr rfl hψ, prod_pow, div_pow, ← pow_mul, ← pow_mul,
      show 2 * (2 * p) = 4 * p by ring, height_bound_prod, div_eq_iff (by positivity), ← pow_mul, ← pow_add,
      parabolic_lie_automorphism_exp_of_nilpotent_ad, mul_comm (p - 1) p, add_comm]

end Corollaries_1
