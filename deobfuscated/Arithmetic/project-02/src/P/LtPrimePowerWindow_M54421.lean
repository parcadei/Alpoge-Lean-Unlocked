import P.ModelLiftingPrinciples_M40020

noncomputable section

open Finset

namespace w_arith.PolynomialLinearAlgebra_1.Order

private def order_weight {α : Type} [LinearOrder α] (a b : α) : ℝ :=
  if a < b then 1 else if b < a then -1 else 0

private lemma abs_cyclic_sign_sum_le_one {α : Type} [LinearOrder α] (a b c : α) :
    |order_weight a b + order_weight b c + order_weight c a| ≤ 1 := by
  unfold order_weight
  split_ifs <;> first | (exfalso; order) | norm_num

private lemma sum_mul_eq_sum_fibers {k m : ℕ} (ι : Fin k → Fin m) (H : Fin m → ℝ)
    (b : Fin k → ℝ) : ∑ j, H (ι j) * b j = ∑ q, H q * ∑ j with ι j = q, b j := by
  rw [← Finset.sum_fiberwise Finset.univ ι (fun j => H (ι j) * b j)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

private lemma double_sum_group_by_fibers {k m : ℕ} (ι : Fin k → Fin m) (G : Fin m → Fin m → ℝ)
    (a b : Fin k → ℝ) : ∑ i, ∑ j, G (ι i) (ι j) * a i * b j =
      ∑ p, ∑ q, G p q * (∑ i with ι i = p, a i) * ∑ j with ι j = q, b j := by
  have h1 : ∀ i, ∑ j, G (ι i) (ι j) * a i * b j =
      (∑ q, G (ι i) q * ∑ j with ι j = q, b j) * a i := by
    intro i
    rw [← sum_mul_eq_sum_fibers ι (G (ι i)) b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  have h2 := sum_mul_eq_sum_fibers ι (fun p => ∑ q, G p q * ∑ j with ι j = q, b j) a
  rw [h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

private lemma sign_sum_eq_sum_im_conj_mul {m : ℕ} (w : Fin m → ℂ) :
    ∑ p, ∑ q, order_weight p q * (w p).re * (w q).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
  have hsplit : ∀ p q : Fin m, order_weight p q * (w p).re * (w q).im =
      (if p < q then (w p).re * (w q).im else 0) - if q < p then (w p).re * (w q).im else 0 := by
    intro p q
    unfold order_weight
    split_ifs <;> first | (exfalso; order) | ring
  have h_loc_876 : ∀ p q : Fin m, (if p < q then (star (w p) * w q).im else 0) =
      (if p < q then (w p).re * (w q).im else 0) - if p < q then (w q).re * (w p).im else 0 := by
    intro p q
    split_ifs
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · ring
  simp_rw [Finset.sum_filter, h_loc_876, hsplit, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun p q => if p < q then (w p).re * (w q).im else 0)]

private lemma abs_indexed_sign_sum_le_sq (hP : finite_norm_estimate) {k m : ℕ} (ι : Fin k → Fin m) (v : Fin k → ℂ)
    (wed_100 : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, order_weight (ι i) (ι j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  set w : Fin m → ℂ := fun p => ∑ i with ι i = p, v i
  have hw : ∑ p, w p = 0 := by
    simp only [w]
    rw [Finset.sum_fiberwise]
    exact wed_100
  have hnorm : ∑ p, ‖w p‖ ≤ ∑ i, ‖v i‖ :=
    calc ∑ p, ‖w p‖ ≤ ∑ p, ∑ i with ι i = p, ‖v i‖ :=
          Finset.sum_le_sum fun p _ => norm_sum_le _ _
      _ = ∑ i, ‖v i‖ := Finset.sum_fiberwise Finset.univ ι _
  have twisted_real_part_cosine_bound : ∀ p, ∑ i with ι i = p, (v i).re = (w p).re := fun p => by
    simp only [w, Complex.re_sum]
  have has_fderiv_at_im_of_has_deriv_at : ∀ p, ∑ i with ι i = p, (v i).im = (w p).im := fun p => by
    simp only [w, Complex.im_sum]
  have hsum : ∑ i, ∑ j, order_weight (ι i) (ι j) * (v i).re * (v j).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
    have h := double_sum_group_by_fibers ι order_weight (fun i => (v i).re) (fun j => (v j).im)
    rw [h]
    simp_rw [twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at]
    exact sign_sum_eq_sum_im_conj_mul w
  rw [hsum]
  calc _ ≤ (∑ p, ‖w p‖) ^ 2 := hP m w hw
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hnorm 2

private lemma abs_order_sign_sum_le_sq (hP : finite_norm_estimate) {α : Type} [LinearOrder α] {k : ℕ} (y : Fin k → α)
    (v : Fin k → ℂ) (wed_100 : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, order_weight (y i) (y j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  classical
  set S := Finset.univ.image y
  let φ := S.orderIsoOfFin rfl
  let ι : Fin k → Fin S.card := fun i => φ.symm ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  have hι : ∀ i j, order_weight (y i) (y j) = order_weight (ι i) (ι j) := by
    intro i j
    simp only [order_weight, ι, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  simp_rw [hι]
  exact abs_indexed_sign_sum_le_sq hP ι v wed_100

section h_arg_10285

variable {T : Type} [LinearOrder T]

private def order_iso_zpow_apply (z : T ≃o T) (n : ℤ) (t : T) : T := (z.toEquiv ^ n) t

private lemma order_iso_zpow_zero (z : T ≃o T) (t : T) : order_iso_zpow_apply z 0 t = t := by
  simp [order_iso_zpow_apply]

private lemma order_iso_zpow_apply_add (z : T ≃o T) (a b : ℤ) (t : T) :
    order_iso_zpow_apply z (a + b) t = order_iso_zpow_apply z a (order_iso_zpow_apply z b t) := by
  simp [order_iso_zpow_apply, zpow_add, Equiv.Perm.mul_apply]

private lemma order_iso_zpow_one_apply (z : T ≃o T) (t : T) : order_iso_zpow_apply z 1 t = z t := by
  simp [order_iso_zpow_apply]

private lemma order_iso_zpow_nat_apply (z : T ≃o T) (n : ℕ) (t : T) : order_iso_zpow_apply z n t = z^[n] t := by
  simp [order_iso_zpow_apply, zpow_natCast, Equiv.Perm.coe_pow]

private lemma order_iso_zpow_le_iff (z : T ≃o T) (n : ℤ) (a b : T) :
    order_iso_zpow_apply z n a ≤ order_iso_zpow_apply z n b ↔ a ≤ b := by
  induction n using Int.induction_on with
  | zero => simp [order_iso_zpow_zero]
  | succ n ih =>
    rw [add_comm, order_iso_zpow_apply_add, order_iso_zpow_apply_add, order_iso_zpow_one_apply, order_iso_zpow_one_apply, z.le_iff_le, ih]
  | pred n ih =>
    have key : ∀ x, order_iso_zpow_apply z (-(n : ℤ)) x = order_iso_zpow_apply z 1 (order_iso_zpow_apply z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← order_iso_zpow_apply_add]
      congr 1
      ring
    rw [← ih, key a, key b, order_iso_zpow_one_apply, order_iso_zpow_one_apply, z.le_iff_le]

private lemma order_iso_zpow_lt_iff (z : T ≃o T) (n : ℤ) (a b : T) :
    order_iso_zpow_apply z n a < order_iso_zpow_apply z n b ↔ a < b := by
  simp only [lt_iff_not_ge, order_iso_zpow_le_iff]

private lemma commute_order_iso_zpow (z : T ≃o T) {g : T → T} (h_ne_zero_105 : ∀ t, g (z t) = z (g t)) (n : ℤ)
    (t : T) : g (order_iso_zpow_apply z n t) = order_iso_zpow_apply z n (g t) := by
  induction n using Int.induction_on generalizing t with
  | zero => simp [order_iso_zpow_zero]
  | succ n ih => rw [add_comm, order_iso_zpow_apply_add, order_iso_zpow_apply_add, order_iso_zpow_one_apply, order_iso_zpow_one_apply, h_ne_zero_105, ih]
  | pred n ih =>
    have key : ∀ x, order_iso_zpow_apply z (-(n : ℤ)) x = z (order_iso_zpow_apply z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← order_iso_zpow_one_apply, ← order_iso_zpow_apply_add]
      congr 1
      ring
    apply z.injective
    rw [← h_ne_zero_105, ← key, ← key, ih]

variable (z : T ≃o T) (hz : ∀ s t, ∃ n : ℕ, t < z^[n] s)
include hz

private lemma lt_prime_power_window_2 (s : T) : s < z s := by
  by_contra h
  replace h := not_lt.mp h
  obtain ⟨n, hn⟩ := hz s s
  have : ∀ m : ℕ, z^[m] s ≤ s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (z.monotone ih).trans h
  exact (this n).not_gt hn

private lemma strict_mono_order_iso_zpow (s : T) : StrictMono fun n : ℤ => order_iso_zpow_apply z n s := by
  refine strictMono_int_of_lt_succ fun n => ?_
  rw [add_comm, order_iso_zpow_apply_add, order_iso_zpow_one_apply]
  exact lt_prime_power_window_2 z hz _

private lemma exists_between_successive_iterates (s t : T) :
    ∃ n : ℤ, order_iso_zpow_apply z n s ≤ t ∧ t < order_iso_zpow_apply z (n + 1) s := by
  obtain ⟨M, hM⟩ := hz s t
  obtain ⟨L, hL⟩ := hz t s
  rw [← order_iso_zpow_nat_apply] at hM hL
  have hei_109 : order_iso_zpow_apply z (-(L : ℤ)) s ≤ t := by
    rw [← order_iso_zpow_le_iff z L, ← order_iso_zpow_apply_add, add_neg_cancel, order_iso_zpow_zero]
    exact hL.le
  have hbdd : ∀ n : ℤ, order_iso_zpow_apply z n s ≤ t → n ≤ M := fun n hn =>
    ((strict_mono_order_iso_zpow z hz s).lt_iff_lt.1 (hn.trans_lt hM)).le
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd ⟨M, hbdd⟩ ⟨_, hei_109⟩
  exact ⟨n, hn, lt_of_not_ge fun h => by have := hmax (n + 1) h; omega⟩

private def integer_pairing (s t : T) : ℤ := Classical.choose (exists_between_successive_iterates z hz s t)

private lemma integer_pairing_bounds (s t : T) :
    order_iso_zpow_apply z (integer_pairing z hz s t) s ≤ t ∧ t < order_iso_zpow_apply z (integer_pairing z hz s t + 1) s :=
  Classical.choose_spec (exists_between_successive_iterates z hz s t)

private lemma integer_pairing_eq_of_bounds {s t : T} {n : ℤ} (h1 : order_iso_zpow_apply z n s ≤ t)
    (h2 : t < order_iso_zpow_apply z (n + 1) s) : integer_pairing z hz s t = n := by
  obtain ⟨h3, h4⟩ := integer_pairing_bounds z hz s t
  have hm := strict_mono_order_iso_zpow z hz s
  have ha : n < integer_pairing z hz s t + 1 := hm.lt_iff_lt.1 (h1.trans_lt h4)
  have hb : integer_pairing z hz s t < n + 1 := hm.lt_iff_lt.1 (h3.trans_lt h2)
  omega

private lemma integer_pairing_zpow (s t : T) (a b : ℤ) :
    integer_pairing z hz (order_iso_zpow_apply z a s) (order_iso_zpow_apply z b t) = integer_pairing z hz s t + b - a := by
  obtain ⟨h1, h2⟩ := integer_pairing_bounds z hz s t
  apply integer_pairing_eq_of_bounds
  · rw [← order_iso_zpow_apply_add, show integer_pairing z hz s t + b - a + a = b + integer_pairing z hz s t by ring,
      order_iso_zpow_apply_add, order_iso_zpow_le_iff]
    exact h1
  · rw [← order_iso_zpow_apply_add, show integer_pairing z hz s t + b - a + 1 + a = b + (integer_pairing z hz s t + 1)
      by ring, order_iso_zpow_apply_add, order_iso_zpow_lt_iff]
    exact h2

private lemma integer_pairing_invariant {g : T → T} (hg : StrictMono g) (h_ne_zero_105 : ∀ t, g (z t) = z (g t))
    (s t : T) : integer_pairing z hz (g s) (g t) = integer_pairing z hz s t := by
  obtain ⟨h1, h2⟩ := integer_pairing_bounds z hz s t
  apply integer_pairing_eq_of_bounds
  · rw [← commute_order_iso_zpow z h_ne_zero_105]
    exact hg.monotone h1
  · rw [← commute_order_iso_zpow z h_ne_zero_105]
    exact hg h2

private lemma integer_pairing_on_fundamental_interval {b s t : T} (hs : b ≤ s ∧ s < z b) (ht : b ≤ t ∧ t < z b) :
    integer_pairing z hz s t = if s ≤ t then 0 else -1 := by
  split_ifs with h
  · apply integer_pairing_eq_of_bounds
    · rwa [order_iso_zpow_zero]
    · rw [zero_add, order_iso_zpow_one_apply]
      exact ht.2.trans_le (z.monotone hs.1)
  · replace h := not_le.mp h
    apply integer_pairing_eq_of_bounds
    · rw [← order_iso_zpow_le_iff z 1, ← order_iso_zpow_apply_add, add_neg_cancel, order_iso_zpow_zero,
        order_iso_zpow_one_apply]
      exact hs.2.le.trans (z.monotone ht.1)
    · rwa [neg_add_cancel, order_iso_zpow_zero]

private def complex_pair_distance (s t : T) : ℝ := ((integer_pairing z hz s t : ℝ) - integer_pairing z hz t s) / 2

private def reduce (b t : T) : T := order_iso_zpow_apply z (-integer_pairing z hz b t) t

private lemma reduce_bounds (b t : T) : b ≤ reduce z hz b t ∧ reduce z hz b t < z b := by
  obtain ⟨h1, h2⟩ := integer_pairing_bounds z hz b t
  have ht : order_iso_zpow_apply z (integer_pairing z hz b t) (reduce z hz b t) = t := by
    rw [reduce, ← order_iso_zpow_apply_add, add_neg_cancel, order_iso_zpow_zero]
  set n := integer_pairing z hz b t
  rw [← ht, order_iso_zpow_le_iff] at h1
  rw [← ht, order_iso_zpow_apply_add, order_iso_zpow_lt_iff, order_iso_zpow_one_apply] at h2
  exact ⟨h1, h2⟩

private lemma pairing_reduction_formula (b s t : T) : complex_pair_distance z hz s t =
    order_weight (reduce z hz b s) (reduce z hz b t) / 2 + integer_pairing z hz b t - integer_pairing z hz b s := by
  have hs : s = order_iso_zpow_apply z (integer_pairing z hz b s) (reduce z hz b s) := by
    rw [reduce, ← order_iso_zpow_apply_add, add_neg_cancel, order_iso_zpow_zero]
  have ht : t = order_iso_zpow_apply z (integer_pairing z hz b t) (reduce z hz b t) := by
    rw [reduce, ← order_iso_zpow_apply_add, add_neg_cancel, order_iso_zpow_zero]
  have hst := integer_pairing_zpow z hz (reduce z hz b s) (reduce z hz b t)
    (integer_pairing z hz b s) (integer_pairing z hz b t)
  have polynomial_criterion_of_level_bounds := integer_pairing_zpow z hz (reduce z hz b t) (reduce z hz b s)
    (integer_pairing z hz b t) (integer_pairing z hz b s)
  rw [← hs, ← ht] at hst
  rw [← hs, ← ht] at polynomial_criterion_of_level_bounds
  have h1 := integer_pairing_on_fundamental_interval z hz (reduce_bounds z hz b s) (reduce_bounds z hz b t)
  have h2 := integer_pairing_on_fundamental_interval z hz (reduce_bounds z hz b t) (reduce_bounds z hz b s)
  unfold complex_pair_distance
  rw [hst, polynomial_criterion_of_level_bounds, h1, h2]
  unfold order_weight
  push_cast
  split_ifs <;> first | (exfalso; order) | ring

end h_arg_10285

theorem complex_order_sum_bound : arithmetic_condition_7 := by
  intro hP T _ z hz
  refine ⟨complex_pair_distance z hz, ⟨fun s t => ?_, fun r s t => ?_, ?_⟩, fun s t => ?_, ?_⟩
  · unfold complex_pair_distance
    ring
  · unfold triangle_defect
    rw [pairing_reduction_formula z hz r r s, pairing_reduction_formula z hz r s t, pairing_reduction_formula z hz r t r]
    have h := abs_cyclic_sign_sum_le_one (reduce z hz r r) (reduce z hz r s) (reduce z hz r t)
    rw [show order_weight (reduce z hz r r) (reduce z hz r s) / 2 + integer_pairing z hz r s -
        integer_pairing z hz r r + (order_weight (reduce z hz r s) (reduce z hz r t) / 2 +
        integer_pairing z hz r t - integer_pairing z hz r s) + (order_weight (reduce z hz r t)
        (reduce z hz r r) / 2 + integer_pairing z hz r r - integer_pairing z hz r t) =
        (order_weight (reduce z hz r r) (reduce z hz r s) + order_weight (reduce z hz r s)
        (reduce z hz r t) + order_weight (reduce z hz r t) (reduce z hz r r)) / 2 by ring,
      abs_div, abs_two]
    linarith
  · intro k x v wed_100
    cases k with
    | zero => simp
    | succ k =>
      set b := x 0
      have hR : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, wed_100, Complex.zero_re]
      have hI : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, wed_100, Complex.zero_im]
      have hc : ∀ i j, complex_pair_distance z hz (x i) (x j) * (v i).re * (v j).im =
          order_weight (reduce z hz b (x i)) (reduce z hz b (x j)) * (v i).re * (v j).im / 2 +
            (v i).re * ((integer_pairing z hz b (x j) : ℝ) * (v j).im) -
            (integer_pairing z hz b (x i) : ℝ) * (v i).re * (v j).im := by
        intro i j
        rw [pairing_reduction_formula z hz b]
        ring
      have h1 : ∑ i, ∑ j, (v i).re * ((integer_pairing z hz b (x j) : ℝ) * (v j).im) = 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hR, zero_mul]
      have h2 : ∑ i, ∑ j, (integer_pairing z hz b (x i) : ℝ) * (v i).re * (v j).im = 0 := by
        simp_rw [← Finset.mul_sum, hI, mul_zero, Finset.sum_const_zero]
      simp_rw [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [h1, h2, add_zero, sub_zero, abs_div, abs_two]
      have h := abs_order_sign_sum_le_sq hP (fun i => reduce z hz b (x i)) v wed_100
      linarith
  · unfold complex_pair_distance
    have h1 := integer_pairing_zpow z hz s t 0 1
    have h2 := integer_pairing_zpow z hz t s 1 0
    simp only [order_iso_zpow_zero, order_iso_zpow_one_apply] at h1 h2
    rw [h1, h2]
    push_cast
    ring
  · intro g hg h_ne_zero_105 s t
    unfold complex_pair_distance
    rw [integer_pairing_invariant z hz hg h_ne_zero_105 s t, integer_pairing_invariant z hz hg h_ne_zero_105 t s]

end w_arith.PolynomialLinearAlgebra_1.Order
