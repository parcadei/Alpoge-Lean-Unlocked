import Mathlib
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.FilteredValuationUnit
variable {K ι T : Type} [Field K] [Fintype ι] [AddCommGroup T] {v : AbsoluteValue K ℝ} {r r' : ℝ} {s t : K}

def normalized_inverse_data_of_eval (l : (Fin 2 → ι) × (Fin 2 → ι) → K) (y z : ι → K) : K := ∑ q, l q * ((∏ s, y (q.1 s)) * ∏ s, z (q.2 s))
theorem normalized_eval_smul_smul (l : (Fin 2 → ι) × (Fin 2 → ι) → K) (c d : K) (y z : ι → K) : normalized_inverse_data_of_eval l (c • y) (d • z) = c ^ 2 * d ^ 2 * normalized_inverse_data_of_eval l y z := by
  simp only [normalized_inverse_data_of_eval, Finset.mul_sum, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun q _ => by ring
theorem scaled_det_eq_of_mem_span (h : v s ≤ r) (h' : v t ≤ r') : v (s * t) ≤ r * r' := (v.map_mul s t).trans_le (mul_le_mul h h' (v.nonneg t) ((v.nonneg s).trans h))

variable (nonarchimedean_sum_le_one_mul : IsNonarchimedean v)
include nonarchimedean_sum_le_one_mul
theorem ad (h : v s ≤ r) (h' : v t ≤ r) : v (s + t) ≤ r := (nonarchimedean_sum_le_one_mul s t).trans (max_le h h')
theorem exists_subst_hom_preserving_constant (h : v s ≤ r) (h' : v t ≤ r) : v (s - t) ≤ r := sub_eq_add_neg s t ▸ ad nonarchimedean_sum_le_one_mul h ((v.map_neg t).trans_le h')
theorem bounded_doubled_coordinates (h : v s = 1) (h' : v (t - s) ≤ r) (r1 : r < 1) : v t = 1 := le_antisymm (sub_add_cancel t s ▸ ad nonarchimedean_sum_le_one_mul (h'.trans r1.le) h.le) (not_lt.1 fun q =>
  (max_lt q r1).not_ge (h ▸ sub_sub_cancel t s ▸ exists_subst_hom_preserving_constant nonarchimedean_sum_le_one_mul (le_max_left _ _) (h'.trans (le_max_right _ _))))
theorem pairing_bound_of_geometric_decay {M : Type} [Fintype M] {l : M × M → K} {u w : M → K} (hl : ∀ q, v (l q) ≤ 1) (tendsto_inv_pow_at_top_zero : 0 ≤ r * r') (hu : ∀ m, v (u m) ≤ r) (hw : ∀ m, v (w m) ≤ r') :
    v (∑ q, l q * (u q.1 * w q.2)) ≤ r * r' :=
  Finset.sum_induction _ (v · ≤ r * r') (fun _ _ => ad nonarchimedean_sum_le_one_mul) (by simpa using tendsto_inv_pow_at_top_zero) fun q _ => (scaled_det_eq_of_mem_span (hl q) (scaled_det_eq_of_mem_span (hu _) (hw _))).trans_eq (one_mul _)

theorem abs_val_form_le {l : (Fin 2 → ι) × (Fin 2 → ι) → K} (hl : ∀ q, v (l q) ≤ 1) {y z e : ι → K} (he : ∀ i, v (e i) ≤ 1) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (r1 : r ≤ 1) (hy : ∀ i, v (y i - e i) ≤ r) (hz : ∀ i, v (z i - e i) ≤ r) :
    v (normalized_inverse_data_of_eval l y z) ≤ 1 ∧ v (normalized_inverse_data_of_eval l y z - normalized_inverse_data_of_eval l e z) ≤ r ∧ v (normalized_inverse_data_of_eval l y z - normalized_inverse_data_of_eval l y e) ≤ r ∧ v (normalized_inverse_data_of_eval l y z - normalized_inverse_data_of_eval l y e - normalized_inverse_data_of_eval l e z + normalized_inverse_data_of_eval l e e) ≤ r * r := by
  have a : ∀ {y : ι → K}, (∀ i, v (y i - e i) ≤ r) → (∀ m : Fin 2 → ι, v (∏ s, y (m s)) ≤ 1) ∧ ∀ m : Fin 2 → ι, v (∏ s, y (m s) - ∏ s, e (m s)) ≤ r := fun {y} h => by
    have b : ∀ i, v (y i) ≤ 1 := fun i => sub_add_cancel (y i) (e i) ▸ ad nonarchimedean_sum_le_one_mul ((h i).trans r1) (he i)
    simp only [Fin.prod_univ_two]
    refine ⟨fun m => (scaled_det_eq_of_mem_span (b _) (b _)).trans_eq (one_mul _), fun m => ?_⟩
    rw [show y (m 0) * y (m 1) - e (m 0) * e (m 1) = y (m 0) * (y (m 1) - e (m 1)) + e (m 1) * (y (m 0) - e (m 0)) by ring]
    exact ad nonarchimedean_sum_le_one_mul ((scaled_det_eq_of_mem_span (b _) (h _)).trans_eq (one_mul _)) ((scaled_det_eq_of_mem_span (he _) (h _)).trans_eq (one_mul _))
  refine ⟨(pairing_bound_of_geometric_decay nonarchimedean_sum_le_one_mul hl (by simp) (a hy).1 (a hz).1).trans_eq (one_mul _), le_trans (congrArg v ?_).le ((pairing_bound_of_geometric_decay nonarchimedean_sum_le_one_mul hl (by simpa) (a hy).2 (a hz).1).trans_eq (mul_one _)),
    le_trans (congrArg v ?_).le ((pairing_bound_of_geometric_decay nonarchimedean_sum_le_one_mul hl (by simpa) (a hy).1 (a hz).2).trans_eq (one_mul _)), le_trans (congrArg v ?_).le (pairing_bound_of_geometric_decay nonarchimedean_sum_le_one_mul hl (by positivity) (a hy).2 (a hz).2)⟩ <;>
  · simp only [normalized_inverse_data_of_eval, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring

theorem prime_specialization_of_uniformizer {x : T → ι → K} {L : ι × ι → (Fin 2 → ι) × (Fin 2 → ι) → K} {n : ℕ} {a b : T} (ne : ∀ a, x a ≠ 0)
    (add : ∀ a b, ∃ c : K, ∀ q, normalized_inverse_data_of_eval (L q) (x a) (x b) = c * (x (a + b) q.1 * x (a - b) q.2)) (hL : ∀ q j, v (L q j) ≤ 1)
    (g_of_lefschetz_and_symmetric_operators : ∀ a, (⨆ i, v (x a i)) ^ 4 ≤ ⨆ q, v (normalized_inverse_data_of_eval (L q) (x a) (x a))) (valuation_nat_cast_eq_one_of_ne_zero : v n = 1) (hn : n • (a - b) = 0)
    (cg : ∀ i j, v (x a i * x b j - x a j * x b i) < (⨆ i, v (x a i)) * ⨆ i, v (x b i)) : ∃ c : K, c ≠ 0 ∧ x (a - b) = c • x 0 := by
  have : Nonempty ι := (Function.ne_iff.1 (ne 0)).nonempty
  let P : T → (ι → K) → Prop := fun a y => ∃ c : K, c ≠ 0 ∧ y = c • x a
  have base_bound_of_witness : ∀ a, P a (x a) := fun a => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have add_lt_of_lt_1 : ∀ {a b y z s t}, P a y → P b z → P (a + b) s → P (a - b) t → ∃ c : K, ∀ k l, normalized_inverse_data_of_eval (L (k, l)) y z = c * s k * t l := by
    rintro a b _ _ _ _ ⟨c1, -, rfl⟩ ⟨c2, -, rfl⟩ ⟨curve_point_vanishing_of_fiber_hypotheses, polynomial_bound_by_sixth_power, rfl⟩ ⟨integer_ring_criterion_of_saturation, eight_mul_sq_le_add_three_cube, rfl⟩
    obtain ⟨c, h⟩ := add a b
    refine ⟨c1 ^ 2 * c2 ^ 2 * c / (curve_point_vanishing_of_fiber_hypotheses * integer_ring_criterion_of_saturation), fun k l => ?_⟩
    simp only [normalized_eval_smul_smul, h, Pi.smul_apply, smul_eq_mul]
    field_simp
  have le : ∀ a i, v (x a i) ≤ ⨆ i, v (x a i) := fun a => Finite.le_ciSup fun i => v (x a i)
  have zero_free_polydisc_iff_ring_bifiltration : ∀ a, 0 < ⨆ i, v (x a i) := fun a => (Function.ne_iff.1 (ne a)).elim fun i h => (v.pos h).trans_le (le a i)
  have galois_valuation_estimate : ∀ a j, v (x a j) = ⨆ i, v (x a i) → ∃ y, P a y ∧ y j = 1 ∧ (∀ i, v (y i) ≤ 1 ∧ x a i = x a j * y i) ∧ ∃ k l, 1 ≤ v (normalized_inverse_data_of_eval (L (k, l)) y y) := fun a j h => by
    have p := h ▸ zero_free_polydisc_iff_ring_bifiltration a
    have eventually_eq_of_equal_invariants := v.pos_iff.1 p
    obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite (f := fun q => v (normalized_inverse_data_of_eval (L q) (x a) (x a)))
    refine ⟨(x a j)⁻¹ • x a, ⟨_, inv_ne_zero eventually_eq_of_equal_invariants, rfl⟩, inv_mul_cancel₀ eventually_eq_of_equal_invariants, fun i => ⟨?_, (mul_inv_cancel_left₀ eventually_eq_of_equal_invariants _).symm⟩, q.1, q.2, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_one₀ p, h]
      exact le a i
    · rw [normalized_eval_smul_smul, ← pow_add, map_mul, map_pow, map_inv₀, inv_pow, one_le_inv_mul₀ (pow_pos p _), h]
      exact (g_of_lefschetz_and_symmetric_operators a).trans_eq hq.symm
  obtain ⟨o, ho⟩ := exists_eq_ciSup_of_finite (f := fun i => v (x 0 i))
  obtain ⟨e, e0, sum_range_double_even_odd, he, k₀, l₀, g₀⟩ := galois_valuation_estimate 0 o ho
  replace he := fun i => (he i).1
  have z : ∀ {r : ℝ} (y : ι → K), 0 ≤ r → ∀ i, v (y i - y i) ≤ r := fun y h i => by simpa using h
  have homogeneous_relation_matrix : ∀ y : ι → K, (∀ i, v (y i) < 1) → ∃ j, ∀ i, v (y i) ≤ v (y j) := fun y _ => Finite.exists_max fun i => v (y i)
  obtain ⟨p, pp, chart_linear_comp_eq_transition, hp⟩ : ∃ p, P (a - b) p ∧ p o = 1 ∧ ∀ i, v (p i - e i) < 1 := by
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => v (x b i))
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => v (x a i))
    have eval_tensor_polynomial : v (x a j) = ⨆ i, v (x a i) := (le a j).antisymm (not_lt.1 fun q => by
      have c := (nonarchimedean_sum_le_one_mul _ _).trans_lt (max_lt (cg i j) ((scaled_det_eq_of_mem_span le_rfl (le b i)).trans_lt (mul_lt_mul_of_pos_right q (zero_free_polydisc_iff_ring_bifiltration b))))
      rw [sub_add_cancel, map_mul, hi, hj] at c
      exact c.false)
    obtain ⟨α, pα, -, hα, k, l, g⟩ := galois_valuation_estimate a j eval_tensor_polynomial
    obtain ⟨β, pβ, -, hβ, -⟩ := galois_valuation_estimate b j hj
    have d : ∀ i, v (β i - α i) < 1 := fun i => by
      have c := cg j i
      rwa [(hα i).2, (hβ i).2, ← eval_tensor_polynomial, ← hj, show x a j * (x b j * β i) - x a j * α i * x b j = x a j * x b j * (β i - α i) by ring, map_mul, map_mul,
        mul_lt_iff_lt_one_right (mul_pos (eval_tensor_polynomial ▸ zero_free_polydisc_iff_ring_bifiltration a) (hj ▸ zero_free_polydisc_iff_ring_bifiltration b))] at c
    obtain ⟨m, hm⟩ := homogeneous_relation_matrix _ d
    obtain ⟨c, hc⟩ := add_lt_of_lt_1 pα pα (base_bound_of_witness _) (sub_self a ▸ e0)
    obtain ⟨c', hc'⟩ := add_lt_of_lt_1 pα pβ (base_bound_of_witness _) (base_bound_of_witness _)
    have D := fun l => (abs_val_form_le nonarchimedean_sum_le_one_mul (hL (k, l)) (fun i => (hα i).1) (v.nonneg _) (d m).le (z α (v.nonneg _)) hm).2.2.1
    have D1 := (abs_val_form_le nonarchimedean_sum_le_one_mul (hL (k, o)) (fun i => (hα i).1) le_rfl zero_le_one (z α le_rfl) (z α le_rfl)).1
    simp only [hc, hc', sum_range_double_even_odd, mul_one] at D D1 g
    have Do := D o
    rw [sum_range_double_even_odd, mul_one] at Do
    have u := bounded_doubled_coordinates nonarchimedean_sum_le_one_mul (D1.antisymm (g.trans ((scaled_det_eq_of_mem_span le_rfl (he l)).trans_eq (mul_one _)))) Do (d m)
    have u0 := v.pos_iff.1 (one_pos.trans_eq u.symm)
    have u1 := right_ne_zero_of_mul u0
    refine ⟨(x (a - b) o)⁻¹ • x (a - b), ⟨_, inv_ne_zero u1, rfl⟩, inv_mul_cancel₀ u1, fun i => lt_of_le_of_lt (le_trans (le_of_eq ?_) (exists_subst_hom_preserving_constant nonarchimedean_sum_le_one_mul (D i) ((scaled_det_eq_of_mem_span Do (he i)).trans_eq (mul_one _)))) (d m)⟩
    rw [← one_mul (v _), ← u, ← map_mul, Pi.smul_apply, smul_eq_mul]
    congr 1
    field_simp
    ring
  obtain ⟨m, hm⟩ := homogeneous_relation_matrix _ hp
  obtain ⟨r, hr⟩ : ∃ r, v (p m - e m) = r := ⟨_, rfl⟩
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := hr ▸ v.nonneg _
  have r1 : r < 1 := hr ▸ hp m
  rw [hr] at hm
  obtain ⟨c₀, h₀⟩ := add_lt_of_lt_1 e0 e0 ((add_zero (0 : T)).symm ▸ e0) ((sub_zero (0 : T)).symm ▸ e0)
  have u₀ : v c₀ = 1 := le_antisymm (by simpa [h₀, sum_range_double_even_odd] using (abs_val_form_le nonarchimedean_sum_le_one_mul (hL (o, o)) he tendsto_inv_pow_at_top_zero r1.le (z e tendsto_inv_pow_at_top_zero) (z e tendsto_inv_pow_at_top_zero)).1)
    (g₀.trans (h₀ k₀ l₀ ▸ (scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span le_rfl (he _)) (he _)).trans_eq (by simp)))
  have key : ∀ j : ℕ, ∃ y, P (j • (a - b)) y ∧ y o = 1 ∧ ∀ i, v (y i - e i - j * (p i - e i)) ≤ r * r := fun j => by
    induction j with
    | zero => exact ⟨e, (zero_nsmul (a - b)).symm ▸ e0, sum_range_double_even_odd, fun i => by simpa using mul_self_nonneg r⟩
    | succ j ih =>
      obtain ⟨y, filtered_coefficient_height_estimate, yo, hy⟩ := ih
      have hy' : ∀ i, v (y i - e i) ≤ r := fun i => sub_add_cancel (y i - e i) (j * (p i - e i)) ▸
        ad nonarchimedean_sum_le_one_mul ((hy i).trans (mul_le_of_le_one_left tendsto_inv_pow_at_top_zero r1.le)) ((scaled_det_eq_of_mem_span (IsNonarchimedean.apply_natCast_le_one_of_isNonarchimedean (by simp) v.map_one nonarchimedean_sum_le_one_mul) (hm i)).trans_eq (one_mul _))
      obtain ⟨μ, hμ⟩ := add_lt_of_lt_1 filtered_coefficient_height_estimate e0 ((add_zero (j • (a - b))).symm ▸ filtered_coefficient_height_estimate) ((sub_zero (j • (a - b))).symm ▸ filtered_coefficient_height_estimate)
      obtain ⟨ν, hν⟩ := add_lt_of_lt_1 e0 pp ((zero_add (a - b)).symm ▸ pp) (base_bound_of_witness _)
      obtain ⟨κ, hκ⟩ := add_lt_of_lt_1 filtered_coefficient_height_estimate pp (base_bound_of_witness _) (base_bound_of_witness _)
      have D := fun i => (abs_val_form_le nonarchimedean_sum_le_one_mul (hL (i, o)) he tendsto_inv_pow_at_top_zero r1.le hy' hm).2
      have D' := (abs_val_form_le nonarchimedean_sum_le_one_mul (hL (o, o)) he tendsto_inv_pow_at_top_zero r1.le hy' (z e tendsto_inv_pow_at_top_zero)).2.1
      have Do := D o
      simp only [hμ, hν, hκ, h₀, yo, sum_range_double_even_odd, chart_linear_comp_eq_transition, mul_one] at D D' Do
      have u := bounded_doubled_coordinates nonarchimedean_sum_le_one_mul (bounded_doubled_coordinates nonarchimedean_sum_le_one_mul u₀ D' r1) Do.2.1 r1
      have u1 := right_ne_zero_of_mul (left_ne_zero_of_mul (v.pos_iff.1 (one_pos.trans_eq u.symm)))
      rw [succ_nsmul]
      refine ⟨_ • x _, ⟨_, inv_ne_zero u1, rfl⟩, inv_mul_cancel₀ u1, fun i => le_trans (le_of_eq ?_)
        (ad nonarchimedean_sum_le_one_mul (exists_subst_hom_preserving_constant nonarchimedean_sum_le_one_mul (exists_subst_hom_preserving_constant nonarchimedean_sum_le_one_mul (exists_subst_hom_preserving_constant nonarchimedean_sum_le_one_mul (D i).2.2 ((scaled_det_eq_of_mem_span Do.2.2 (he i)).trans_eq (mul_one _))) (scaled_det_eq_of_mem_span Do.2.1 (hy' i))) (scaled_det_eq_of_mem_span Do.1 (hm i))) ((scaled_det_eq_of_mem_span u.le (hy i)).trans_eq (one_mul _)))⟩
      rw [← one_mul (v _), ← u, ← map_mul, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
      congr 1
      field_simp
      ring
  obtain ⟨y, ⟨c, c0, rfl⟩, yo, hy⟩ := key n
  obtain ⟨c', h_loc_2249, rfl⟩ := e0
  obtain ⟨d, d0, rfl⟩ := pp
  rw [hn] at yo hy
  obtain rfl : c = c' := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one yo) (yo.trans sum_range_double_even_odd.symm)
  have q := hy m
  rw [sub_self, zero_sub, v.map_neg, map_mul, valuation_nat_cast_eq_one_of_ne_zero, one_mul, hr] at q
  have q' : d • x (a - b) = c • x 0 := funext fun i => sub_eq_zero.1 (v.nonpos_iff.1 ((hm i).trans (by nlinarith)))
  exact ⟨d⁻¹ * c, mul_ne_zero (inv_ne_zero d0) c0, by rw [mul_smul, ← q', inv_smul_smul₀ d0]⟩
end CanonicalHeights_1.P.FilteredValuationUnit
