import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace add_order_number_field_height_condition

open w_arith.PolyValuations

theorem mul_103 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [sum_109, ← WithZero.coe_mul, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
  ring

theorem sum_compl_coordinates_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : sum_109 (x ^ n) = n * sum_109 x := by
  induction n with
  | zero => simp [sum_109]; rfl
  | succ n ih =>
    rw [pow_succ, mul_103 (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem order_ge_of_valuation_le {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h_le_2154 : eta_100 x = 0) (h_loc_8379 : eta_100 y = 0)
    (h : x ≤ y) : sum_109 y ≤ sum_109 x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h_le_2154 h_loc_8379
  simp only [sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · linarith
  · linarith [h.2]

theorem map_four_term_expression {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    f (four_term_expression u) = four_term_expression (f ∘ u) := by
  simp [four_term_expression, theta_quartic_addition_formula, map_ofNat]

end add_order_number_field_height_condition

theorem add_order_number_field_height_condition : number_field_height_condition_1 := by
  intro h_mem_1949 h_loc_9731 L _ _ N a hN hC hg hM hP
  obtain ⟨hsum, eva_108, hoff⟩ := hP
  have ha : ∀ i, a i ≠ 0 := fun i h => eva_108 i (by simp [h]; omega)
  have key := h_mem_1949 L (fun i => a i ^ N) hC hg hsum eva_108 hoff ?_ ?_
  · obtain ⟨j, hj⟩ := h_loc_9731 _ _ key
    refine ⟨j, ?_⟩
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_zero, add_order_number_field_height_condition.map_four_term_expression]
    exact hj
  · obtain ⟨i, j, h⟩ := hM
    exact ⟨i, j, by rw [← div_pow]; exact h.pow (by omega)⟩
  · intro v wed_100 _ i
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (a i ^ N))
    have hle : v (a i ^ N) ≤ v (a m ^ N) := hm ▸ Finset.le_sup (f := fun i => v (a i ^ N))
      (Finset.mem_univ i)
    have height_cons_one_le_sum : ∀ k, v (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).mpr (ha k)
    have h1 := add_order_number_field_height_condition.order_ge_of_valuation_le (by rw [map_pow]; exact pow_ne_zero _ (height_cons_one_le_sum i))
      (by rw [map_pow]; exact pow_ne_zero _ (height_cons_one_le_sum m)) (wed_100.1 _) (wed_100.1 _) hle
    rw [map_pow, map_pow, add_order_number_field_height_condition.sum_compl_coordinates_pow (height_cons_one_le_sum i), add_order_number_field_height_condition.sum_compl_coordinates_pow (height_cons_one_le_sum m)] at h1
    have he : valuation_pow_degree_le_of_total_degree_le v (fun i => a i ^ N) i =
        N * (PolyValuations.sum_109 (v (a i)) - PolyValuations.sum_109 (v (a m))) := by
      show PolyValuations.sum_109 (v (a i ^ N)) - PolyValuations.sum_109 (Finset.univ.sup fun k => v (a k ^ N)) = _
      rw [hm, map_pow, map_pow, add_order_number_field_height_condition.sum_compl_coordinates_pow (height_cons_one_le_sum i), add_order_number_field_height_condition.sum_compl_coordinates_pow (height_cons_one_le_sum m)]
      ring
    have hN' : (7 : ℤ) ≤ N := by exact_mod_cast hN
    have hd : 0 ≤ PolyValuations.sum_109 (v (a i)) - PolyValuations.sum_109 (v (a m)) := by nlinarith
    show valuation_pow_degree_le_of_total_degree_le v (fun i => a i ^ N) i = 0 ∨ 7 ≤ valuation_pow_degree_le_of_total_degree_le v (fun i => a i ^ N) i
    rw [he]
    rcases hd.eq_or_lt with h | h
    · left; rw [← h, mul_zero]
    · right; nlinarith

end w_arith.PlaneOctic_1
