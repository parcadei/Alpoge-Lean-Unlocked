import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace intermediate_valuation_property_holds_1

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_le_coordinate_bound (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) : w (b i) ≤ n746359 w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem valuation_max_four_eq (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨valuation_le_coordinate_bound w b 0, valuation_le_coordinate_bound w b 1⟩, valuation_le_coordinate_bound w b 2, valuation_le_coordinate_bound w b 3⟩

theorem valuation_max_pos_of_generic (w : Valuation F Γ) (b : Fin 4 → F) (h : ∀ i, b i ≠ 0) : 0 < n746359 w b :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (h 0)) (valuation_le_coordinate_bound w b 0)

theorem polynomial_reduction_of_local_bounds (w : Valuation F Γ) {x y : F} {N : Γ} (hm : max (w x) (w y) = N)
    (hs : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  by_contra hc
  rcases lt_or_eq_of_le hx with hx' | hx'
  · have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h <;> rw [h] at hm
      · exact absurd hm (ne_of_lt hx')
      · exact hm
    have h_loc_9582 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ h_loc_9582, map_pow, hy'] at hs
    exact lt_irrefl _ hs
  · have hy' : w y < N := lt_of_le_of_ne hy fun h => hc ⟨hx', h⟩
    have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_loc_9582, map_pow, hx'] at hs
    exact lt_irrefl _ hs

end intermediate_valuation_property_holds_1

namespace intermediate_valuation_property_holds_1
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def derivation_quadruple_valuation_bound (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)

theorem valuation_size_transform (w : Valuation F Γ) (b : Fin 4 → F) : n746359 w (exi_116 b) = n746359 w b := by
  rw [valuation_max_four_eq, valuation_max_four_eq]; simp [exi_116, max_comm]

theorem regularity_pair_dichotomy (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (eva_108 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : measure_regular_on D w δ b) :
    (max (w (b 0)) (w (b 1)) < n746359 w b ∧ w (b 2) = n746359 w b ∧ w (b 3) = n746359 w b) ∨
    ((∀ i, w (b i) = n746359 w b) ∧ w (exi_101 D b 0 1) < derivation_quadruple_valuation_bound D w b ∧ w (exi_101 D b 2 3) < derivation_quadruple_valuation_bound D w b) := by
  have hN := valuation_max_pos_of_generic w b eva_108
  have h_loc_9978 : (0 : Γ) < n746359 w b ^ 8 := pow_pos hN 8
  have hbe : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -heq
  unfold measure_regular_on at h
  split_ifs at h with hem
  · left
    have hm : max (w (b 0)) (w (b 1)) < n746359 w b := by
      rwa [e721402, div_lt_one₀ hN] at hem
    have h23 : max (w (b 2)) (w (b 3)) = n746359 w b := by
      rw [valuation_max_four_eq w b] at hm ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h' | h' <;>
        rw [h'] at hm ⊢
      · exact absurd hm (lt_irrefl _)
    have hs : w (b 2 ^ 8 - b 3 ^ 8) < n746359 w b ^ 8 := by
      rw [hbe]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le (by norm_num))
    exact ⟨hm, polynomial_reduction_of_local_bounds w h23 hs⟩
  · right
    obtain ⟨h_arg_8504, hnb, hnn, -⟩ := h
    have h_lt_1247 : max (w (b 0)) (w (b 1)) = n746359 w b := by
      refine le_antisymm (max_le (valuation_le_coordinate_bound w b 0) (valuation_le_coordinate_bound w b 1)) ?_
      rw [e721402, div_lt_one₀ hN] at hem
      exact not_lt.1 hem
    have h_le_6046 : max (w (b 2)) (w (b 3)) = n746359 w b := by
      rw [e721402, valuation_size_transform, div_eq_one_iff_eq (ne_of_gt hN)] at h_arg_8504
      rw [← h_arg_8504]; simp [exi_116]
    have hs : w (b 0 ^ 8 - b 1 ^ 8) < n746359 w b ^ 8 := by
      rwa [o097893, div_lt_one₀ h_loc_9978] at hnb
    have hs' : w (b 2 ^ 8 - b 3 ^ 8) < n746359 w b ^ 8 := by rwa [hbe]
    obtain ⟨h0, h1⟩ := polynomial_reduction_of_local_bounds w h_lt_1247 hs
    obtain ⟨h2, h3⟩ := polynomial_reduction_of_local_bounds w h_le_6046 hs'
    refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
    have hN2 : (0 : Γ) < n746359 w b ^ 2 := pow_pos hN 2
    rw [o153732, f670928, div_lt_div_iff_of_pos_right hN2, max_lt_iff] at hnn
    exact hnn

end intermediate_valuation_property_holds_1

namespace intermediate_valuation_property_holds_1
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_wronskian_swap (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (exi_101 D a j i) = w (exi_101 D a i j) := by
  rw [← Valuation.map_neg]; congr 1; simp only [exi_101]; ring

theorem transfer (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0) (hw : ∀ x, w (c x) = 1)
    (hb : ∀ x, b x = c x * a (σ x)) :
    (∀ x, w (b x) = w (a (σ x))) ∧ (∀ x y, w (exi_101 D b x y) = w (exi_101 D a (σ x) (σ y))) ∧
      n746359 w b = n746359 w a ∧ derivation_quadruple_valuation_bound D w b = derivation_quadruple_valuation_bound D w a := by
  have h1 : ∀ x, w (b x) = w (a (σ x)) := fun x => by rw [hb, map_mul, hw, one_mul]
  have h2 : ∀ x y, w (exi_101 D b x y) = w (exi_101 D a (σ x) (σ y)) := fun x y => by
    have : exi_101 D b x y = c x * c y * exi_101 D a (σ x) (σ y) := by
      simp only [exi_101, hb, Derivation.leibniz, hc, smul_eq_mul]; ring
    rw [this, map_mul, map_mul, hw, hw, one_mul, one_mul]
  refine ⟨h1, h2, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact Finset.sup_le fun x _ => (h1 x).symm ▸ valuation_le_coordinate_bound w a (σ x)
  · refine Finset.sup_le fun y _ => ?_
    obtain ⟨x, rfl⟩ := hσ y
    exact (h1 x) ▸ valuation_le_coordinate_bound w b x
  · refine Finset.sup_le fun q _ => ?_
    rw [h2]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨x, hx⟩ := hσ q.1
    obtain ⟨y, hy⟩ := hσ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (x, y))
    simp only at this
    rw [h2, hx, hy] at this
    exact this

theorem derivation_bound_unit_perm (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0)
    (hw : ∀ x, w (c x) = 1) (hb : ∀ x, b x = c x * a (σ x))
    (eva_108 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : measure_regular_on D w δ b) :
    (w (a (σ 0)) < n746359 w a ∧ w (a (σ 1)) < n746359 w a ∧ w (a (σ 2)) = n746359 w a ∧
      w (a (σ 3)) = n746359 w a) ∨
    ((∀ i, w (a i) = n746359 w a) ∧ w (exi_101 D a (σ 0) (σ 1)) < derivation_quadruple_valuation_bound D w a ∧
      w (exi_101 D a (σ 1) (σ 0)) < derivation_quadruple_valuation_bound D w a ∧ w (exi_101 D a (σ 2) (σ 3)) < derivation_quadruple_valuation_bound D w a ∧
      w (exi_101 D a (σ 3) (σ 2)) < derivation_quadruple_valuation_bound D w a) := by
  obtain ⟨h1, h2, h3, h4⟩ := transfer D w a b σ hσ c hc hw hb
  rcases regularity_pair_dichotomy D w δ b eva_108 heq h with ⟨hm, hb2, h_mem_2364⟩ | ⟨szp_100, hp, hq⟩
  · left
    rw [max_lt_iff, h1, h1, h3] at hm
    rw [h1, h3] at hb2 h_mem_2364
    exact ⟨hm.1, hm.2, hb2, h_mem_2364⟩
  · right
    rw [h2, h4] at hp hq
    refine ⟨fun i => ?_, hp, by rwa [valuation_wronskian_swap], hq, by rwa [valuation_wronskian_swap]⟩
    obtain ⟨x, rfl⟩ := hσ i
    rw [← h1, szp_100 x, h3]

end intermediate_valuation_property_holds_1

namespace intermediate_valuation_property_holds_1
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem derivation_eighth_power_sum [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have h_loc_9582 : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2)) = 0 := by
    push_cast at h; linear_combination h
  rcases mul_eq_zero.1 h_loc_9582 with h | h
  · norm_num at h
  · linear_combination h

theorem analytic_coordinates_of_denominator_ne_zero (w : Valuation F Γ) {x y z : F} {M : Γ} (h : x + y + z = 0) (hx : w x < M)
    (hy : w y < M) : w z < M := by
  have : z = -(x + y) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)

theorem local_height_family_bound (w : Valuation F Γ) {u p : F} {N E : Γ} (hN : 0 < N) (hu : w u = N) :
    w (u ^ 7 * p) < N ^ 7 * E ↔ w p < E := by
  rw [map_mul, map_pow, hu]
  have h7 : (0 : Γ) < N ^ 7 := pow_pos hN 7
  constructor
  · intro h; by_contra h'
    exact absurd (mul_le_mul_of_nonneg_left (not_lt.1 h') (le_of_lt h7)) (not_le.2 h)
  · intro h; exact mul_lt_mul_of_pos_left h h7

theorem seventh_power_relation_bound (w : Valuation F Γ) {u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero p1 p2 projection_eq_of_bracket_eq_zero : F} {N E : Γ} (hN : 0 < N)
    (h1 : w u1 = N) (h2 : w mem_subfield_of_algebraic_sequence = N) (h3 : w triple_sub_one_mul_eq_zero = N)
    (h : u1 ^ 7 * p1 + mem_subfield_of_algebraic_sequence ^ 7 * p2 + triple_sub_one_mul_eq_zero ^ 7 * projection_eq_of_bracket_eq_zero = 0) (hp1 : w p1 < E) (hp2 : w p2 < E) :
    w projection_eq_of_bracket_eq_zero < E :=
  (local_height_family_bound w hN h3).1 (analytic_coordinates_of_denominator_ne_zero w h ((local_height_family_bound w hN h1).2 hp1) ((local_height_family_bound w hN h2).2 hp2))

theorem not_all_minors_small (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (h : ∀ x y : Fin 4, x < y → w (exi_101 D a x y) < derivation_quadruple_valuation_bound D w a) : False := by
  have hE : (0 : Γ) < derivation_quadruple_valuation_bound D w a := lt_of_le_of_lt zero_le (h 0 1 (by decide))
  have : derivation_quadruple_valuation_bound D w a < derivation_quadruple_valuation_bound D w a := by
    refine (Finset.sup_lt_iff hE).2 fun q _ => ?_
    obtain ⟨x, y⟩ := q
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact h x y hxy
    · simpa [exi_101] using hE
    · rw [valuation_wronskian_swap]; exact h y x hxy
  exact lt_irrefl _ this

theorem cubic_splitting_height_estimate [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    (a 1) ^ 7 * exi_101 D a 1 0 + (a 2) ^ 7 * exi_101 D a 2 0 + (a 3) ^ 7 * exi_101 D a 0 3 = 0 ∧
    (a 0) ^ 7 * exi_101 D a 0 1 + (a 3) ^ 7 * exi_101 D a 3 1 + (a 2) ^ 7 * exi_101 D a 1 2 = 0 ∧
    (a 0) ^ 7 * exi_101 D a 0 2 + (a 3) ^ 7 * exi_101 D a 3 2 + (a 1) ^ 7 * exi_101 D a 2 1 = 0 := by
  have hd := derivation_eighth_power_sum D a heq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [exi_101]
  · linear_combination (-(D (a 0))) * heq + a 0 * hd
  · linear_combination (D (a 1)) * heq - a 1 * hd
  · linear_combination (D (a 2)) * heq - a 2 * hd

variable [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)

theorem minor_estimate_of_last_pair_lt (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (eva_108 : ∀ i, a i ≠ 0)
    (szp_100 : ∀ i, w (a i) = n746359 w a) (hei_103 : w (exi_101 D a 0 1) < derivation_quadruple_valuation_bound D w a)
    (h23 : w (exi_101 D a 2 3) < derivation_quadruple_valuation_bound D w a) (h_ne_143 : w (exi_101 D a 0 2) < derivation_quadruple_valuation_bound D w a)
    (h13 : w (exi_101 D a 1 3) < derivation_quadruple_valuation_bound D w a) : False := by
  have hN := valuation_max_pos_of_generic w a eva_108
  obtain ⟨tendsto_inv_pow_at_top_zero, r1, -⟩ := cubic_splitting_height_estimate D a heq
  have h_loc_5483 := seventh_power_relation_bound w hN (szp_100 1) (szp_100 2) (szp_100 3) tendsto_inv_pow_at_top_zero (by rwa [valuation_wronskian_swap]) (by rwa [valuation_wronskian_swap])
  have h12 := seventh_power_relation_bound w hN (szp_100 0) (szp_100 3) (szp_100 2) r1 hei_103 (by rwa [valuation_wronskian_swap])
  refine not_all_minors_small D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem eighth_power_relation_estimate (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (eva_108 : ∀ i, a i ≠ 0)
    (szp_100 : ∀ i, w (a i) = n746359 w a) (hei_103 : w (exi_101 D a 0 1) < derivation_quadruple_valuation_bound D w a)
    (h23 : w (exi_101 D a 2 3) < derivation_quadruple_valuation_bound D w a) (h_loc_5483 : w (exi_101 D a 0 3) < derivation_quadruple_valuation_bound D w a)
    (h12 : w (exi_101 D a 1 2) < derivation_quadruple_valuation_bound D w a) : False := by
  have hN := valuation_max_pos_of_generic w a eva_108
  obtain ⟨tendsto_inv_pow_at_top_zero, r1, -⟩ := cubic_splitting_height_estimate D a heq
  have lie_representation_of_not_dvd : (a 1) ^ 7 * exi_101 D a 1 0 + (a 3) ^ 7 * exi_101 D a 0 3 + (a 2) ^ 7 * exi_101 D a 2 0 = 0 := by
    linear_combination tendsto_inv_pow_at_top_zero
  have h_loc_1158 : (a 0) ^ 7 * exi_101 D a 0 1 + (a 2) ^ 7 * exi_101 D a 1 2 + (a 3) ^ 7 * exi_101 D a 3 1 = 0 := by
    linear_combination r1
  have h_ne_143 := seventh_power_relation_bound w hN (szp_100 1) (szp_100 3) (szp_100 2) lie_representation_of_not_dvd (by rwa [valuation_wronskian_swap]) h_loc_5483
  have h13 := seventh_power_relation_bound w hN (szp_100 0) (szp_100 2) (szp_100 3) h_loc_1158 hei_103 h12
  rw [valuation_wronskian_swap] at h_ne_143 h13
  refine not_all_minors_small D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem minor_estimate_of_cross_pair_lt (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (eva_108 : ∀ i, a i ≠ 0)
    (szp_100 : ∀ i, w (a i) = n746359 w a) (h_ne_143 : w (exi_101 D a 0 2) < derivation_quadruple_valuation_bound D w a)
    (h13 : w (exi_101 D a 1 3) < derivation_quadruple_valuation_bound D w a) (h_loc_5483 : w (exi_101 D a 0 3) < derivation_quadruple_valuation_bound D w a)
    (h12 : w (exi_101 D a 1 2) < derivation_quadruple_valuation_bound D w a) : False := by
  have hN := valuation_max_pos_of_generic w a eva_108
  obtain ⟨-, r1, r2⟩ := cubic_splitting_height_estimate D a heq
  have h_loc_1158 : (a 3) ^ 7 * exi_101 D a 3 1 + (a 2) ^ 7 * exi_101 D a 1 2 + (a 0) ^ 7 * exi_101 D a 0 1 = 0 := by
    linear_combination r1
  have h_loc_2373 : (a 0) ^ 7 * exi_101 D a 0 2 + (a 1) ^ 7 * exi_101 D a 2 1 + (a 3) ^ 7 * exi_101 D a 3 2 = 0 := by
    linear_combination r2
  have hei_103 := seventh_power_relation_bound w hN (szp_100 3) (szp_100 2) (szp_100 0) h_loc_1158 (by rwa [valuation_wronskian_swap]) h12
  have h23 := seventh_power_relation_bound w hN (szp_100 0) (szp_100 1) (szp_100 3) h_loc_2373 h_ne_143 (by rwa [valuation_wronskian_swap])
  rw [valuation_wronskian_swap] at h23
  refine not_all_minors_small D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

end intermediate_valuation_property_holds_1

namespace intermediate_valuation_property_holds_1
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def sig (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def exists_bounded_coeffs_of_mem_span (ζ : F) (i : Fin 3) : Fin 4 → F := if i = 2 then ![1, ζ, 1, ζ] else fun _ => 1

theorem sig_surjective (q : Fin 3 × Bool) : Function.Surjective (sig q) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

theorem exists_chart_for_parameter_fiber (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (x : Fin 4) :
    exi_103 a ζ q x = exists_bounded_coeffs_of_mem_span ζ q.1 x * a (sig q x) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases x <;> simp [exi_103, max_101, pro_100, exi_116, sig, exists_bounded_coeffs_of_mem_span]

theorem valuation_eighth_root_neg_one_6 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h' | h' | h'
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h' (by norm_num)))
  · exact h'
  · exact absurd h (ne_of_gt (one_lt_pow₀ h' (by norm_num)))

theorem derivation_eighth_root_eq_zero [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  simp only [nsmul_eq_mul, smul_eq_mul] at h
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  rcases mul_eq_zero.1 h with h | h
  · norm_num at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hζ
  · exact h

theorem derivation_twist_coeff_eq_zero [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3)
    (x : Fin 4) :
    D (exists_bounded_coeffs_of_mem_span ζ i x) = 0 := by
  have := derivation_eighth_root_eq_zero D hz
  unfold exists_bounded_coeffs_of_mem_span; split_ifs <;> fin_cases x <;> simp [this]

theorem valuation_root_coeff_one (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3) (x : Fin 4) :
    w (exists_bounded_coeffs_of_mem_span ζ i x) = 1 := by
  have := valuation_eighth_root_neg_one_6 w hz
  unfold exists_bounded_coeffs_of_mem_span; split_ifs <;> fin_cases x <;> simp [this]

theorem bilinear_matrix_invariant [CharZero F] (D : Derivation K F F) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1)
    (hs : Com_101 D a) (q : Fin 3 × Bool) : Com_101 D (exi_103 a ζ q) := by
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have hD := derivation_eighth_root_eq_zero D hz
  obtain ⟨heq, eva_108, ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, h_cont_63⟩ := hs
  refine ⟨?_, fun x => ?_, ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> simp [exi_103, max_101, pro_100, exi_116, mul_pow, hz] <;>
      first | linear_combination heq | linear_combination -heq
  · rw [exists_chart_for_parameter_fiber]; exact mul_ne_zero (by unfold exists_bounded_coeffs_of_mem_span; split_ifs <;> fin_cases x <;> simp [hζ]) (eva_108 _)
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      simp [exi_103, max_101, pro_100, exi_116, mul_pow, hz] at h <;>
      first
      | exact def_101 (by linear_combination h) | exact def_101 (by linear_combination -h)
      | exact def_101 (by linear_combination h + heq) | exact def_101 (by linear_combination h - heq)
      | exact def_101 (by linear_combination -h + heq) | exact def_101 (by linear_combination -h - heq)
      | exact ist_100 (by linear_combination h) | exact ist_100 (by linear_combination -h)
      | exact ist_100 (by linear_combination h + heq) | exact ist_100 (by linear_combination h - heq)
      | exact ist_100 (by linear_combination -h + heq) | exact ist_100 (by linear_combination -h - heq)
      | exact matrix_criterion_of_valuation_reduction (by linear_combination h) | exact matrix_criterion_of_valuation_reduction (by linear_combination -h)
      | exact matrix_criterion_of_valuation_reduction (by linear_combination h + heq)
  · have hinj : Function.Injective (sig q) := Finite.injective_iff_surjective.2 (sig_surjective q)
    have : exi_101 D (exi_103 a ζ q) x y = exists_bounded_coeffs_of_mem_span ζ q.1 x * exists_bounded_coeffs_of_mem_span ζ q.1 y * exi_101 D a (sig q x) (sig q y) := by
      simp only [exi_101, exists_chart_for_parameter_fiber, Derivation.leibniz, derivation_twist_coeff_eq_zero D hz, smul_eq_mul]; ring
    rw [this]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (h_cont_63 _ _ fun h => hxy (hinj h)) <;>
      (unfold exists_bounded_coeffs_of_mem_span; split_ifs <;> fin_cases x <;> fin_cases y <;> simp [hζ])

end intermediate_valuation_property_holds_1

namespace intermediate_valuation_property_holds_1
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]

theorem submaximal_pair_of_transform (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : Com_101 D a) (q : Fin 3 × Bool) (h : measure_regular_on D w δ (exi_103 a ζ q)) :
    (w (a (sig q 0)) < n746359 w a ∧ w (a (sig q 1)) < n746359 w a ∧ w (a (sig q 2)) = n746359 w a ∧
      w (a (sig q 3)) = n746359 w a) ∨
    (w (a 0) = n746359 w a ∧ w (a 1) = n746359 w a ∧ w (a 2) = n746359 w a ∧ w (a 3) = n746359 w a ∧
      w (exi_101 D a (sig q 0) (sig q 1)) < derivation_quadruple_valuation_bound D w a ∧
      w (exi_101 D a (sig q 1) (sig q 0)) < derivation_quadruple_valuation_bound D w a ∧ w (exi_101 D a (sig q 2) (sig q 3)) < derivation_quadruple_valuation_bound D w a ∧
      w (exi_101 D a (sig q 3) (sig q 2)) < derivation_quadruple_valuation_bound D w a) := by
  have hb := bilinear_matrix_invariant D a hz hs q
  rcases derivation_bound_unit_perm D w δ a (exi_103 a ζ q) (sig q) (sig_surjective q) (exists_bounded_coeffs_of_mem_span ζ q.1) (derivation_twist_coeff_eq_zero D hz q.1)
    (valuation_root_coeff_one w hz q.1) (exists_chart_for_parameter_fiber a ζ q) hb.ne hb.eq h with h | ⟨szp_100, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨szp_100 0, szp_100 1, szp_100 2, szp_100 3, h⟩

set_option maxHeartbeats 800000 in
theorem plane_interpolation_bound (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : Com_101 D a) (q q' : Fin 3 × Bool) (h : measure_regular_on D w δ (exi_103 a ζ q))
    (h' : measure_regular_on D w δ (exi_103 a ζ q')) : q'.1 = q.1 := by
  have ist_101 := submaximal_pair_of_transform D w δ a hz hs q h
  have ite_101 := submaximal_pair_of_transform D w δ a hz hs q' h'
  by_contra eva_108
  have heq := hs.eq
  have h_ne_zero_207 := hs.ne
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> fin_cases i' <;> simp at eva_108 <;> cases s <;> cases s' <;>
    simp [sig] at ist_101 ite_101 <;>
    rcases ist_101 with ⟨x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ | ⟨x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds, index_le_threshold, scaled_height_le_dyadic_bound, scaled_sq_le_base_constant⟩ <;>
    rcases ite_101 with ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ | ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460, h_loc_14151, h_loc_15686, h_le_2392⟩ <;>
    first
    | order
    | exact minor_estimate_of_last_pair_lt D w a heq h_ne_zero_207 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact eighth_power_relation_estimate D w a heq h_ne_zero_207 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact minor_estimate_of_cross_pair_lt D w a heq h_ne_zero_207 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›

end intermediate_valuation_property_holds_1

namespace intermediate_valuation_property_holds_1
variable {K F : Type} [Field K] [Field F] [Algebra K F]

section approx
variable (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
include hap

theorem tensor_action_mul_1 (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y) := by
  have h := hap.mul x y
  simpa only [Nat.cast_ofNat] using h

theorem identity_matrix_action : w (δ 1) ≤ w 2 := by
  have h := tensor_action_mul_1 w δ hap 1 1
  rw [one_mul, one_mul, map_one, mul_one, mul_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem log_product_error_bound (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y = (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hp : (0 : Γ) < w x * w y := by
    rw [← map_mul]; exact (Valuation.pos_iff w).2 (mul_ne_zero hx hy)
  rw [e, Valuation.map_div, map_mul, div_le_iff₀ hp]
  exact tensor_action_mul_1 w δ hap x y

theorem log_power_error_bound (x : F) (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : δ (x ^ (n + 1 + 1)) / x ^ (n + 1 + 1) - ((n + 1 + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ (n + 1) * x) / (x ^ (n + 1) * x) - δ (x ^ (n + 1)) / x ^ (n + 1) - δ x / x) +
        (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) := by
      rw [pow_succ]; push_cast; ring
    push_cast at e ⊢
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (log_product_error_bound w δ hap _ _ (pow_ne_zero _ hx) hx) ih)

theorem valuation_log_operator_inv_add_le (h : F) (hh : h ≠ 0) : w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ w 2 := by
  have l := log_product_error_bound w δ hap h h⁻¹ hh (inv_ne_zero hh)
  rw [mul_inv_cancel₀ hh, div_one] at l
  have e : δ h⁻¹ / h⁻¹ + δ h / h = δ 1 - (δ 1 - δ h / h - δ h⁻¹ / h⁻¹) := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (identity_matrix_action w δ hap) l)

theorem delta_div_pow_eight_bound (hw : w 2 < 1) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have e1 := log_product_error_bound w δ hap g (h⁻¹ ^ 8) hg (pow_ne_zero _ hk)
  have e2 := log_power_error_bound w δ hap h⁻¹ hk 7
  have spe_100 := valuation_log_operator_inv_add_le w δ hap h hh
  have valuation_eight_eq_mul : w (8 : F) ≤ 1 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hq : g / h ^ 8 = g * h⁻¹ ^ 8 := by rw [inv_pow, div_eq_mul_inv]
  have e : δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ (7 + 1)) / h⁻¹ ^ (7 + 1) - ((7 : ℕ) + 1 : F) * (δ h⁻¹ / h⁻¹)) +
      8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by
    rw [hq]; norm_num; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le e1 e2)) ?_)
  rw [map_mul]
  calc w 8 * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 := mul_le_mul' valuation_eight_eq_mul spe_100
    _ = w 2 := one_mul _

end approx

theorem log_derivative_identity (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h + symbol D δ (g / h ^ 8) h⁻¹ =
      -((δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h)) -
      (δ h⁻¹ / h⁻¹ + δ h / h) * (D g / g - 8 * (D h / h)) := by
  unfold symbol
  rw [Derivation.leibniz_div, Derivation.leibniz_inv, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ (g / h ^ 8) = A
  generalize δ h⁻¹ = B
  generalize δ g = C
  generalize δ h = E
  field_simp
  ring

end intermediate_valuation_property_holds_1

namespace intermediate_valuation_property_holds_1
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem local_statistic_scale_invariant (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    loc_100 (exi_116 b) = loc_100 b := by
  simp only [loc_100, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -heq

theorem valuation_center_factorization (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (eva_108 : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : loc_100 b ≠ 0) (h2 : (2 : F) ≠ 0) :
    valuation_center_1 D δ b - valuation_center_1 D δ (exi_116 b) =
      -(loc_100 b / b 3 ^ 8 * lam D b ^ 2 *
        ((δ ((loc_100 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((loc_100 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
          δ (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) / 2) /
        (b 1 / b 3) ^ 4) -
      4 * (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) * lam D b *
        (b 0 / b 3) ^ 7 * (exi_101 D b 1 0 / (b 1 * b 3)) / (b 1 / b 3) ^ 4 := by
  have h0 := eva_108 0; have h1 := eva_108 1; have h3 := eva_108 3
  have hg : loc_100 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have s := log_derivative_identity D δ (loc_100 b / b 3 ^ 8) (b 1 / b 3) hg hh
  have complex_linear_part_basis : valuation_center_1 D δ (exi_116 b) = loc_100 b * -lam D b *
      symbol D δ ((loc_100 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    have e2 : loc_100 b / b 1 ^ 8 = (loc_100 b / b 3 ^ 8) / (b 1 / b 3) ^ 8 := by
      rw [div_pow]; field_simp
    have spe_100 : b 3 / b 1 = (b 1 / b 3)⁻¹ := by rw [inv_div]
    have finite_prime_condition_of_max_valuation_diff : lam D (exi_116 b) = -lam D b := by
      simp only [lam, exi_101, exi_116]; simp; field_simp; ring
    rw [← e2, ← spe_100, ← finite_prime_condition_of_max_valuation_diff, ← local_statistic_scale_invariant b heq]
    rfl
  have mul_height_le_exp_of_log_height : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, exi_101]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have scaled_observable_preserves_invariant_tensors : D (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8) - 8 * (D (b 1 / b 3) / (b 1 / b 3)) =
      8 * b 0 ^ 7 * exi_101 D b 1 0 / (loc_100 b * b 1) := by
    have hb : loc_100 b = b 0 ^ 8 - b 1 ^ 8 := rfl
    rw [Derivation.leibniz_div, Derivation.leibniz_div, hb, map_sub, Derivation.leibniz_pow,
      Derivation.leibniz_pow, Derivation.leibniz_pow]
    rw [hb] at hbe
    simp only [smul_eq_mul, nsmul_eq_mul, exi_101]
    have h_loc_18397 : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := hbe
    field_simp
    ring
  rw [complex_linear_part_basis]
  unfold valuation_center_1
  rw [scaled_observable_preserves_invariant_tensors, mul_height_le_exp_of_log_height] at s
  generalize δ ((loc_100 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) = A at s ⊢
  generalize δ (b 1 / b 3)⁻¹ = B at s ⊢
  generalize δ (loc_100 b / b 3 ^ 8) = C at s ⊢
  generalize δ (b 1 / b 3) = E at s ⊢
  generalize symbol D δ (loc_100 b / b 3 ^ 8) (b 1 / b 3) = X at s ⊢
  generalize symbol D δ ((loc_100 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ = Y at s ⊢
  linear_combination (norm := skip) (loc_100 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * s
  field_simp
  ring

end intermediate_valuation_property_holds_1

namespace intermediate_valuation_property_holds_1
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_center_bound_of_ne (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (eva_108 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : loc_100 b ≠ 0)
    (h2 : (2 : F) ≠ 0) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (szp_100 : ∀ i, w (b i) = n746359 w b) :
    w (valuation_center_1 D δ b - valuation_center_1 D δ (exi_116 b)) ≤ max (o097893 w b * f670928 D w b ^ 2) (o153732 D w b * f670928 D w b) := by
  have hN := valuation_max_pos_of_generic w b eva_108
  have lie_103 : n746359 w b ≠ 0 := ne_of_gt hN
  have hg : loc_100 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (eva_108 3))
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have h_loc_6963 := delta_div_pow_eight_bound w δ hap hw (loc_100 b / b 3 ^ 8) (b 1 / b 3) hg hh
  have h_loc_16483 := valuation_log_operator_inv_add_le w δ hap (b 1 / b 3) hh
  rw [valuation_center_factorization D δ b eva_108 heq hbe h2]
  generalize (δ ((loc_100 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((loc_100 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
    δ (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) = e1 at h_loc_6963 ⊢
  generalize (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) = e2 at h_loc_16483 ⊢
  have max_le_norm_shift_add : w (loc_100 b / b 3 ^ 8) = o097893 w b := by rw [Valuation.map_div, map_pow, szp_100 3]; rfl
  have exists_compatible_valuation_family : w (b 1 / b 3) = 1 := by rw [Valuation.map_div, szp_100, szp_100, div_self lie_103]
  have wr : w (b 0 / b 3) = 1 := by rw [Valuation.map_div, szp_100, szp_100, div_self lie_103]
  have hN2 : (0 : Γ) < n746359 w b ^ 2 := pow_pos hN 2
  have wl : w (lam D b) ≤ f670928 D w b := by
    rw [lam, Valuation.map_div, map_mul, szp_100, szp_100, ← sq, f670928, div_le_div_iff_of_pos_right hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (3, 1))
  have wp : w (exi_101 D b 1 0 / (b 1 * b 3)) ≤ o153732 D w b := by
    rw [Valuation.map_div, map_mul, szp_100, szp_100, ← sq, o153732, div_le_div_iff_of_pos_right hN2,
      valuation_wronskian_swap]
    exact le_max_left _ _
  have h_loc_11789 : (0 : Γ) < w 2 := (Valuation.pos_iff w).2 h2
  have invariant_period_coefficient : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
  · rw [Valuation.map_neg, Valuation.map_div, map_pow, exists_compatible_valuation_family, one_pow, div_one, map_mul, map_mul,
      map_pow, max_le_norm_shift_add, Valuation.map_div]
    calc o097893 w b * w (lam D b) ^ 2 * (w e1 / w 2) ≤ o097893 w b * f670928 D w b ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le wl 2))
            ((div_le_one₀ h_loc_11789).2 h_loc_6963)
      _ = o097893 w b * f670928 D w b ^ 2 := mul_one _
  · rw [Valuation.map_div, map_pow, exists_compatible_valuation_family, one_pow, div_one, map_mul, map_mul, map_mul, map_mul,
      map_pow, wr, one_pow, mul_one]
    have h42 : w 4 * w e2 ≤ 1 := mul_le_one' invariant_period_coefficient (le_trans h_loc_16483 (le_of_lt hw))
    calc w 4 * w e2 * w (lam D b) * w (exi_101 D b 1 0 / (b 1 * b 3)) ≤ 1 * f670928 D w b * o153732 D w b :=
          mul_le_mul' (mul_le_mul' h42 wl) wp
      _ = o153732 D w b * f670928 D w b := by rw [one_mul, mul_comm]

end intermediate_valuation_property_holds_1

namespace intermediate_valuation_property_holds_1
variable {K F : Type} [Field K] [Field F] [Algebra K F]

omit [Field F] in
theorem coordinate_transform_involutive (b : Fin 4 → F) : exi_116 (exi_116 b) = b := by
  funext x; fin_cases x <;> rfl

theorem entry_ratio_le_one (w : Valuation F Γ) (b : Fin 4 → F) (eva_108 : ∀ i, b i ≠ 0) : e721402 w b ≤ 1 := by
  rw [e721402, div_le_one₀ (valuation_max_pos_of_generic w b eva_108)]
  exact max_le (valuation_le_coordinate_bound w b 0) (valuation_le_coordinate_bound w b 1)

theorem max_sq_eq_of_mutual_bounds (w : Valuation F Γ) (M : Γ) (x y : F) (hd : w (x - y) ^ 2 ≤ M) :
    max M (w x ^ 2) = max M (w y ^ 2) := by
  have key : ∀ u v : F, w (u - v) ^ 2 ≤ M → w u ^ 2 ≤ max M (w v ^ 2) := by
    intro u v h
    have t := w.map_add v (u - v)
    rw [add_sub_cancel] at t
    rcases le_total (w v) (w (u - v)) with h' | h'
    · rw [max_eq_right h'] at t
      exact le_max_of_le_left (le_trans (pow_le_pow_left₀ zero_le t 2) h)
    · rw [max_eq_left h'] at t
      exact le_max_of_le_right (pow_le_pow_left₀ zero_le t 2)
  have hd' : w (y - x) ^ 2 ≤ M := by rwa [Valuation.map_sub_swap]
  exact le_antisymm (max_le (le_max_left _ _) (key x y hd))
    (max_le (le_max_left _ _) (key y x hd'))

theorem quadruple_invariant_scale (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    f670928 D w (exi_116 b) = f670928 D w b := by
  have t := transfer D w b (exi_116 b) ![2, 3, 0, 1] (by decide) (fun _ => 1)
    (fun _ => Derivation.map_one_eq_zero D) (fun _ => map_one w)
    (fun x => by fin_cases x <;> simp [exi_116])
  show derivation_quadruple_valuation_bound D w (exi_116 b) / n746359 w (exi_116 b) ^ 2 = derivation_quadruple_valuation_bound D w b / n746359 w b ^ 2
  rw [t.2.2.2, valuation_size_transform]

theorem local_valuation_scale_invariant (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    o153732 D w (exi_116 b) = o153732 D w b := by
  unfold o153732; rw [valuation_size_transform, max_comm]; rfl

theorem dyadic_transform_invariant (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : o097893 w (exi_116 b) = o097893 w b := by
  unfold o097893; rw [local_statistic_scale_invariant b heq, valuation_size_transform]

theorem distinguished_value_swap (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    dis_105 D w δ (exi_116 b) = dis_105 D w δ b := by
  have hk : ∀ k, tra_100 k (exi_116 b) = tra_100 (![2, 3, 0, 1] k) b := by
    intro k; funext x; fin_cases k <;> fin_cases x <;> rfl
  unfold dis_105
  simp only [hk]
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k b)) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨j, rfl⟩ : ∃ j, ![(2 : Fin 4), 3, 0, 1] j = k := by fin_cases k <;> decide
    exact Finset.le_sup (f := fun k => val_173 D w δ (tra_100 (![2, 3, 0, 1] k) b)) (Finset.mem_univ j)

theorem dyadic_valuation_eq [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (hs : Com_101 D b) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hr : measure_regular_on D w δ b)
    (hr' : measure_regular_on D w δ (exi_116 b)) :
    distinguished_value_1 D w δ b = distinguished_value_1 D w δ (exi_116 b) ∧ valuation_threshold D w δ b = valuation_threshold D w δ (exi_116 b) := by
  have eva_108 := hs.ne
  have heq := hs.eq
  have hbe : loc_100 b ≠ 0 := sub_ne_zero.2 hs.off.1
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hN := valuation_max_pos_of_generic w b eva_108
  have hem : e721402 w b = 1 := by
    by_contra hc
    have hlt : e721402 w b < 1 := lt_of_le_of_ne (entry_ratio_le_one w b eva_108) hc
    have rea_104 := hr'
    unfold measure_regular_on at rea_104
    have ha : ¬ e721402 w (exi_116 b) < 1 := by
      rcases regularity_pair_dichotomy D w δ b eva_108 heq hr with ⟨-, h2', h_loc_24669⟩ | ⟨szp_100, -⟩
      · rw [e721402, valuation_size_transform, div_lt_one₀ hN]
        simp [exi_116, h2', h_loc_24669]
      · rw [e721402, div_lt_one₀ hN] at hlt
        exact absurd hlt (by rw [szp_100 0, szp_100 1, max_self]; exact lt_irrefl _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha), coordinate_transform_involutive] at rea_104
    exact hc rea_104.1
  have hr1 := hr
  unfold measure_regular_on at hr1
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hem]; exact lt_irrefl 1))] at hr1
  obtain ⟨h_loc_3235, hnb, -, -⟩ := hr1
  have szp_100 : ∀ i, w (b i) = n746359 w b := by
    rcases regularity_pair_dichotomy D w δ b eva_108 heq hr with ⟨hm, -⟩ | ⟨szp_100, -⟩
    · rw [e721402, div_eq_one_iff_eq (ne_of_gt hN)] at hem
      exact absurd hm (by rw [hem]; exact lt_irrefl _)
    · exact szp_100
  have close := valuation_center_bound_of_ne D w δ b eva_108 heq hbe h2 hw hap szp_100
  have h_loc_2507 : (0 : Γ) < w 4 := (Valuation.pos_iff w).2 (by norm_num)
  have invariant_period_coefficient : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hpos : o097893 w b ^ 2 * f670928 D w b ^ 4 ≤ p531163 D w b := by
    rw [p531163, hem, one_pow, one_pow, one_mul, mul_one]
    rw [le_div_iff₀ (lt_of_lt_of_le h_loc_2507 (le_max_right _ _)), mul_comm (f670928 D w b ^ 4)]
    exact mul_le_of_le_one_right zero_le (max_le (le_of_lt hnb) invariant_period_coefficient)
  have hd : w (valuation_center_1 D δ b - valuation_center_1 D δ (exi_116 b)) ^ 2 ≤
      max ((o153732 D w b * f670928 D w b) ^ 2) (p531163 D w b) := by
    refine le_trans (pow_le_pow_left₀ zero_le close 2) ?_
    rcases le_total (o097893 w b * f670928 D w b ^ 2) (o153732 D w b * f670928 D w b) with h | h
    · rw [max_eq_right h]; exact le_max_left _ _
    · rw [max_eq_left h]; refine le_max_of_le_right (le_trans (le_of_eq ?_) hpos)
      rw [mul_pow, ← pow_mul]
  have hz2 : distinguished_value_1 D w δ b = distinguished_value_1 D w δ (exi_116 b) := by
    unfold distinguished_value_1
    rw [local_valuation_scale_invariant, quadruple_invariant_scale, dyadic_transform_invariant w b heq, h_loc_3235, hem, one_pow]
    have hp : p531163 D w (exi_116 b) = p531163 D w b := by
      unfold p531163; rw [dyadic_transform_invariant w b heq, quadruple_invariant_scale, hem, h_loc_3235]
    rw [hp, ite_eq_left_of_eq_true _ _ (eq_true hnb), ite_eq_left_of_eq_true _ _ (eq_true hnb)]
    exact max_sq_eq_of_mutual_bounds w _ _ _ hd
  refine ⟨hz2, ?_⟩
  unfold valuation_threshold
  rw [← hz2, hem, h_loc_3235, quadruple_invariant_scale, local_valuation_scale_invariant, distinguished_value_swap]

end intermediate_valuation_property_holds_1

theorem intermediate_valuation_property_holds_1 : choice_of_bounded_algebraic_correspondence := by
  intro _ K F _ _ _ _ _ D w δ a ζ hw hap hz hs q
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  refine ⟨intermediate_valuation_property_holds_1.bilinear_matrix_invariant D a hz hs q, fun hq => ?_⟩
  have hex : ∃ q, measure_regular_on D w δ (exi_103 a ζ q) := ⟨q, hq⟩
  have key : ∀ q0, measure_regular_on D w δ (exi_103 a ζ q0) → q0.1 = q.1 →
      distinguished_value_1 D w δ (exi_103 a ζ q0) = distinguished_value_1 D w δ (exi_103 a ζ q) ∧
      valuation_threshold D w δ (exi_103 a ζ q0) = valuation_threshold D w δ (exi_103 a ζ q) := by
    intro q0 h0 h1
    obtain ⟨i, s⟩ := q
    obtain ⟨i0, s0⟩ := q0
    simp only at h1
    subst h1
    have hb : Com_101 D (pro_100 ζ i0 a) := by
      simpa [exi_103, max_101] using intermediate_valuation_property_holds_1.bilinear_matrix_invariant D a hz hs (i0, false)
    cases s0 <;> cases s
    · exact ⟨rfl, rfl⟩
    · simp only [exi_103, max_101] at h0 hq ⊢
      exact intermediate_valuation_property_holds_1.dyadic_valuation_eq D w δ _ hb hw hap h0 hq
    · simp only [exi_103, max_101] at h0 hq ⊢
      obtain ⟨e1, e2⟩ := intermediate_valuation_property_holds_1.dyadic_valuation_eq D w δ _ hb hw hap hq h0
      exact ⟨e1.symm, e2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hu := intermediate_valuation_property_holds_1.plane_interpolation_bound D w δ a hz hs q hex.choose hq hex.choose_spec
  refine ⟨?_, ?_, fun q' hq' => intermediate_valuation_property_holds_1.plane_interpolation_bound D w δ a hz hs q q' hq hq'⟩
  · unfold valuation_parameter_1; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).1
  · unfold zpow_mul_mem_padic_int_iff; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).2

end w_arith.ExtValProp
