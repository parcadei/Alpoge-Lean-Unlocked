import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

section h_arg_12263

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem algebraic_of_quartic_relation_1 {x : L} (integer_ring_criterion_of_saturation curve_point_vanishing_of_fiber_hypotheses c2 c1 c0 : L) (le_one_sub_inv_mul : IsAlgebraic k integer_ring_criterion_of_saturation)
    (a3 : IsAlgebraic k curve_point_vanishing_of_fiber_hypotheses) (a2 : IsAlgebraic k c2) (a1 : IsAlgebraic k c1)
    (a0 : IsAlgebraic k c0) (eva_108 : integer_ring_criterion_of_saturation ≠ 0 ∨ curve_point_vanishing_of_fiber_hypotheses ≠ 0)
    (h : integer_ring_criterion_of_saturation * x ^ 4 + curve_point_vanishing_of_fiber_hypotheses * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0) : IsAlgebraic k x := by
  by_contra hx
  have ht : Transcendental (algebraicClosure k L) x := Transcendental.algebraicClosure hx
  let e : ∀ c : L, IsAlgebraic k c → algebraicClosure k L :=
    fun c hc => ⟨c, mem_algebraicClosure_iff.mpr hc⟩
  let p : Polynomial (algebraicClosure k L) :=
    Polynomial.C (e integer_ring_criterion_of_saturation le_one_sub_inv_mul) * Polynomial.X ^ 4 + Polynomial.C (e curve_point_vanishing_of_fiber_hypotheses a3) * Polynomial.X ^ 3 +
      Polynomial.C (e c2 a2) * Polynomial.X ^ 2 + Polynomial.C (e c1 a1) * Polynomial.X +
        Polynomial.C (e c0 a0)
  have hp : Polynomial.aeval x p = 0 := by simpa [p, e] using h
  have h0 := (transcendental_iff.mp ht) p hp
  have h4 : p.coeff 4 = e integer_ring_criterion_of_saturation le_one_sub_inv_mul := by simp [p]
  have h3 : p.coeff 3 = e curve_point_vanishing_of_fiber_hypotheses a3 := by simp [p]
  rw [h0, Polynomial.coeff_zero] at h4 h3
  rcases eva_108 with eva_108 | eva_108
  · exact eva_108 (congrArg Subtype.val h4).symm
  · exact eva_108 (congrArg Subtype.val h3).symm

theorem not_four_term_relation_of_zero {a : Fin 4 → L} (h : ∀ i, a i = 0) : ¬ four_term_relation k a := by
  rintro ⟨i, j, hij⟩
  exact hij (by rw [h i, zero_div]; exact isAlgebraic_zero)

theorem not_four_term_relation_of_permuted_pow_zero {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (h : ∀ i, a (σ i) ^ N = 0) : ¬ four_term_relation k a :=
  not_four_term_relation_of_zero fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply] at this
    exact (pow_eq_zero_iff hN.ne').mp this

theorem not_four_term_of_algebraic_power_ratios {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (m : Fin 4) (hm : a (σ m) ≠ 0)
    (h : ∀ i, IsAlgebraic k (a (σ i) ^ N / a (σ m) ^ N)) : ¬ four_term_relation k a := by
  have h' : ∀ i, IsAlgebraic k (a i / a (σ m)) := fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply, ← div_pow] at this
    exact this.of_pow hN
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  have e : a i / a j = (a i / a (σ m)) * (a j / a (σ m))⁻¹ := by field_simp
  rw [e]
  exact (h' i).mul (h' j).inv

theorem four_term_expression_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (u : Fin 4 → R) : four_term_expression (fun i => f (u i)) = f (four_term_expression u) := by
  simp [four_term_expression, theta_quartic_addition_formula, map_ofNat f]

theorem integral_realization_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : R × R) (i : Fin 4) : exists_bounded_integral_realization (f P.1, f P.2) i = f (exists_bounded_integral_realization P i) := by
  fin_cases i <;> simp [exists_bounded_integral_realization, map_ofNat f]

theorem is_algebraic_nat_cast {E : Type} [Field E] [Algebra k E] (n : ℕ) :
    IsAlgebraic k (n : E) := by
  simpa using isAlgebraic_algebraMap (R := k) (A := E) (n : k)

theorem algebraic_coordinate {E : Type} [Field E] [Algebra k E] {P : E × E}
    (h1 : IsAlgebraic k P.1) (h2 : IsAlgebraic k P.2) (i : Fin 4) :
    IsAlgebraic k (exists_bounded_integral_realization P i) := by
  have c2 : IsAlgebraic k (2 : E) := by simpa using is_algebraic_nat_cast (k := k) (E := E) 2
  have curve_point_vanishing_of_fiber_hypotheses : IsAlgebraic k (3 : E) := by simpa using is_algebraic_nat_cast (k := k) (E := E) 3
  have h_loc_6072 : IsAlgebraic k (32 : E) := by
    simpa using is_algebraic_nat_cast (k := k) (E := E) 32
  fin_cases i
  · exact (((h1.pow 2).add curve_point_vanishing_of_fiber_hypotheses).sub (c2.mul h2)).pow 2
  · exact (((h1.pow 2).add curve_point_vanishing_of_fiber_hypotheses).add (c2.mul h2)).pow 2
  · exact c2.neg.mul ((h1.add isAlgebraic_one).pow 4)
  · exact h_loc_6072.neg


theorem is_algebraic_of_nat (n : ℕ) [n.AtLeastTwo] :
    IsAlgebraic k (OfNat.ofNat n : L) := by
  convert is_algebraic_nat_cast (k := k) (E := L) n using 1

variable [CharZero L]

theorem is_algebraic_of_cubic_square_relation {x y w : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hw : IsAlgebraic k w) (hrel : (x ^ 2 + 3 - w) ^ 2 = 4 * y ^ 2) : IsAlgebraic k x := by
  refine algebraic_of_quartic_relation_1 1 (-4) (6 - 2 * w) (-4) ((3 - w) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ (Or.inl one_ne_zero) (by linear_combination hrel + 4 * hxy)
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply is_algebraic_of_nat
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem algebraic_of_curve_ratio_algebraic {x y r : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hr : IsAlgebraic k r) (hrel : (1 - r) * (x ^ 2 + 3) = 2 * (1 + r) * y) :
    IsAlgebraic k x := by
  refine algebraic_of_quartic_relation_1 ((1 - r) ^ 2) (-4 * (1 + r) ^ 2) (6 * (1 - r) ^ 2)
    (-4 * (1 + r) ^ 2) (9 * (1 - r) ^ 2 - 8 * (1 + r) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
    (by linear_combination ((1 - r) * (x ^ 2 + 3) + 2 * (1 + r) * y) * hrel +
      4 * (1 + r) ^ 2 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : r = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply is_algebraic_of_nat
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem algebraic_of_quartic_relation {x y s : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hs : IsAlgebraic k s) (hrel : ((1 - s) * x ^ 2 - 2 * s * x + (3 - s)) ^ 2 = 4 * y ^ 2) :
    IsAlgebraic k x := by
  refine algebraic_of_quartic_relation_1 ((1 - s) ^ 2) (-4 * s * (1 - s) - 4)
    (4 * s ^ 2 + 2 * (1 - s) * (3 - s)) (-4 * s * (3 - s) - 4) ((3 - s) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ ?_ (by linear_combination hrel + 4 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : s = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply is_algebraic_of_nat
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem exists_transcendental_coordinate_ratio {x y : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hxt : Transcendental k x) (i j : Fin 4) (hij : i ≠ j) :
    Transcendental k (exists_bounded_integral_realization (x, y) i / exists_bounded_integral_realization (x, y) j) := by
  have hX : x + 1 ≠ 0 := fun h => hxt (by
    have : x = -1 := by linear_combination h
    rw [this]; exact isAlgebraic_one.neg)
  have ope_100 : ∀ p q : L, IsAlgebraic k (p / q) → IsAlgebraic k (q / p) := fun p q h => by
    rw [← inv_div]; exact h.inv
  have c2 : IsAlgebraic k (2 : L) := by simpa using is_algebraic_nat_cast (k := k) (E := L) 2
  have h_loc_8892 : IsAlgebraic k (16 : L) := by
    simpa using is_algebraic_nat_cast (k := k) (E := L) 16
  have h_loc_6072 : IsAlgebraic k (32 : L) := by
    simpa using is_algebraic_nat_cast (k := k) (E := L) 32
  have p0 : exists_bounded_integral_realization (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have p1 : exists_bounded_integral_realization (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have p2 : exists_bounded_integral_realization (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have projection_eq_of_bracket_eq_zero : exists_bounded_integral_realization (x, y) 3 = -32 := rfl
  have h_le_4899 : IsAlgebraic k (exists_bounded_integral_realization (x, y) 2 / exists_bounded_integral_realization (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p2, projection_eq_of_bracket_eq_zero] at h
    have h1 : IsAlgebraic k ((x + 1) ^ 4) := by
      have e : (x + 1) ^ 4 = 16 * (-2 * (x + 1) ^ 4 / -32) := by ring
      rw [e]; exact h_loc_8892.mul h
    have e : x = (x + 1) - 1 := by ring
    rw [e]; exact (h1.of_pow (by norm_num)).sub isAlgebraic_one
  have h_loc_1206 : IsAlgebraic k (exists_bounded_integral_realization (x, y) 0 / exists_bounded_integral_realization (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p0, projection_eq_of_bracket_eq_zero] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 - 2 * y) := by
      have e : (x ^ 2 + 3 - 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 - 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact h_loc_6072.neg.mul h)
    exact is_algebraic_of_cubic_square_relation hxy hw (by ring)
  have h_le_6086 : IsAlgebraic k (exists_bounded_integral_realization (x, y) 1 / exists_bounded_integral_realization (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p1, projection_eq_of_bracket_eq_zero] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 + 2 * y) := by
      have e : (x ^ 2 + 3 + 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 + 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact h_loc_6072.neg.mul h)
    exact is_algebraic_of_cubic_square_relation hxy hw (by ring)
  have h_loc_3087 : IsAlgebraic k (exists_bounded_integral_realization (x, y) 0 / exists_bounded_integral_realization (x, y) 1) → IsAlgebraic k x := fun h => by
    rw [p0, p1, ← div_pow] at h
    by_cases hw1 : x ^ 2 + 3 + 2 * y = 0
    · exact is_algebraic_of_cubic_square_relation (w := 0) hxy isAlgebraic_zero
        (by linear_combination (x ^ 2 + 3 - 2 * y) * hw1)
    · have hr := div_mul_cancel₀ (x ^ 2 + 3 - 2 * y) hw1
      exact algebraic_of_curve_ratio_algebraic hxy (h.of_pow two_pos) (by linear_combination -hr)
  have h_loc_19479 : IsAlgebraic k (exists_bounded_integral_realization (x, y) 0 / exists_bounded_integral_realization (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p0, p2] at h
    set s := (x ^ 2 + 3 - 2 * y) / (x + 1) ^ 2 with h_arg_4937
    have det_eq_weight_two_minor : s ^ 2 = -2 * ((x ^ 2 + 3 - 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [h_arg_4937]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 - 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine algebraic_of_quartic_relation hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [det_eq_weight_two_minor]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) + 2 * y) * hs
  have h_loc_4298 : IsAlgebraic k (exists_bounded_integral_realization (x, y) 1 / exists_bounded_integral_realization (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p1, p2] at h
    set s := (x ^ 2 + 3 + 2 * y) / (x + 1) ^ 2 with h_arg_4937
    have det_eq_weight_two_minor : s ^ 2 = -2 * ((x ^ 2 + 3 + 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [h_arg_4937]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 + 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine algebraic_of_quartic_relation hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [det_eq_weight_two_minor]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) - 2 * y) * hs
  intro h
  apply hxt
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h_loc_3087 h | exact h_loc_19479 h | exact h_loc_1206 h | exact h_loc_4298 h | exact h_le_6086 h | exact h_le_4899 h
    | exact h_loc_3087 (ope_100 _ _ h) | exact h_loc_19479 (ope_100 _ _ h) | exact h_loc_1206 (ope_100 _ _ h)
    | exact h_loc_4298 (ope_100 _ _ h) | exact h_le_6086 (ope_100 _ _ h) | exact h_le_4899 (ope_100 _ _ h)

end h_arg_12263

theorem number_field_condition_holds_3 : number_field_condition_30 := by
  intro h_loc_2915 h_arg_9613 h_arg_9639 k L _ _ _ _ N a hN hC hg h_arg_10383 hsum h_ne_88
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨j, hj⟩ := h_ne_88
  set σ := conjugate_dual_list_criterion j with hσ
  have lie_103 : 0 < N := by omega
  let b : Fin 4 → L := fun i => a (σ i) ^ N
  have h_loc_7236 : ∑ i, b i = 0 := (Equiv.sum_comp σ (fun i => a i ^ N)).trans hsum
  have hbo : four_term_expression b = 0 := hj
  let f := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap f.injective
  obtain ⟨c, hc⟩ := (h_loc_2915 (AlgebraicClosure L) (fun i => f (b i))).mp
    ⟨by rw [← map_sum, h_loc_7236, map_zero], by rw [four_term_expression_map, hbo, map_zero]⟩
  have house_zero_2 : (∀ i, b i = 0) → False := fun h =>
    not_four_term_relation_of_permuted_pow_zero lie_103 σ h h_arg_10383
  have c2 : IsAlgebraic k (2 : L) := by simpa using is_algebraic_nat_cast (k := k) (E := L) 2
  have h_loc_6072 : IsAlgebraic k (32 : L) := by
    simpa using is_algebraic_nat_cast (k := k) (E := L) 32
  rcases hc with hc | ⟨P, hP, hc⟩
  · exfalso
    have e0 : f (b 0) = c * 1 := congrFun hc 0
    have e1 : f (b 1) = c * 1 := congrFun hc 1
    have e2 : f (b 2) = c * -2 := congrFun hc 2
    have spe_100 : f (b 3) = c * 0 := congrFun hc 3
    have def_100 : b 3 = 0 := f.injective (by rw [spe_100, mul_zero, map_zero])
    have evr_100 : b 1 = b 0 := f.injective (by rw [e1, e0])
    have blm_100 : b 2 = -2 * b 0 := f.injective (by rw [e2, map_mul, e0, map_neg, map_ofNat]; ring)
    by_cases h0 : b 0 = 0
    · apply house_zero_2
      intro i
      fin_cases i
      · exact h0
      · exact evr_100.trans h0
      · exact blm_100.trans (by rw [h0, mul_zero])
      · exact def_100
    · have hm : a (σ 0) ≠ 0 := fun h => h0 (by show a (σ 0) ^ N = 0; rw [h, zero_pow lie_103.ne'])
      refine not_four_term_of_algebraic_power_ratios lie_103 σ 0 hm (fun i => ?_) h_arg_10383
      fin_cases i
      · show IsAlgebraic k (b 0 / b 0); rw [div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 1 / b 0); rw [evr_100, div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 2 / b 0); rw [blm_100, mul_div_assoc, div_self h0, mul_one]
        exact c2.neg
      · show IsAlgebraic k (b 3 / b 0); rw [def_100, zero_div]; exact isAlgebraic_zero
  · have e : ∀ i, f (b i) = c * exists_bounded_integral_realization P i := fun i => congrFun hc i
    have h32 : exists_bounded_integral_realization P 3 = -32 := rfl
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact house_zero_2 fun i => f.injective (by rw [e i, zero_mul, map_zero])
    have h_mem_2364 : b 3 ≠ 0 := by
      intro h
      have := e 3
      rw [h, map_zero, h32] at this
      exact hc0 (by linear_combination this / 32)
    have thr_100 : a (σ 3) ≠ 0 := fun h => h_mem_2364 (by show a (σ 3) ^ N = 0; rw [h, zero_pow lie_103.ne'])
    let v : Fin 4 → L := fun i => -32 * b i / b 3
    have wed_100 : ∀ i, exists_bounded_integral_realization P i = f (v i) := by
      intro i
      show exists_bounded_integral_realization P i = f (-32 * b i / b 3)
      simp only [map_div₀, map_mul, map_neg, map_ofNat]
      rw [e i, e 3, h32, eq_div_iff (mul_ne_zero hc0 (by norm_num))]
      ring
    have log_height_rat_cast_le_1 : ∀ i, IsAlgebraic k (v i) → IsAlgebraic k (a (σ i) ^ N / a (σ 3) ^ N) := by
      intro i h
      have e' : a (σ i) ^ N / a (σ 3) ^ N = (-32 : L)⁻¹ * v i := by
        show b i / b 3 = (-32 : L)⁻¹ * (-32 * b i / b 3)
        rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
      rw [e']
      exact h_loc_6072.neg.inv.mul h
    obtain ⟨d, has_matrix_derivative_at_ratio, hd⟩ := h_arg_9613
    by_cases hdP : Polynomial.aeval P.1 d = 0
    · exfalso
      have h_loc_20534 : IsAlgebraic ℚ P.1 := ⟨d, has_matrix_derivative_at_ratio, hdP⟩
      have h1 : IsAlgebraic k P.1 := h_loc_20534.tower_top k
      have h_loc_22932 : IsAlgebraic k (2 : AlgebraicClosure L) := by
        simpa using is_algebraic_nat_cast (k := k) (E := AlgebraicClosure L) 2
      have h2 : IsAlgebraic k P.2 := IsAlgebraic.of_pow two_pos (by
        rw [show P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 from hP]
        exact ((h1.pow 3).add h1).add h_loc_22932)
      have h_loc_18471 : ∀ i, IsAlgebraic k (v i) := fun i => (isAlgebraic_algebraMap_iff f.injective).mp
        (by rw [← wed_100 i]; exact algebraic_coordinate h1 h2 i)
      exact not_four_term_of_algebraic_power_ratios lie_103 σ 3 thr_100 (fun i => log_height_rat_cast_le_1 i (h_loc_18471 i)) h_arg_10383
    obtain ⟨hx, hy⟩ := hd (AlgebraicClosure L) f.fieldRange P hP hdP
      (fun i => RingHom.mem_fieldRange.mpr ⟨v i, (wed_100 i).symm⟩)
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp hx
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp hy
    have hxy : y ^ 2 = x ^ 3 + x + 2 := f.injective (by
      simp only [map_pow, map_add, map_ofNat]
      rw [hx, hy]
      exact hP)
    have h_loc_17970 : ∀ i, exists_bounded_integral_realization (x, y) i = v i := fun i => f.injective (by
      rw [← integral_realization_map, ← wed_100]
      congr 1
      exact Prod.ext hx hy)
    have hxt : Transcendental k x := fun hxa => by
      have hya : IsAlgebraic k y := IsAlgebraic.of_pow two_pos (by
        rw [hxy]; exact ((hxa.pow 3).add hxa).add c2)
      exact not_four_term_of_algebraic_power_ratios lie_103 σ 3 thr_100
        (fun i => log_height_rat_cast_le_1 i (h_loc_17970 i ▸ algebraic_coordinate (P := (x, y)) hxa hya i)) h_arg_10383
    have hX : x + 1 ≠ 0 := fun h => hxt (by
      have : x = -1 := by linear_combination h
      rw [this]; exact isAlgebraic_one.neg)
    have hz : (a (σ 2) / a (σ 3)) ^ N = (x + 1) ^ 4 / 16 := by
      rw [div_pow]
      have h2 : -2 * (x + 1) ^ 4 = -32 * b 2 / b 3 := h_loc_17970 2
      change b 2 / b 3 = _
      rw [eq_div_iff h_mem_2364] at h2
      rw [div_eq_div_iff h_mem_2364 (by norm_num)]
      linear_combination h2 / 2
    rcases (show N = 7 ∨ N = 8 ∨ 9 ≤ N by omega) with h7 | h_loc_9582 | h_loc_102
    · exfalso
      have := h_arg_9639 k L (x, y) ((a (σ 2) / a (σ 3)) ^ 2 / (x + 1)) (1 / 256) 1 7 hC hxy hxt
        (by norm_num) (by norm_num) (by norm_num) (by
          rw [h7] at hz
          rw [Algebra.smul_def, div_pow, ← pow_mul, show 2 * 7 = 7 * 2 by norm_num, pow_mul, hz]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat, pow_one]
          field_simp
          ring)
      omega
    · refine ⟨h_loc_9582, ?_⟩
      subst h_loc_9582
      intro i j hij
      have key : ∀ i' j', i' ≠ j' → Transcendental k (a (σ i') / a (σ j')) := by
        intro i' j' hij' halg
        have h_loc_20698 : IsAlgebraic k (b i' / b j') := by
          have := halg.pow 8
          rwa [div_pow] at this
        have e' : b i' / b j' = exists_bounded_integral_realization (x, y) i' / exists_bounded_integral_realization (x, y) j' := by
          rw [h_loc_17970, h_loc_17970]
          show b i' / b j' = (-32 * b i' / b 3) / (-32 * b j' / b 3)
          rw [div_div_div_cancel_right₀ h_mem_2364, mul_div_mul_left _ _ (by norm_num : (-32 : L) ≠ 0)]
        exact exists_transcendental_coordinate_ratio hxy hxt i' j' hij' (e' ▸ h_loc_20698)
      have := key (σ.symm i) (σ.symm j) (fun h => hij (σ.symm.injective h))
      simpa using this
    · exfalso
      have := h_arg_9639 k L (x, y) (a (σ 2) / a (σ 3)) (1 / 16) 4 N hC hxy hxt
        (by norm_num) (by norm_num) (by omega) (by
          rw [hz, Algebra.smul_def]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat]
          ring)
      omega

end w_arith.PlaneOctic_1
