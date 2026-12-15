module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace Corollaries_1

open Complex Finset Matrix Real

namespace selected_levels_weight_existence

def ternary_weight (a : ZMod 3) : ℤ := ![0, 1, -1] a

def ternary_weight_1 (u : Fin 3 → ZMod 3) : ℤ :=
  if u 0 + u 1 + u 2 = 0 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 2 then ternary_weight (u 0 - u 1) else 0

def octary_weight (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, -1, 0, 1] a

def residue_weight_left (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, 1, 0, -1] a

def residue_weight_right (c : ZMod 8) : ℤ := ![1, 0, 1, 0, -1, 0, -1, 0] c

def lift_residue_mod_sixteen (a : ZMod 8) : ZMod 16 := ![0, 1, 4, 9, 0, 9, 4, 1] a

def residue_triple_exponent (a b c : ZMod 8) : ℤ :=
  octary_weight a * if c = 0 ∨ c = 4 then residue_weight_right c else residue_weight_left a * residue_weight_left b * residue_weight_right c

def residue_triple_weight (n : ℕ) (w : Fin 3 → ZMod 8) : ℤ :=
  if 4 * (w 0 + w 1 + w 2) = 0 ∧
      lift_residue_mod_sixteen (w 0) + lift_residue_mod_sixteen (w 1) + lift_residue_mod_sixteen (w 2) = 2 * (n : ZMod 16) then
    if 4 * w 2 = 0 then residue_triple_exponent (w 0) (w 1) (w 2)
    else if 4 * w 0 = 0 then residue_triple_exponent (w 1) (w 2) (w 0) else residue_triple_exponent (w 2) (w 0) (w 1)
  else 0

def ternary_integer_form (n : ℕ) (v : Fin 3 → ℤ) : ℤ :=
  ternary_weight_1 (fun i => (v i : ZMod 3)) * residue_triple_weight n (fun i => (v i : ZMod 8))

def exists_same_power_classes_generated (c : Fin 6) (a : ZMod 8) : ℤ :=
  ![![0, 1, 0, -1, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1, 0, -1], ![0, 1, 0, -1, 0, 1, 0, -1],
    ![0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, -1, 0]] c a

def six_index_map : Fin 6 → Fin 6 := ![0, 1, 5, 4, 3, 2]

def witt_column_lift : Fin 6 → ZMod 8 := ![1, 1, 2, 0, 1, 1]

def algebraic_search_list (n : ℕ) (j : Fin 6) (i : Fin 3) : Fin 6 :=
  if n = 1 ∨ n = 13 then ![![4, 0, 3], ![4, 3, 0], ![3, 4, 0], ![0, 4, 3], ![0, 3, 4], ![3, 0, 4]] j i
  else ![![5, 1, 2], ![5, 2, 1], ![2, 5, 1], ![1, 5, 2], ![1, 2, 5], ![2, 1, 5]] j i

def matrix_index_coefficient (n : ℕ) (j : Fin 6) : ℤ := if (n = 7 ∨ n = 13) ∧ j.val % 2 = 1 then -1 else 1

def matrix_coefficient (n : ℕ) : ℤ := if n = 1 ∨ n = 19 then 1 else -1

theorem predicate_fin_three {α : Type*} (w : Fin 3 → α) : ![w 0, w 1, w 2] = w := by
  ext i; fin_cases i <;> rfl

theorem ternary_weight_sq (a b c : ZMod 3) :
    ternary_weight_1 ![a, b, c] ^ 2 = if a + b + c = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 2 then 1 else 0 := by
  revert a b c; decide +kernel

theorem octary_weight_sq {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    residue_triple_weight n ![a, b, c] ^ 2 = if 4 * (a + b + c) = 0 ∧
      lift_residue_mod_sixteen a + lift_residue_mod_sixteen b + lift_residue_mod_sixteen c = 2 * (n : ZMod 16) then 1 else 0 := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem lifted_square_eq_square (r : ZMod 16) : lift_residue_mod_sixteen (r.val : ZMod 8) = r ^ 2 := by
  revert r; decide +kernel

theorem square_lift_int_cast (z : ℤ) : lift_residue_mod_sixteen (z : ZMod 8) = ((z ^ 2 : ℤ) : ZMod 16) := by
  have h : (((z : ZMod 16).cast : ZMod 8)) = (z : ZMod 8) := ZMod.cast_intCast (by norm_num) z
  rw [ZMod.cast_eq_val] at h
  rw [← h, lifted_square_eq_square]; push_cast; rfl

theorem octary_weight_product_expansion {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    2 * residue_triple_weight n ![a, b, c] = ∑ j, matrix_index_coefficient n j * ∏ i, exists_same_power_classes_generated (algebraic_search_list n j i) (![a, b, c] i) := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem dual_weight_product_expansion {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    ∑ j, matrix_index_coefficient n j * ∏ i, exists_same_power_classes_generated (six_index_map (algebraic_search_list n j i)) (![a, b, c] i) =
      2 * matrix_coefficient n * residue_triple_weight n ![a, b, c] := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem witt_fiber_sum_periodic (c : Fin 6) (s x : ZMod 8) (hs : s ^ 2 = 1) (k : ZMod 8) :
    (∑ a ∈ univ.filter (fun a => s * x * a = k + 4), exists_same_power_classes_generated c a) -
        exists_same_power_classes_generated (six_index_map c) x * ∑ a ∈ univ.filter (fun a => s * witt_column_lift c * a = k + 4), exists_same_power_classes_generated c a =
      (∑ a ∈ univ.filter (fun a => s * x * a = k), exists_same_power_classes_generated c a) -
        exists_same_power_classes_generated (six_index_map c) x * ∑ a ∈ univ.filter (fun a => s * witt_column_lift c * a = k), exists_same_power_classes_generated c a := by
  revert c s x k; decide +kernel

theorem ternary_fiber_sum_difference (t a b c : ZMod 3) (ht : t ≠ 0) (k : ZMod 3) :
    (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = k),
        ternary_weight_1 ![u.1, u.2.1, u.2.2]) - ternary_weight_1 ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = k),
          ternary_weight_1 ![u.1, u.2.1, u.2.2] =
      (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = 0),
        ternary_weight_1 ![u.1, u.2.1, u.2.2]) - ternary_weight_1 ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = 0),
          ternary_weight_1 ![u.1, u.2.1, u.2.2] := by
  revert t a b c k; decide +kernel

theorem fin_eq_of_residues_three_eight : ∀ a b : Fin 24, ((a : ℕ) : ZMod 3) = ((b : ℕ) : ZMod 3) →
    ((a : ℕ) : ZMod 8) = ((b : ℕ) : ZMod 8) → a = b := by
  decide +kernel

theorem lattice_weight_periodic (n : ℕ) (v w : Fin 3 → ℤ) : ternary_integer_form n (v + 24 • w) = ternary_integer_form n v := by
  have h3 : (24 : ZMod 3) = 0 := by decide
  have h_loc_9582 : (24 : ZMod 8) = 0 := by decide
  simp [ternary_integer_form, h3, h_loc_9582]

theorem lattice_weight_sq {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (v : Fin 3 → ℤ) :
    ternary_integer_form n v ^ 2 = if (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] then 1 else 0 := by
  have spe_100 : ternary_weight_1 (fun i => (v i : ZMod 3)) ^ 2 = _ := ternary_weight_sq (v 0) (v 1) (v 2)
  have differential_control_of_integrality : residue_triple_weight n (fun i => (v i : ZMod 8)) ^ 2 = _ := octary_weight_sq hn (v 0) (v 1) (v 2)
  have ist_101 := ZMod.intCast_eq_intCast_iff' (v 0 + v 1 + v 2) 0 3
  have ite_101 := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) 2 3
  have ite_102 := ZMod.intCast_eq_intCast_iff' (4 * (v 0 + v 1 + v 2)) 0 8
  have fou_104 := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) (2 * n) 16
  push_cast at ist_101 ite_101 ite_102 fou_104
  rw [ternary_integer_form, mul_pow, spe_100, differential_control_of_integrality, square_lift_int_cast, square_lift_int_cast, square_lift_int_cast]
  push_cast
  simp only [ist_101, ite_101, ite_102, fou_104]
  have hq : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hq, Fin.sum_univ_three]
  unfold Int.ModEq
  generalize v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = q
  generalize v 0 + v 1 + v 2 = s
  rcases hn with rfl | rfl | rfl | rfl <;> split_ifs <;> omega

theorem sum_character_eq_sum_fibres {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m] (f : ι → ℤ) (e : ι → ZMod m) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) =
      ∑ k, ((∑ i ∈ univ.filter (fun i => e i = k), f i : ℤ) : ℂ) * ZMod.stdAddChar k := by
  rw [← Finset.sum_fiberwise univ e]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem character_sum_zero_of_period_four (d : ZMod 8 → ℤ) (hd : ∀ k, d (k + 4) = d k) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h4 : (ZMod.stdAddChar (4 : ZMod 8) : ℂ) = -1 := by
    rw [ZMod.stdAddChar_apply, show (4 : ZMod 8) = ((4 : ℤ) : ZMod 8) by norm_num, ZMod.toCircle_intCast,
      show 2 * (π : ℂ) * I * ((4 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) = π * I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have h := Fintype.sum_equiv (Equiv.addRight (4 : ZMod 8))
    (fun k => (d (k + 4) : ℂ) * ZMod.stdAddChar (k + 4)) (fun k => (d k : ℂ) * ZMod.stdAddChar k)
    (fun _ => by simp only [Equiv.coe_addRight])
  simp only [hd, AddChar.map_add_eq_mul, h4, mul_neg, mul_one, sum_neg_distrib] at h
  linear_combination -h / 2

theorem character_sum_zero_of_constant (d : ZMod 3 → ℤ) (hd : ∀ k, d k = d 0) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 one_ne_zero)
  simp only [AddChar.mulShift_apply, one_mul] at h
  rw [sum_congr rfl fun k _ => by rw [hd k], ← mul_sum, h, mul_zero]

theorem fiber_difference_period_four {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 8) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k + 4), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k + 4), f' i =
      (∑ i ∈ univ.filter (fun i => e i = k), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, sum_character_eq_sum_fibres f e, sum_character_eq_sum_fibres f' e', mul_sum, ← sum_sub_distrib]
  convert character_sum_zero_of_period_four (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem fiber_difference_constant {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 3) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i =
      (∑ i ∈ univ.filter (fun i => e i = 0), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = 0), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, sum_character_eq_sum_fibres f e, sum_character_eq_sum_fibres f' e', mul_sum, ← sum_sub_distrib]
  convert character_sum_zero_of_constant (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem sum_fin_three_eq_sum_triple {α M : Type*} [Fintype α] [AddCommMonoid M] (F : (Fin 3 → α) → M) :
    ∑ u, F u = ∑ p : α × α × α, F ![p.1, p.2.1, p.2.2] :=
  Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2), fun p => ![p.1, p.2.1, p.2.2], fun u => predicate_fin_three u,
    fun _ => rfl⟩ _ _ fun u => congrArg F (predicate_fin_three u).symm

noncomputable def cubic_phase (t : ZMod 3) : ℂ :=
  ∑ u : Fin 3 → ZMod 3, (ternary_weight_1 u : ℂ) * ZMod.stdAddChar (t * (![2, 1, 0] ⬝ᵥ u))

theorem ternary_weight_fourier_transform (t : ZMod 3) (ht : t ≠ 0) (x : Fin 3 → ZMod 3) :
    ∑ u : Fin 3 → ZMod 3, (ternary_weight_1 u : ℂ) * ZMod.stdAddChar (t * (x ⬝ᵥ u)) =
      ternary_weight_1 x * cubic_phase t := by
  have key := fiber_difference_constant (fun u : ZMod 3 × ZMod 3 × ZMod 3 => ternary_weight_1 ![u.1, u.2.1, u.2.2])
    (fun u => ternary_weight_1 ![u.1, u.2.1, u.2.2]) (fun u => t * (x 0 * u.1 + x 1 * u.2.1 + x 2 * u.2.2))
    (fun u => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2)) (ternary_weight_1 ![x 0, x 1, x 2])
    (ternary_fiber_sum_difference t (x 0) (x 1) (x 2) ht)
  rw [predicate_fin_three] at key
  rw [cubic_phase, sum_fin_three_eq_sum_triple, sum_fin_three_eq_sum_triple]
  convert key using 4 <;> simp [dotProduct, Fin.sum_univ_three]

noncomputable def residue_phase (c : Fin 6) (s : ZMod 8) : ℂ :=
  ∑ a, (exists_same_power_classes_generated c a : ℂ) * ZMod.stdAddChar (s * witt_column_lift c * a)

theorem witt_weight_fourier_transform (c : Fin 6) (s : ZMod 8) (hs : s ^ 2 = 1) (x : ZMod 8) :
    ∑ a, (exists_same_power_classes_generated c a : ℂ) * ZMod.stdAddChar (s * x * a) = exists_same_power_classes_generated (six_index_map c) x * residue_phase c s :=
  fiber_difference_period_four (exists_same_power_classes_generated c) (exists_same_power_classes_generated c) (fun a => s * x * a) (fun a => s * witt_column_lift c * a)
    (exists_same_power_classes_generated (six_index_map c) x) (witt_fiber_sum_periodic c s x hs)

theorem fourier_product_factorization (s : ZMod 8) (x : Fin 3 → ZMod 8) (f : Fin 3 → ZMod 8 → ℤ) :
    ∑ w : Fin 3 → ZMod 8, (∏ i, (f i (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      ∏ i, ∑ a, (f i a : ℂ) * ZMod.stdAddChar (s * x i * a) := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun w _ => ?_
  simp only [dotProduct, Fin.sum_univ_three, Fin.prod_univ_three, mul_add, mul_assoc,
    AddChar.map_add_eq_mul]
  ring

theorem valuation_polynomial_product_formula {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (j : Fin 6) :
    ∏ i, residue_phase (algebraic_search_list n j i) s = ∏ i, residue_phase (algebraic_search_list n 0 i) s := by
  rcases hn with rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [algebraic_search_list, Fin.prod_univ_three, mul_comm, mul_left_comm, mul_assoc]

theorem octary_weight_fourier_transform {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (hs : s ^ 2 = 1)
    (x : Fin 3 → ZMod 8) :
    ∑ w : Fin 3 → ZMod 8, (residue_triple_weight n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      residue_triple_weight n x * (matrix_coefficient n * ∏ i, residue_phase (algebraic_search_list n 0 i) s) := by
  have hB : ∀ w : Fin 3 → ZMod 8, (residue_triple_weight n w : ℂ) =
      ∑ j, (matrix_index_coefficient n j : ℂ) / 2 * ∏ i, (exists_same_power_classes_generated (algebraic_search_list n j i) (w i) : ℂ) := by
    intro w
    have h := octary_weight_product_expansion hn (w 0) (w 1) (w 2)
    rw [predicate_fin_three] at h
    have h' := congrArg (fun z : ℤ => (z : ℂ)) h
    push_cast at h'
    have e : ∑ j, (matrix_index_coefficient n j : ℂ) / 2 * ∏ i, (exists_same_power_classes_generated (algebraic_search_list n j i) (w i) : ℂ) =
        (∑ j, (matrix_index_coefficient n j : ℂ) * ∏ i, (exists_same_power_classes_generated (algebraic_search_list n j i) (w i) : ℂ)) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by ring
    rw [e, ← h']
    ring
  have step : ∀ j, ∑ w : Fin 3 → ZMod 8, (∏ i, (exists_same_power_classes_generated (algebraic_search_list n j i) (w i) : ℂ)) *
      ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
        (∏ i, (exists_same_power_classes_generated (six_index_map (algebraic_search_list n j i)) (x i) : ℂ)) * ∏ i, residue_phase (algebraic_search_list n 0 i) s := by
    intro j
    rw [fourier_product_factorization]
    simp only [witt_weight_fourier_transform _ s hs]
    rw [prod_mul_distrib, valuation_polynomial_product_formula hn]
  have h := dual_weight_product_expansion hn (x 0) (x 1) (x 2)
  rw [predicate_fin_three] at h
  have h' := congrArg (fun z : ℤ => (z : ℂ)) h
  push_cast at h'
  calc ∑ w : Fin 3 → ZMod 8, (residue_triple_weight n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w))
      = ∑ w : Fin 3 → ZMod 8, ∑ j, (matrix_index_coefficient n j : ℂ) / 2 *
          ((∏ i, (exists_same_power_classes_generated (algebraic_search_list n j i) (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w))) := by
        refine sum_congr rfl fun w _ => ?_
        rw [hB w, sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, (matrix_index_coefficient n j : ℂ) / 2 * ((∏ i, (exists_same_power_classes_generated (six_index_map (algebraic_search_list n j i)) (x i) : ℂ)) *
          ∏ i, residue_phase (algebraic_search_list n 0 i) s) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← mul_sum, step]
    _ = (∑ j, (matrix_index_coefficient n j : ℂ) * ∏ i, (exists_same_power_classes_generated (six_index_map (algebraic_search_list n j i)) (x i) : ℂ)) *
          (∏ i, residue_phase (algebraic_search_list n 0 i) s) / 2 := by
        rw [sum_mul, sum_div]
        exact sum_congr rfl fun j _ => by ring
    _ = residue_triple_weight n x * (matrix_coefficient n * ∏ i, residue_phase (algebraic_search_list n 0 i) s) := by
        rw [h']
        ring

theorem exp_eq_product_residue_characters (t D : ℤ) :
    Complex.exp (-2 * π * I * t * D / 24) =
      ZMod.stdAddChar ((t * D : ℤ) : ZMod 3) * ZMod.stdAddChar ((-3 * t * D : ℤ) : ZMod 8) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ZMod.toCircle_intCast,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

def residue_coordinates_1 (y : Fin 3 → Fin 24) : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) :=
  (fun i => ((y i : ℕ) : ZMod 3), fun i => ((y i : ℕ) : ZMod 8))

theorem residue_coordinates_bijective : Function.Bijective residue_coordinates_1 := by
  refine (Fintype.bijective_iff_injective_and_card residue_coordinates_1).2 ⟨fun y y' h => funext fun i => ?_, ?_⟩
  · exact fin_eq_of_residues_three_eight (y i) (y' i) (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i)
  · simp [ZMod.card]

theorem ternary_fourier_transform_scalar {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (t : ℤ) (ht : IsCoprime t 6) :
    ∃ c : ℂ, ∀ x : Fin 3 → ℤ, ∑ y : Fin 3 → Fin 24, (ternary_integer_form n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) = c * ternary_integer_form n x := by
  have h3 : (t : ZMod 3) ≠ 0 := fun h => by
    have := ht.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd t 3).1 h) (by norm_num)
    norm_num [Int.isUnit_iff] at this
  have h_loc_9582 : ((-3 * t : ℤ) : ZMod 8) ^ 2 = 1 := by
    have h2 : ¬ (2 : ℤ) ∣ t := fun h => by
      have := ht.isUnit_of_dvd' h (by norm_num)
      norm_num [Int.isUnit_iff] at this
    have hr : (-3 * t) % 8 = 1 ∨ (-3 * t) % 8 = 3 ∨ (-3 * t) % 8 = 5 ∨ (-3 * t) % 8 = 7 := by omega
    have e := ZMod.intCast_mod (-3 * t) 8
    rw [Nat.cast_ofNat] at e
    rw [← e]
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  refine ⟨cubic_phase t * (matrix_coefficient n * ∏ i, residue_phase (algebraic_search_list n 0 i) ((-3 * t : ℤ) : ZMod 8)),
    fun x => ?_⟩
  have hsplit : ∀ y : Fin 3 → Fin 24, (ternary_integer_form n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) =
        ((ternary_weight_1 (residue_coordinates_1 y).1 : ℂ) *
          ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ (residue_coordinates_1 y).1))) *
        ((residue_triple_weight n (residue_coordinates_1 y).2 : ℂ) *
          ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ (residue_coordinates_1 y).2))) := by
    intro y
    rw [exp_eq_product_residue_characters]
    simp only [ternary_integer_form, residue_coordinates_1, dotProduct, Int.cast_natCast]
    push_cast
    ring
  have hsum := residue_coordinates_bijective.sum_comp (fun p : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) =>
    ((ternary_weight_1 p.1 : ℂ) * ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ p.1))) *
    ((residue_triple_weight n p.2 : ℂ) *
      ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ p.2))))
  rw [sum_congr rfl fun y _ => hsplit y, hsum, Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, ternary_weight_fourier_transform _ h3, octary_weight_fourier_transform hn _ h_loc_9582]
  simp only [ternary_integer_form]
  push_cast
  ring

end selected_levels_weight_existence

open selected_levels_weight_existence in
theorem exists_modular_weight_for_selected_indices : selected_levels_weight_existence := fun _ hn =>
  ⟨ternary_integer_form _, lattice_weight_sq hn, lattice_weight_periodic _, ternary_fourier_transform_scalar hn⟩

end Corollaries_1
