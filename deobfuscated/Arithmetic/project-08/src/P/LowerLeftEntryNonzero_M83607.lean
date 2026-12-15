module
public import P.TorsionValue_M53530

@[expose] public section

namespace Corollaries_1.PrimeResidues_3

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def binary_quadratic_value (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) : ZMod p :=
  v 0 * (J *ᵥ v) 1 - v 1 * (J *ᵥ v) 0

theorem lower_left_entry_nonzero (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a) (h_loc_21236 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0)
    (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) : J 1 0 ≠ 0 := by
  intro hlo_156
  have decode_assignment := congrFun haJ 0
  have indexed_polynomial_row := congrFun h_loc_21236 0
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, hlo_156, mul_zero,
    add_zero] at decode_assignment indexed_polynomial_row
  have h1 : J 0 0 = c := by
    have : a 0 * (J 0 0 - c) = 0 := by linear_combination decode_assignment
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha0)
  have h2 : J 0 0 = -c := by
    have : b 0 * (J 0 0 + c) = 0 := by linear_combination indexed_polynomial_row
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left analytic_polynomial_condition_of_special_linear)
  have h2p : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast this
  have : 2 * c = 0 := by linear_combination h2 - h1
  exact hc ((mul_eq_zero.1 this).resolve_left h2p)

theorem matrix_trace_and_determinant (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a) (h_loc_21236 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0)
    (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) : J 1 1 = -J 0 0 ∧ J 0 0 * J 1 1 - J 0 1 * J 1 0 = -c ^ 2 := by
  have decode_assignment := congrFun haJ 0
  have E2 := congrFun haJ 1
  have indexed_polynomial_row := congrFun h_loc_21236 0
  have finitary_prime_condition := congrFun h_loc_21236 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at decode_assignment E2 indexed_polynomial_row finitary_prime_condition
  have scaled_corrections_mem_valuation_subring : (J 0 0 - c) * (J 1 1 - c) - J 0 1 * J 1 0 = 0 := by
    have : a 0 * ((J 0 0 - c) * (J 1 1 - c) - J 0 1 * J 1 0) = 0 := by
      linear_combination (J 1 1 - c) * decode_assignment - J 1 0 * E2
    exact (mul_eq_zero.1 this).resolve_left ha0
  have BinaryPolynomial_1 : (J 0 0 + c) * (J 1 1 + c) - J 0 1 * J 1 0 = 0 := by
    have : b 0 * ((J 0 0 + c) * (J 1 1 + c) - J 0 1 * J 1 0) = 0 := by
      linear_combination (J 1 1 + c) * indexed_polynomial_row - J 1 0 * finitary_prime_condition
    exact (mul_eq_zero.1 this).resolve_left analytic_polynomial_condition_of_special_linear
  have h2p : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast this
  have trace_bound_of_entry_bounds : J 0 0 + J 1 1 = 0 := by
    have : (2 * c) * (J 0 0 + J 1 1) = 0 := by linear_combination BinaryPolynomial_1 - scaled_corrections_mem_valuation_subring
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h2p hc)
  refine ⟨by linear_combination trace_bound_of_entry_bounds, ?_⟩
  linear_combination scaled_corrections_mem_valuation_subring + c * trace_bound_of_entry_bounds

theorem det_pair_mul_vec (g : SL(2, ZMod p)) (v w : Fin 2 → ZMod p) :
    (g.1 *ᵥ v) 0 * (g.1 *ᵥ w) 1 - (g.1 *ᵥ v) 1 * (g.1 *ᵥ w) 0 = v 0 * w 1 - v 1 * w 0 := by
  have dif_105 : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [det_fin_two] at this
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * dif_105

theorem binary_quadratic_value_eq_or_neg {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ special_linear_fiber J) (v : Fin 2 → ZMod p) :
    binary_quadratic_value J (g.1 *ᵥ v) = binary_quadratic_value J v ∨ binary_quadratic_value J (g.1 *ᵥ v) = -binary_quadratic_value J v := by
  simp only [special_linear_fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · left
    have blo_104 : J *ᵥ (g.1 *ᵥ v) = g.1 *ᵥ (J *ᵥ v) := by rw [mulVec_mulVec, mulVec_mulVec, h]
    unfold binary_quadratic_value
    rw [blo_104, det_pair_mul_vec]
  · right
    have h' : J * g.1 = -(g.1 * J) := by rw [h, neg_neg]
    have blo_104 : J *ᵥ (g.1 *ᵥ v) = -(g.1 *ᵥ (J *ᵥ v)) := by
      rw [mulVec_mulVec, mulVec_mulVec, h', neg_mulVec]
    unfold binary_quadratic_value
    rw [blo_104]
    have := det_pair_mul_vec g v (J *ᵥ v)
    simp only [Pi.neg_apply]
    linear_combination -this

theorem opposite_eigenvectors_special_linear_action (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_loc_21236 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) {g : SL(2, ZMod p)}
    (hg : g ∈ special_linear_fiber J) (hlo_156 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    g 1 1 = -g 0 0 ∧ g 0 1 * J 1 0 = -2 * J 0 0 * g 0 0 ∧ g 0 0 ^ 2 = -1 := by
  have h_loc_9291 := lower_left_entry_nonzero hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear
  have dif_105 : g.1 0 0 * g.1 1 1 = 1 := by
    have := g.2
    rw [det_fin_two, hlo_156, mul_zero, sub_zero] at this
    exact this
  simp only [special_linear_fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exfalso
    have frame_sub_ne_zero := congrFun (congrFun h 1) 0
    have symplectic_entry_eq_dot_product := congrFun (congrFun h 0) 0
    simp only [mul_apply, Fin.sum_univ_two, hlo_156, zero_mul, mul_zero, zero_add, add_zero] at frame_sub_ne_zero symplectic_entry_eq_dot_product
    have hd : g.1 1 1 = g.1 0 0 := by
      have : J 1 0 * (g.1 1 1 - g.1 0 0) = 0 := by linear_combination frame_sub_ne_zero
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h_loc_9291)
    have hb : g.1 0 1 = 0 := by
      have : J 1 0 * g.1 0 1 = 0 := by linear_combination symplectic_entry_eq_dot_product
      exact (mul_eq_zero.1 this).resolve_left h_loc_9291
    rw [hd] at dif_105
    have hsq : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination dif_105
    rcases mul_eq_zero.1 hsq with hx | hx
    · apply h1
      have hx' : g.1 0 0 = 1 := sub_eq_zero.1 hx
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx', hb, hlo_156, hd]
    · apply h2
      have hx' : g.1 0 0 = -1 := eq_neg_of_add_eq_zero_left hx
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx', hb, hlo_156, hd]
  · have frame_sub_ne_zero := congrFun (congrFun h 1) 0
    have symplectic_entry_eq_dot_product := congrFun (congrFun h 0) 0
    simp only [Matrix.neg_apply, mul_apply, Fin.sum_univ_two, hlo_156, zero_mul, mul_zero, zero_add,
      add_zero] at frame_sub_ne_zero symplectic_entry_eq_dot_product
    have hd : g.1 1 1 = -g.1 0 0 := by
      have : J 1 0 * (g.1 1 1 + g.1 0 0) = 0 := by linear_combination frame_sub_ne_zero
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left h_loc_9291)
    refine ⟨hd, by linear_combination symplectic_entry_eq_dot_product, ?_⟩
    rw [hd] at dif_105
    linear_combination -dif_105

theorem special_linear_action_of_eigenvectors (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_loc_21236 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) {g : SL(2, ZMod p)}
    (hg : g ∈ special_linear_fiber J) (hlo_156 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    g 0 0 ^ 2 = -1 :=
  (opposite_eigenvectors_special_linear_action hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear hg hlo_156 h1 h2).2.2

theorem card_sqrt_neg_one_le_two :
    (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).card ≤ 2 := by
  by_cases eva_108 : (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).Nonempty
  · obtain ⟨r, hr⟩ := eva_108
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    calc (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).card ≤ ({r, -r} : Finset (ZMod p)).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : (x - r) * (x + r) = 0 := by linear_combination hx - hr
          rcases mul_eq_zero.1 this with h | h
          · simp [sub_eq_zero.1 h]
          · simp [eq_neg_of_add_eq_zero_left h]
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.1 eva_108]
    simp

theorem card_triangular_fiber_le (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_loc_21236 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) :
    ((special_linear_fiber J).filter fun g => g 1 0 = 0 ∧ g ≠ 1 ∧ g ≠ -1).card ≤ 2 := by
  have h_loc_9291 := lower_left_entry_nonzero hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear
  refine le_trans (Finset.card_le_card_of_injOn (fun g : SL(2, ZMod p) => g 0 0) ?_ ?_)
    card_sqrt_neg_one_le_two
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact special_linear_action_of_eigenvectors hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  · intro g hg g' hg' hgg
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg hg'
    simp only at hgg
    obtain ⟨d1, c1, -⟩ := opposite_eigenvectors_special_linear_action hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    obtain ⟨d2, c2, -⟩ :=
      opposite_eigenvectors_special_linear_action hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear hg'.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2
    have hei_103 : g.1 0 1 = g'.1 0 1 := by
      have : J 1 0 * (g.1 0 1 - g'.1 0 1) = 0 := by linear_combination c1 - c2 - 2 * J 0 0 * hgg
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h_loc_9291)
    ext i j
    fin_cases i <;> fin_cases j
    · exact hgg
    · exact hei_103
    · simp [hg.2.1, hg'.2.1]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [d1, d2, hgg]



theorem two_ne_zero_of_prime_ge_five (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem trace_eq_two_of_fixed_vector {h : SL(2, ZMod p)} {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0)
    (hfix : h.1 *ᵥ v = v) : h 0 0 + h 1 1 = 2 := by
  have h0 : (h.1 - 1) *ᵥ v = 0 := by rw [sub_mulVec, one_mulVec, hfix, sub_self]
  have dif_105 : (h.1 - 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, wed_100, h0⟩
  have exists_normalized_moment_derivative : h.1.det = 1 := h.2
  rw [det_fin_two] at dif_105 exists_normalized_moment_derivative
  simp only [Matrix.sub_apply, one_apply_eq, one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at dif_105
  linear_combination exists_normalized_moment_derivative - dif_105

theorem twisted_centralizer_fixed_vector (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {c : ZMod p}
    (hc : c ≠ 0) (hl : J 1 0 ≠ 0) (trace_bound_of_entry_bounds : J 1 1 = -J 0 0)
    (dif_105 : J 0 0 * J 1 1 - J 0 1 * J 1 0 = -c ^ 2) {h : SL(2, ZMod p)}
    (hh : h.1 * J = J * h.1 ∨ h.1 * J = -(J * h.1)) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0)
    (hfix : h.1 *ᵥ v = v) : h = 1 := by
  have htwo := trace_eq_two_of_fixed_vector wed_100 hfix
  have h2 := two_ne_zero_of_prime_ge_five hp
  have exists_normalized_moment_derivative : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have hd : h.1.det = 1 := h.2
    rwa [det_fin_two] at hd
  have hC : J 0 0 ^ 2 + J 0 1 * J 1 0 = c ^ 2 := by
    rw [trace_bound_of_entry_bounds] at dif_105
    linear_combination -dif_105
  rcases hh with hh | hh
  · have symplectic_entry_eq_dot_product := congrFun (congrFun hh 0) 0
    have frame_sub_ne_zero := congrFun (congrFun hh 1) 0
    simp only [mul_apply, Fin.sum_univ_two] at symplectic_entry_eq_dot_product frame_sub_ne_zero
    have h1 : h 0 1 * J 1 0 = J 0 1 * h 1 0 := by linear_combination symplectic_entry_eq_dot_product
    have h3 : J 1 0 * (h 0 0 - h 1 1) = 2 * J 0 0 * h 1 0 := by
      rw [trace_bound_of_entry_bounds] at frame_sub_ne_zero
      linear_combination -frame_sub_ne_zero
    have hz : 4 * c ^ 2 * h 1 0 ^ 2 = 0 := by
      linear_combination (-4 * h 1 0 ^ 2) * hC -
        (2 * J 0 0 * h 1 0 + J 1 0 * (h 0 0 - h 1 1)) * h3 - 4 * J 1 0 * h 1 0 * h1 +
        J 1 0 ^ 2 * (h 0 0 + h 1 1 + 2) * htwo - 4 * J 1 0 ^ 2 * exists_normalized_moment_derivative
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hz' : h 1 0 = 0 := by
      rcases mul_eq_zero.1 hz with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' h4
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h'') hc
      · exact pow_eq_zero_iff two_ne_zero |>.1 h'
    have hy : h 0 1 = 0 := by
      rw [hz', mul_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right hl
    have hxw : h 0 0 = h 1 1 := by
      rw [hz', mul_zero] at h3
      have := (mul_eq_zero.1 h3).resolve_left hl
      linear_combination this
    have hx : h 0 0 = 1 := by
      have : 2 * (h 0 0 - 1) = 0 := by linear_combination htwo + hxw
      have := (mul_eq_zero.1 this).resolve_left h2
      linear_combination this
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using hx
    · simpa using hy
    · simpa using hz'
    · simpa [← hxw] using hx
  · have frame_sub_ne_zero := congrFun (congrFun hh 1) 0
    simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at frame_sub_ne_zero
    rw [trace_bound_of_entry_bounds] at frame_sub_ne_zero
    have hs : J 1 0 * (h 0 0 + h 1 1) = 0 := by linear_combination frame_sub_ne_zero
    have := (mul_eq_zero.1 hs).resolve_left hl
    rw [htwo] at this
    exact absurd this h2

theorem inverse_twisted_commutation {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} {s : ZMod p}
    (hs : s * s = 1) (e : g.1 * J = s • (J * g.1)) : (g⁻¹).1 * J = s • (J * (g⁻¹).1) := by
  have hl : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hr : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have e' : J * g.1 = s • (g.1 * J) := by
    rw [e, smul_smul, hs, one_smul]
  calc (g⁻¹).1 * J = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_one]
    _ = s • ((g⁻¹).1 * g.1 * J * (g⁻¹).1) := by
        rw [e', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (g⁻¹).1 g.1 J]
    _ = s • (J * (g⁻¹).1) := by rw [hl, Matrix.one_mul]

theorem commute_up_to_sign_of_mem_fiber {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ special_linear_fiber J) : ∃ s : ZMod p, s * s = 1 ∧ (s = 1 ∨ s = -1) ∧
      g.1 * J = s • (J * g.1) := by
  simp only [special_linear_fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exact ⟨1, by ring, Or.inl rfl, by rw [h, one_smul]⟩
  · exact ⟨-1, by ring, Or.inr rfl, by rw [h, neg_one_smul]⟩

theorem opposite_eigenvector_criterion (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_loc_21236 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0)
    {g g' : SL(2, ZMod p)} (hg : g ∈ special_linear_fiber J) (hg' : g' ∈ special_linear_fiber J)
    (e : g.1 *ᵥ v = g'.1 *ᵥ v) : g = g' := by
  have hl := lower_left_entry_nonzero hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear
  obtain ⟨trace_bound_of_entry_bounds, dif_105⟩ := matrix_trace_and_determinant hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear
  obtain ⟨s, hss, hs1, hs⟩ := commute_up_to_sign_of_mem_fiber hg
  obtain ⟨s', hss', h_le_4980, hs'⟩ := commute_up_to_sign_of_mem_fiber hg'
  have hi := inverse_twisted_commutation hss' hs'
  have hm : (g'⁻¹ * g).1 = (g'⁻¹).1 * g.1 := rfl
  have height_bound_prod : (g'⁻¹ * g).1 * J = (s * s') • (J * (g'⁻¹ * g).1) := by
    rw [hm, Matrix.mul_assoc, hs, Matrix.mul_smul, ← Matrix.mul_assoc, hi,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have h_loc_25190 : (g'⁻¹ * g).1 * J = J * (g'⁻¹ * g).1 ∨ (g'⁻¹ * g).1 * J = -(J * (g'⁻¹ * g).1) := by
    rcases hs1 with rfl | rfl <;> rcases h_le_4980 with rfl | rfl
    · left; simpa using height_bound_prod
    · right; simpa using height_bound_prod
    · right; simpa using height_bound_prod
    · left; simpa using height_bound_prod
  have hfix : (g'⁻¹ * g).1 *ᵥ v = v := by
    have level_ne_one : (g'⁻¹).1 * g'.1 = 1 := congrArg Subtype.val (inv_mul_cancel g')
    rw [hm, ← mulVec_mulVec, e, mulVec_mulVec, level_ne_one, one_mulVec]
  have h1 := twisted_centralizer_fixed_vector hp hc hl trace_bound_of_entry_bounds dif_105 h_loc_25190 wed_100 hfix
  exact (inv_mul_eq_one.1 h1).symm

theorem prime_matrix_vector_criterion (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_loc_21236 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0)
    (w : Fin 2 → ZMod p) : ((special_linear_fiber J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  refine (Finset.card_le_one.2 fun g hg g' hg' => ?_).trans (by norm_num)
  simp only [Finset.mem_filter] at hg hg'
  exact opposite_eigenvector_criterion hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear wed_100 hg.1 hg'.1 (hg.2.trans hg'.2.symm)

theorem card_special_linear_fiber_le (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_loc_21236 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) :
    (special_linear_fiber J).card ≤ 2 * p := by
  have hl := lower_left_entry_nonzero hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear
  obtain ⟨trace_bound_of_entry_bounds, dif_105⟩ := matrix_trace_and_determinant hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear
  set α : Fin 2 → ZMod p := ![c + J 0 0, J 1 0] with h_loc_7181
  have hα : α ≠ 0 := fun h => hl (by simpa [α] using congrFun h 1)
  have h_loc_9875 : J *ᵥ α = c • α := by
    ext i
    fin_cases i
    · simp only [α, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
      rw [trace_bound_of_entry_bounds] at dif_105
      linear_combination -dif_105
    · simp only [α, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      rw [trace_bound_of_entry_bounds]
      ring
  have hK : ∀ μ : ZMod p, (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = μ • u).card ≤ p := by
    intro μ
    calc (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = μ • u).card
        ≤ (Finset.univ : Finset (ZMod p)).card := by
          refine Finset.card_le_card_of_injOn (fun u => u 1) (by intro u _; simp) ?_
          intro u hu u' hu' e
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu hu'
          have h1 := congrFun hu 1
          have h_loc_21736 := congrFun hu' 1
          simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h1 h_loc_21736
          have e' : u 1 = u' 1 := e
          have h0 : u 0 = u' 0 := by
            apply mul_left_cancel₀ hl
            linear_combination h1 - h_loc_21736 + (μ - J 1 1) * e'
          funext i
          fin_cases i
          · exact h0
          · exact e'
      _ = p := by simp [ZMod.card]
  have hinj : Set.InjOn (fun g : SL(2, ZMod p) => g.1 *ᵥ α) (special_linear_fiber J) :=
    fun g hg g' hg' e => opposite_eigenvector_criterion hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear hα hg hg' e
  have hsub : (special_linear_fiber J).image (fun g : SL(2, ZMod p) => g.1 *ᵥ α) ⊆
      (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = c • u) ∪
        (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = (-c) • u) := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hu
    simp only [special_linear_fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hg with h | h
    · left
      rw [mulVec_mulVec, ← h, ← mulVec_mulVec, h_loc_9875, mulVec_smul]
    · right
      have h' : J * g.1 = -(g.1 * J) := by rw [h, neg_neg]
      rw [mulVec_mulVec, h', neg_mulVec, ← mulVec_mulVec, h_loc_9875, mulVec_smul]
      simp
  calc (special_linear_fiber J).card
      = ((special_linear_fiber J).image fun g : SL(2, ZMod p) => g.1 *ᵥ α).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ p + p := add_le_add (hK c) (hK (-c))
    _ = 2 * p := by ring

end Corollaries_1.PrimeResidues_3
