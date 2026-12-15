module
public import P.ExistsUniformParameterBound_M47499
public import P.PrimrecPow_M78238

@[expose] public section

noncomputable section

namespace Corollaries_1

open Polynomial AbcStatement_1

private lemma exists_combined_coordinate_family (y : ℕ) : ∑ i ∈ Finset.range 3, y ^ i = 1 + y + y ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma solution_bound_three_five :
    ∀ x y m n : ℕ, dedekind_parameter_condition x y m n → n = 3 → m = 5 → x ≤ 5 ∧ y ≤ 5 ∧ m ≤ 5 ∧ n ≤ 5 := by
  intro x y m n hs hn hm
  subst hn hm
  obtain ⟨hx2, hxy, -, -, hsum⟩ := hs
  rw [exists_combined_coordinate_family] at hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at hsum
  have local_valuation_transfer_of_variable_family : (2 * y + 1) ^ 2 = 4 * x ^ 4 + 4 * x ^ 3 + 4 * x ^ 2 + 4 * x + 1 := by nlinarith
  have hx : x = 2 := by
    by_contra hx
    have hx3 : 3 ≤ x := by omega
    rcases le_or_gt (2 * y + 1) (2 * x ^ 2 + x) with h | h
    · have := Nat.mul_le_mul h h
      nlinarith
    · have h' : 2 * x ^ 2 + x + 1 ≤ 2 * y + 1 := h
      have := Nat.mul_le_mul h' h'
      nlinarith
  subst hx
  have : y ≤ 5 := by nlinarith
  omega

private def auxiliary_integer_cubic : ℤ[X] := C 4 * X ^ 3 + C 4 * X ^ 2 + C 4 * X + C 1

private lemma three_le_cubic_parameter : 3 ≤ integer_polynomial_size_1 auxiliary_integer_cubic := by
  classical
  set g := auxiliary_integer_cubic.map (Int.castRingHom ℂ) with hg'
  have hg : g = C 4 * X ^ 3 + C 4 * X ^ 2 + C 4 * X + C 1 := by
    simp only [hg', auxiliary_integer_cubic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, map_ofNat, map_one, Polynomial.map_ofNat, Polynomial.map_one]
  have exists_weighted_homogeneous_monic_relation : g.natDegree = 3 := by rw [hg]; exact natDegree_cubic (by norm_num)
  have hg0 : g ≠ 0 := by intro h; rw [h] at exists_weighted_homogeneous_monic_relation; simp at exists_weighted_homogeneous_monic_relation
  have h_loc_2456 : ∀ z : ℂ, g.rootMultiplicity z ≤ 1 := by
    intro z
    by_contra h
    rw [not_le, one_lt_rootMultiplicity_iff_isRoot hg0] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : g.eval z = 4 * z ^ 3 + 4 * z ^ 2 + 4 * z + 1 := by rw [hg]; simp
    have e2 : (derivative g).eval z = 12 * z ^ 2 + 8 * z + 4 := by
      rw [hg]; simp; ring
    rw [IsRoot.def, e1] at h1
    rw [IsRoot.def, e2] at h2
    have : (19 : ℂ) = 0 := by
      linear_combination (-48 * z - 17) * h1 + (16 * z ^ 2 + 11 * z + 9) * h2
    norm_num at this
  have h_loc_15752 : g.roots.Nodup :=
    Multiset.nodup_iff_count_le_one.2 fun z => by rw [count_roots]; exact h_loc_2456 z
  have h_loc_4613 : {z : ℂ | g.rootMultiplicity z = 1} = (g.roots.toFinset : Set ℂ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg0]
    constructor
    · intro h; exact (rootMultiplicity_pos hg0).1 (by omega)
    · intro h; have := (rootMultiplicity_pos hg0).2 h; have := h_loc_2456 z; omega
  unfold integer_polynomial_size_1
  rw [← hg', h_loc_4613, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup h_loc_15752,
    IsAlgClosed.card_roots_eq_natDegree, exists_weighted_homogeneous_monic_relation]

private lemma cubic_nat_degree_eq_three : auxiliary_integer_cubic.natDegree = 3 :=
  natDegree_cubic (by norm_num)

private lemma abs_cubic_coeff_le_four (i : ℕ) : |auxiliary_integer_cubic.coeff i| ≤ ((4 : ℕ) : ℤ) := by
  simp only [auxiliary_integer_cubic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  split_ifs <;> subst_vars <;> simp_all

private lemma solution_bound_three_four {B : ℕ → ℕ → ℕ} (hB : uniform_prime_bound B) :
    ∀ x y m n : ℕ, dedekind_parameter_condition x y m n → n = 3 → m = 4 →
      x ≤ B 3 4 ∧ y ≤ 1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 ∧ m ≤ 4 ∧ n ≤ 3 := by
  intro x y m n hs hn hm
  subst hn hm
  obtain ⟨hx2, hxy, -, -, hsum⟩ := hs
  rw [exists_combined_coordinate_family] at hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at hsum
  have heval : auxiliary_integer_cubic.eval (x : ℤ) = (2 * (y : ℤ) + 1) ^ 2 := by
    have : ((1 + x + x ^ 2 + x ^ 3 : ℕ) : ℤ) = ((1 + y + y ^ 2 : ℕ) : ℤ) := by rw [hsum]
    push_cast at this
    simp [auxiliary_integer_cubic]
    linear_combination 4 * this
  have eva_108 : auxiliary_integer_cubic.eval (x : ℤ) ≠ 0 := by rw [heval]; positivity
  have ten_101 : integer_ideal_condition (auxiliary_integer_cubic.eval (x : ℤ)) := by
    rw [heval]
    intro p hp hdvd
    exact pow_dvd_pow_of_dvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd) 2
  have hb := hB auxiliary_integer_cubic three_le_cubic_parameter 4 abs_cubic_coeff_le_four
    (x : ℤ) eva_108 ten_101
  rw [cubic_nat_degree_eq_three, abs_of_nonneg (by positivity)] at hb
  have hxB : x ≤ B 3 4 := by exact_mod_cast hb
  have hy : y ≤ 1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 := by
    have h2 : x ^ 2 ≤ B 3 4 ^ 2 := Nat.pow_le_pow_left hxB 2
    have h3 : x ^ 3 ≤ B 3 4 ^ 3 := Nat.pow_le_pow_left hxB 3
    nlinarith
  exact ⟨hxB, hy, le_rfl, le_rfl⟩

def finite_polynomial_threshold (T : ℕ) : Prop :=
  ∀ x y m n : ℕ, dedekind_parameter_condition x y m n → x ≤ T ∧ y ≤ T ∧ m ≤ T ∧ n ≤ T

def polynomial_search_bound (K : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : ℕ :=
  max (polynomial_uniform_bound K) (1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 + 5)

theorem finite_polynomial_bound_of_prime_estimate {K : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (hK : ∀ t : ℕ, NaturalInequalityAt_1 (1 / ((t : ℝ) + 1)) (K t))
    (hB : uniform_prime_bound B) : finite_polynomial_threshold (polynomial_search_bound K B) := by
  intro x y m n hs
  have hA := le_max_left (polynomial_uniform_bound K) (1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 + 5)
  have hS := le_max_right (polynomial_uniform_bound K) (1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 + 5)
  unfold polynomial_search_bound
  have hn := hs.2.2.1
  have hnm := hs.2.2.2.1
  rcases Nat.lt_or_ge n 4 with h_le_4618 | h_le_4618
  · have hn3 : n = 3 := by omega
    rcases Nat.lt_or_ge m 6 with h_loc_20933 | h_loc_20933
    · rcases (by omega : m = 4 ∨ m = 5) with hm | hm
      · have := solution_bound_three_four     hB x y m n hs hn3 hm; omega
      · have := solution_bound_three_five     x y m n hs hn3 hm; omega
    · have := exists_uniform_parameter_bound       hK hs (Or.inr ⟨hn3, h_loc_20933⟩); omega
  · have := exists_uniform_parameter_bound hK hs (Or.inl h_le_4618); omega

theorem dedekind_bound_of_polynomial_finset_bound {T : ℕ} (h : finite_polynomial_threshold T) : dedekind_extension_criterion := by
  refine ((Set.finite_Iic T).prod ((Set.finite_Iic T).prod ((Set.finite_Iic T).prod
    (Set.finite_Iic T)))).subset ?_
  rintro ⟨x, y, m, n⟩ hs
  simp only [Set.mem_prod, Set.mem_Iic]
  exact h x y m n hs

end Corollaries_1
