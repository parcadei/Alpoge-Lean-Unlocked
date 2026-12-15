import P.ShiftedCommutatorSandwichEqZero_M67629

noncomputable section
namespace w_arith.D
open Polynomial

namespace DifferentialHeightData
variable {K : Type} [Field K] {a : ℕ}

theorem exists_bounded_local_ideal_expansion (n : ℤ) : DifferentialHeightData a n (0 : K[X][X]) := by
  intro i h
  simp at h

theorem mul {n m : ℤ} {u v : K[X][X]} (hu : DifferentialHeightData a n u) (wed_100 : DifferentialHeightData a m v) :
    DifferentialHeightData a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hxk : x.1 + x.2 = k := by simpa using hx
  have h1 := hu x.1 (left_ne_zero_of_mul hx0)
  have h2 := wed_100 x.2 (right_ne_zero_of_mul hx0)
  have hak : (a : ℤ) * k = a * x.1 + a * x.2 := by rw [← hxk]; push_cast; ring
  have hnn : 0 ≤ n + m - a * k := by
    have : (0 : ℤ) ≤ (u.coeff x.1).natDegree := Nat.cast_nonneg _
    have : (0 : ℤ) ≤ (v.coeff x.2).natDegree := Nat.cast_nonneg _
    linarith
  have hB : ((n + m - a * k).toNat : ℤ) = n + m - a * k := Int.toNat_of_nonneg hnn
  have hle : (∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2).natDegree ≤
      (n + m - a * k).toNat := by
    apply natDegree_sum_le_of_forall_le
    intro y hy
    have hyk : y.1 + y.2 = k := by simpa using hy
    by_cases hy0 : u.coeff y.1 * v.coeff y.2 = 0
    · rw [hy0, natDegree_zero]; exact Nat.zero_le _
    · have g1 := hu y.1 (left_ne_zero_of_mul hy0)
      have g2 := wed_100 y.2 (right_ne_zero_of_mul hy0)
      have h_le_5654 : (a : ℤ) * k = a * y.1 + a * y.2 := by rw [← hyk]; push_cast; ring
      have hm := natDegree_mul_le (p := u.coeff y.1) (q := v.coeff y.2)
      have hm' : (((u.coeff y.1) * (v.coeff y.2)).natDegree : ℤ) ≤
          (u.coeff y.1).natDegree + (v.coeff y.2).natDegree := by exact_mod_cast hm
      have : (((u.coeff y.1) * (v.coeff y.2)).natDegree : ℤ) ≤ (n + m - a * k).toNat := by
        rw [hB]; linarith
      exact_mod_cast this
  have : ((∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2).natDegree : ℤ) ≤
      (n + m - a * k).toNat := by exact_mod_cast hle
  linarith

theorem add {n : ℤ} {u v : K[X][X]} (hu : DifferentialHeightData a n u) (wed_100 : DifferentialHeightData a n v) : DifferentialHeightData a n (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢; exact wed_100 i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢; exact hu i hi
  have g1 := hu i h1
  have g2 := wed_100 i h2
  have hm := natDegree_add_le (u.coeff i) (v.coeff i)
  rcases le_total (u.coeff i).natDegree (v.coeff i).natDegree with h | h
  · rw [max_eq_right h] at hm
    have : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (v.coeff i).natDegree := by exact_mod_cast hm
    linarith
  · rw [max_eq_left h] at hm
    have : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast hm
    linarith

theorem exi_106 {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) : DifferentialHeightData a n (-u) := by
  intro i hi
  rw [coeff_neg, natDegree_neg]
  rw [coeff_neg, neg_ne_zero] at hi
  exact hu i hi

theorem fg_adjoin_and_is_transcendence_basis {n : ℤ} {u v : K[X][X]} (hu : DifferentialHeightData a n u) (wed_100 : DifferentialHeightData a n v) : DifferentialHeightData a n (u - v) := by
  rw [sub_eq_add_neg]; exact add hu (exi_106 wed_100)

theorem mono {n m : ℤ} {u : K[X][X]} (h : n ≤ m) (hu : DifferentialHeightData a n u) : DifferentialHeightData a m u := by
  intro i hi
  have := hu i hi
  linarith

theorem coeff_coefficient_derivative (u : K[X][X]) (i : ℕ) : (det_eq_vandermonde_sum u).coeff i = derivative (u.coeff i) := by
  unfold det_eq_vandermonde_sum
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [(by simpa using h : u.coeff i = 0), derivative_zero]

theorem degree_bound_derivative {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) : DifferentialHeightData a (n - 1) (det_eq_vandermonde_sum u) := by
  intro i hi
  rw [coeff_coefficient_derivative] at hi ⊢
  have hc : u.coeff i ≠ 0 := fun h => hi (by rw [h, derivative_zero])
  have g := hu i hc
  by_cases hd : (u.coeff i).natDegree = 0
  · exact absurd (derivative_of_natDegree_zero hd) hi
  · have hl := natDegree_derivative_lt hd
    have : ((derivative (u.coeff i)).natDegree : ℤ) + 1 ≤ (u.coeff i).natDegree := by
      exact_mod_cast hl
    linarith

theorem derivative_size_le_iterate {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) : DifferentialHeightData a (n - a) (derivative u) := by
  intro i hi
  rw [coeff_derivative] at hi ⊢
  have hC : ((i : K[X]) + 1) = C ((i : K) + 1) := by simp
  rw [hC] at hi ⊢
  have hc : u.coeff (i + 1) ≠ 0 := left_ne_zero_of_mul hi
  have g := hu (i + 1) hc
  have hm : ((u.coeff (i + 1) * C ((i : K) + 1)).natDegree : ℤ) ≤ (u.coeff (i + 1)).natDegree := by
    exact_mod_cast natDegree_mul_C_le _ _
  push_cast at g
  linarith

theorem height_const_mul_iff {n : ℤ} {h : K[X]} {u : K[X][X]} (hh : h ≠ 0) :
    DifferentialHeightData a (n + h.natDegree) (C h * u) ↔ DifferentialHeightData a n u := by
  constructor
  · intro H i hi
    have hm : (C h * u).coeff i ≠ 0 := by rw [coeff_C_mul]; exact mul_ne_zero hh hi
    have g := H i hm
    rw [coeff_C_mul, natDegree_mul hh hi] at g
    push_cast at g
    linarith
  · intro H i hi
    rw [coeff_C_mul] at hi ⊢
    have hc : u.coeff i ≠ 0 := right_ne_zero_of_mul hi
    have g := H i hc
    rw [natDegree_mul hh hc]
    push_cast
    linarith

theorem abs_monomial_le_sup_pow (j e : ℕ) : DifferentialHeightData a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h
    rw [natDegree_X_pow]
    push_cast
    exact le_refl _
  · exact absurd rfl hi

theorem exists_polynomial_order_witness {N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : DifferentialHeightData a (a * N) G) :
    ∀ (k : ℕ) (n : ℤ) (u : K[X][X]), u.natDegree = k → DifferentialHeightData a n u →
      ∃ f r : K[X][X], DifferentialHeightData a (n - a * N) f ∧ DifferentialHeightData a n r ∧ r.degree < G.degree ∧ r + G * f = u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, exists_bounded_local_ideal_expansion _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h_loc_15795 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hne_106 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hne_106 hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]; exact leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with h_arg_5646
  have h_loc_7434 : DifferentialHeightData a (n - a * N) w := by
    intro i hi
    rw [h_arg_5646, coeff_C_mul_X_pow] at hi ⊢
    split_ifs at hi ⊢ with h
    · subst h
      have g := hu k hlc
      rw [Nat.cast_sub h_loc_15795]
      linarith
    · exact absurd rfl hi
  have hwG : DifferentialHeightData a n (w * G) := by
    have := mul h_loc_7434 hw
    rwa [sub_add_cancel] at this
  have h_loc_4495 : DifferentialHeightData a n (u - w * G) := fg_adjoin_and_is_transcendence_basis hu hwG
  by_cases hu' : u - w * G = 0
  · refine ⟨w, 0, h_loc_7434, exists_bounded_local_ideal_expansion _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hne_106
    · linear_combination (-1 : K[X][X]) * hu'
  have exists_weighted_homogeneous_monic_relation : (w * G).degree = u.degree := by
    rw [hG.degree_mul, h_arg_5646, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hne_106,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_loc_15795]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h_arg_5646, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt_left exists_weighted_homogeneous_monic_relation.symm hu0 hlead
  have log_height_nat_cast_le_finrank_mul : (u - w * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ log_height_nat_cast_le_finrank_mul n (u - w * G) rfl h_loc_4495
  refine ⟨f + w, r, add hf h_loc_7434, hr, hrd, ?_⟩
  linear_combination he

theorem height_mod_div_monic {N : ℕ} {n : ℤ} {G u : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : DifferentialHeightData a (a * N) G) (hu : DifferentialHeightData a n u) :
    DifferentialHeightData a n (u %ₘ G) ∧ DifferentialHeightData a (n - a * N) (u /ₘ G) := by
  obtain ⟨f, r, hf, hr, hrd, he⟩ := exists_polynomial_order_witness hG hN hw _ n u rfl hu
  obtain ⟨hq, hm⟩ := div_modByMonic_unique f r hG ⟨he, hrd⟩
  rw [hq, hm]
  exact ⟨hr, hf⟩

end DifferentialHeightData

theorem number_field_polynomial_hypothesis_holds_3 : number_field_polynomial_hypothesis_1 := by
  intro K _ a
  exact ⟨fun _ _ _ _ => DifferentialHeightData.mul, fun _ _ _ hu wed_100 => ⟨DifferentialHeightData.add hu wed_100, DifferentialHeightData.fg_adjoin_and_is_transcendence_basis hu wed_100⟩,
    fun _ _ _ h hu => DifferentialHeightData.mono h hu, fun _ _ hu => DifferentialHeightData.degree_bound_derivative hu, fun _ _ hu => DifferentialHeightData.derivative_size_le_iterate hu,
    fun _ _ _ _ hG hN hw hu => DifferentialHeightData.height_mod_div_monic hG hN hw hu,
    fun _ _ _ hh => DifferentialHeightData.height_const_mul_iff hh, fun j e => DifferentialHeightData.abs_monomial_le_sup_pow j e⟩

end w_arith.D
