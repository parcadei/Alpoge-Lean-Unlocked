module

public import P.InvariantSiegelFamily_M34407

public section

namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial Finset

private theorem total_degree_pow {σ : Type} {q : MvPolynomial σ ℤ} (hq : q ≠ 0) (n : ℕ) :
    (q ^ n).totalDegree = n * q.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero n hq) hq, ih]
    ring

private theorem total_degree_root_le_coeff_bound {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    {q : MvPolynomial σ ℤ} (hW : W.Monic) (hc : ∀ k, (W.coeff k).totalDegree ≤ g)
    (hq : W.eval q = 0) : q.totalDegree ≤ g := by
  rcases eq_or_ne q 0 with rfl | tan_101
  · simp
  have hsum : q ^ W.natDegree = -∑ k ∈ range W.natDegree, W.coeff k * q ^ k := by
    rw [hW.as_sum] at hq
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hq
    linear_combination hq
  have hd : W.natDegree ≠ 0 := by
    intro h0
    rw [h0] at hsum
    simp at hsum
  have key : W.natDegree * q.totalDegree ≤ g + (W.natDegree - 1) * q.totalDegree := by
    rw [← total_degree_pow tan_101, hsum, totalDegree_neg]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans (add_le_add (hc k) ((totalDegree_pow _ _).trans ?_))
    exact Nat.mul_le_mul_right _ (by rw [mem_range] at hk; omega)
  have hsplit :
      W.natDegree * q.totalDegree = (W.natDegree - 1) * q.totalDegree + q.totalDegree := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hd)]
  linarith

private theorem norm_root_le_degree_mul {P : Polynomial ℂ} (hP : P.Monic) {x : ℂ}
    (hx : P.eval x = 0) : ‖x‖ ≤ max 1 (∑ k ∈ range P.natDegree, ‖P.coeff k‖) := by
  by_contra! h
  rw [max_lt_iff] at h
  obtain ⟨h1, hS⟩ := h
  have hx' : x ^ P.natDegree = -∑ k ∈ range P.natDegree, P.coeff k * x ^ k := by
    rw [hP.as_sum] at hx
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hx
    linear_combination hx
  have hle : ‖x‖ ^ P.natDegree ≤
      (∑ k ∈ range P.natDegree, ‖P.coeff k‖) * ‖x‖ ^ (P.natDegree - 1) := by
    rw [← norm_pow, hx', norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1.le (by rw [mem_range] at hk; omega)) (norm_nonneg _)
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · rw [h0] at hle
    norm_num at hle
  · have hsucc : ‖x‖ ^ P.natDegree = ‖x‖ * ‖x‖ ^ (P.natDegree - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have ten_101 : 0 < ‖x‖ ^ (P.natDegree - 1) := by positivity
    nlinarith

private theorem embedding_bound_of_bounded_values {σ : Type} [Finite σ] (P : MvPolynomial σ ℤ) {z : σ → ℂ}
    (hz : ∀ l, ‖z l‖ = 1) : ‖aeval z P‖ ≤ ∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ) := by
  cases nonempty_fintype σ
  rw [aeval_def, eval₂_eq']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  simp [norm_prod, hz]

private theorem sum_root_of_unity_pow_eq_ite {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {m j : ℕ}
    (hm : m < N) (hj : j < N) :
    ∑ a ∈ range N, (ζ ^ m * ζ ^ (N - j)) ^ a = if m = j then (N : ℂ) else 0 := by
  have h_le_4657 : ζ ^ j * ζ ^ (N - j) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hj.le, hζ.pow_eq_one]
  split_ifs with h
  · subst h
    simp [h_le_4657]
  · have eva_108 : ζ ^ m * ζ ^ (N - j) ≠ 1 := by
      intro h1
      exact h (hζ.pow_inj hm hj
        (mul_right_cancel₀ (pow_ne_zero _ (hζ.ne_zero (by omega))) (h1.trans h_le_4657.symm)))
    have ten_101 : (ζ ^ m * ζ ^ (N - j)) ^ N = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m, mul_comm (N - j), pow_mul, pow_mul,
        hζ.pow_eq_one, one_pow, one_pow, one_mul]
    rw [geom_sum_eq eva_108, ten_101, sub_self, zero_div]

private theorem nat_abs_coeff_le_of_unit_torus_bound {σ : Type} [Finite σ] (q : MvPolynomial σ ℤ) {N : ℕ}
    (hN : q.totalDegree < N) {B : ℝ} (hB : ∀ z : σ → ℂ, (∀ l, ‖z l‖ = 1) → ‖aeval z q‖ ≤ B)
    (j : σ →₀ ℕ) : ((q.coeff j).natAbs : ℝ) ≤ B := by
  classical
  cases nonempty_fintype σ
  have lie_103 : N ≠ 0 := by omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ N := ⟨_, Complex.isPrimitiveRoot_exp N lie_103⟩
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one lie_103
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (fun _ => 1) (by simp))
  by_cases hj : j ∈ q.support
  swap
  · rw [notMem_support_iff.1 hj]
    simpa using hB0
  have hlt : ∀ m ∈ q.support, ∀ l, m l < N := fun m hm l =>
    ((monomial_le_degreeOf l hm).trans (degreeOf_le_totalDegree q l)).trans_lt hN
  let t : σ → Finset ℕ := fun _ => range N
  have h_loc_5629 : ∀ m ∈ q.support, ∑ i ∈ Fintype.piFinset t,
      algebraMap ℤ ℂ (q.coeff m) * (∏ l, (ζ ^ i l) ^ m l) * ∏ l, (ζ ^ i l) ^ (N - j l) =
      if m = j then (q.coeff m : ℂ) * (N : ℂ) ^ Fintype.card σ else 0 := by
    intro m hm
    have height_bound_prod : ∀ i : σ → ℕ, (∏ l, (ζ ^ i l) ^ m l) * ∏ l, (ζ ^ i l) ^ (N - j l) =
        ∏ l, (ζ ^ m l * ζ ^ (N - j l)) ^ i l := by
      intro i
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (i l), mul_comm (i l)]
    have h_loc_2977 : ∀ l, ∑ a ∈ range N, (ζ ^ m l * ζ ^ (N - j l)) ^ a =
        if m l = j l then (N : ℂ) else 0 := fun l => sum_root_of_unity_pow_eq_ite hζ (hlt m hm l) (hlt j hj l)
    simp_rw [mul_assoc, height_bound_prod, ← Finset.mul_sum]
    rw [← Finset.prod_univ_sum t (fun l a => (ζ ^ m l * ζ ^ (N - j l)) ^ a)]
    simp_rw [t, h_loc_2977, Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ]
    by_cases h_le_2117 : m = j
    · subst h_le_2117
      simp
    · have : ¬ ∀ l ∈ (univ : Finset σ), m l = j l := fun h =>
        h_le_2117 (Finsupp.ext fun l => h l (mem_univ _))
      rw [ite_eq_right this, ite_eq_right h_le_2117, mul_zero]
  let S := ∑ i ∈ Fintype.piFinset t, aeval (fun l => ζ ^ i l) q * ∏ l, (ζ ^ i l) ^ (N - j l)
  have hS : S = (q.coeff j : ℂ) * (N : ℂ) ^ Fintype.card σ := by
    simp only [S, aeval_def, eval₂_eq', Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl h_loc_5629, Finset.sum_ite_eq', ite_eq_left hj]
  have hnorm : ‖S‖ ≤ (N : ℝ) ^ Fintype.card σ * B := by
    refine (norm_sum_le _ _).trans ?_
    have hle : ∀ i ∈ Fintype.piFinset t,
        ‖aeval (fun l => ζ ^ i l) q * ∏ l, (ζ ^ i l) ^ (N - j l)‖ ≤ B := by
      intro i _
      rw [norm_mul, norm_prod]
      simp only [norm_pow, hζ1, one_pow, Finset.prod_const_one, mul_one]
      exact hB _ fun l => by simp [hζ1]
    refine (Finset.sum_le_sum hle).trans ?_
    simp [t, Fintype.card_piFinset]
  rw [hS, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast] at hnorm
  have hpos : (0 : ℝ) < (N : ℝ) ^ Fintype.card σ := by positivity
  rw [Nat.cast_natAbs, Int.cast_abs]
  nlinarith

theorem interfield_integral_transfer : integral_generator_condition_1 := by
  intro G G' hL g τ _ W q hτ hW h_le_6269 hq
  classical
  obtain ⟨⟨-, hG⟩, hG'⟩ := hL
  have exists_weighted_homogeneous_monic_relation : q.totalDegree ≤ g := total_degree_root_le_coeff_bound hW (fun k => (h_le_6269.2 k).1) hq
  have com_102 : ∀ z : τ → ℂ, (∀ l, ‖z l‖ = 1) → ‖aeval z q‖ ≤ (4 : ℝ) ^ g := by
    intro z hz
    let φ : MvPolynomial τ ℤ →+* ℂ := (aeval z).toRingHom
    have scaled_root_bound : (W.map φ).eval (φ q) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom, hq, map_zero]
    refine (norm_root_le_degree_mul (hW.map φ) scaled_root_bound).trans
      (max_le (one_le_pow₀ (by norm_num)) ?_)
    rw [hW.natDegree_map]
    calc ∑ k ∈ range W.natDegree, ‖(W.map φ).coeff k‖
        ≤ ∑ k ∈ range W.natDegree, (2 : ℝ) ^ g := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Polynomial.coeff_map]
          refine (embedding_bound_of_bounded_values _ hz).trans ?_
          exact_mod_cast (h_le_6269.2 k).2
      _ ≤ 2 ^ g * 2 ^ g := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
          gcongr
          exact_mod_cast h_le_6269.1.trans Nat.lt_two_pow_self.le
      _ = 4 ^ g := by rw [← mul_pow]; norm_num
  have hcoeff : ∀ a, (q.coeff a).natAbs ≤ 4 ^ g := fun a => by
    exact_mod_cast nat_abs_coeff_le_of_unit_torus_bound q (Nat.lt_succ_of_le exists_weighted_homogeneous_monic_relation) com_102 a
  have hsupp : q.support.card ≤ (g + 1) ^ g := by
    have hmaps : ∀ m ∈ q.support, (⇑m : τ → ℕ) ∈ Fintype.piFinset fun _ : τ => range (g + 1) :=
      fun m hm => Fintype.mem_piFinset.2 fun l => mem_range.2 (Nat.lt_succ_of_le
        (((monomial_le_degreeOf l hm).trans (degreeOf_le_totalDegree q l)).trans exists_weighted_homogeneous_monic_relation))
    refine (card_le_card_of_injOn _ hmaps DFunLike.coe_injective.injOn).trans ?_
    rw [Fintype.card_piFinset]
    simp only [card_range, prod_const, card_univ]
    exact Nat.pow_le_pow_right (Nat.succ_pos g) hτ
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG b))
  have h_loc_15676 : (g + 2) ^ (g + 2) ≤ G' g :=
    calc (g + 2) ^ (g + 2) ≤ G g := hG g
      _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G g)
      _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
      _ ≤ G' g := hG' g
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : g * g + 2 * g ≤ (g + 2) ^ (g + 2) :=
    calc g * g + 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨exists_weighted_homogeneous_monic_relation.trans (le_trans (by nlinarith) (parabolic_lie_automorphism_exp_of_nilpotent_ad.trans h_loc_15676)), ?_⟩
  calc ∑ a ∈ q.support, (q.coeff a).natAbs ≤ ∑ _a ∈ q.support, 4 ^ g :=
        sum_le_sum fun a _ => hcoeff a
    _ = q.support.card * 4 ^ g := by rw [sum_const, smul_eq_mul]
    _ ≤ (2 ^ g) ^ g * 2 ^ (2 * g) := Nat.mul_le_mul
        (hsupp.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self g)) (by rw [pow_mul]; norm_num)
    _ = 2 ^ (g * g + 2 * g) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (parabolic_lie_automorphism_exp_of_nilpotent_ad.trans h_loc_15676)

end w_arith.V.EffectiveForm_1.Pol_100
