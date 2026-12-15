module
public import P.NumberFieldEstimate_M11679
public import P.AdjoinGenEqTop_M40274

@[expose] public section

namespace IntegralModel

open NumberField Module AbcStatement_1 Corollaries_1 Polynomial

def integral_extension_bound_2 (A : ℕ → ℕ → ℕ) (d n N : ℕ) : ℕ :=
  2 * (24 * adjoin_generator_degree_bound d n + 6) +
    (∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N) * (1 + adjoin_generator_degree_bound d n) +
    15 * adjoin_generator_degree_bound d n + 5

theorem integral_finset_bound_mono {A A' : ℕ → ℕ → ℕ} (h : ∀ d n, A d n ≤ A' d n) (d n N : ℕ) :
    integral_extension_bound_2 A d n N ≤ integral_extension_bound_2 A' d n N := by
  unfold integral_extension_bound_2
  gcongr with k
  exact h k N

theorem computable_integral_bound_triple {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable (fun p : ℕ × ℕ × ℕ => integral_extension_bound_2 A p.1 p.2.1 p.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hd : Computable (fun p : ℕ × ℕ × ℕ => p.1) := Computable.fst
  have hn : Computable (fun p : ℕ × ℕ × ℕ => p.2.1) := Computable.fst.comp Computable.snd
  have hN : Computable (fun p : ℕ × ℕ × ℕ => p.2.2) := Computable.snd.comp Computable.snd
  have ten_101 : ∀ k : ℕ, Computable (fun p : ℕ × ℕ × ℕ => p.2.1 ^ k) := by
    intro k
    induction k with
    | zero => simpa using Computable.const 1
    | succ k ih => simpa [pow_succ] using mul.comp ih hn
  have hC : Computable (fun p : ℕ × ℕ × ℕ => adjoin_generator_degree_bound p.1 p.2.1) := by
    have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
    unfold adjoin_generator_degree_bound
    exact add.comp (add.comp (ten_101 3) (mul.comp (add.comp (add.comp (ten_101 2) hn) (c 1))
      (mul.comp (mul.comp (mul.comp (c 2) hd) (ten_101 4)) (add.comp (mul.comp (add.comp
        (mul.comp hd (ten_101 3)) (c 1)) (add.comp hn (c 2))) (c 1))))) (add.comp hn (c 2))
  have hS : Computable (fun p : ℕ × ℕ × ℕ =>
      ∑ k ∈ Finset.range (p.1 * p.2.1 ^ 3 + 1), A k p.2.2) := by
    refine (Computable.nat_rec (add.comp (mul.comp hd (ten_101 3)) (Computable.const 1))
      (Computable.const 0) (h := fun p q => q.2 + A q.1 p.2.2) ?_).of_eq fun p => ?_
    · exact (add.comp (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.fst.comp Computable.snd) (hN.comp Computable.fst))).to₂
    · induction p.1 * p.2.1 ^ 3 + 1 with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]
  have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
  unfold integral_extension_bound_2
  exact add.comp (add.comp (add.comp (mul.comp (c 2) (add.comp (mul.comp (c 24) hC) (c 6)))
    (mul.comp hS (add.comp (c 1) hC))) (mul.comp (c 15) hC)) (c 5)

private theorem log_abs_discriminant_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem prime_parameter_bound_of_number_field_estimate {A : ℕ → ℕ → ℕ} (hA : number_field_estimate A) :
    prime_polynomial_parameter_bound_spec (integral_extension_bound_2 A) := by
  intro d n N ε hn hε F _ _ h_loc_10630 f pairing_neg_left hroots h_loc_16179 S μ w x z hμ hw hz hx h_mem_158 hF
  obtain ⟨L, _, _, _, p, q, h_loc_20457, h_arg_1637, h_loc_19600, h_arg_5860, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ :=
    exists_extension_of_integral_coefficients d n F h_loc_10630 f pairing_neg_left hroots h_loc_16179
  set ε' : ℝ := 1 / ((N : ℝ) + 1) with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have h_loc_3309 : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  set C : ℝ := (adjoin_generator_degree_bound d n : ℝ) with h_loc_13171
  have analytic_geometry : 0 ≤ C := Nat.cast_nonneg _
  set A' : ℝ := ((∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N : ℕ) : ℝ) with hA'
  have h_ne_zero_385 : 0 ≤ A' := Nat.cast_nonneg _
  have h_loc_241 : ∀ k ≤ d * n ^ 3, (A k N : ℝ) ≤ A' := fun k hk => by
    rw [hA']
    exact_mod_cast Finset.single_le_sum (f := fun k => A k N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hDL := log_abs_discriminant_nonneg L
  have h_loc_18930 : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε') * logarithmicRadical_1 y + A' * (1 + Real.log |(discr L : ℝ)|) := fun y hy0 hy1 =>
    (hA _ N L rfl y hy0 hy1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h_loc_241 _ h_loc_20457) (by linarith)))
  have hg : (f.map (algebraMap F L)).natDegree ≤ n := natDegree_map_le.trans pairing_neg_left
  have h_loc_10576 : ∀ i, IsIntegral ℤ ((f.map (algebraMap F L)).coeff i) := fun i => by
    rw [coeff_map]
    exact (h_loc_16179 i).map (IsScalarTower.toAlgHom ℤ F L)
  have h_loc_14615 : ∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
      (p i = 1 ∧ q i = 0 ∧ (f.map (algebraMap F L)).natDegree < n) := fun i =>
    (exists_ad_nilpotent_eigenvector_of_row_pairings i).imp id fun h => ⟨h.1, h.2.1, natDegree_map_le.trans_lt h.2.2⟩
  have hF' : eval_bivariate n (f.map (algebraMap F L)) (algebraMap F L x) (algebraMap F L z) =
      algebraMap F L μ * algebraMap F L w := by
    rw [eval_bivariate_map, hF, map_mul]
  have key := integral_polynomial_discriminant_estimate h_loc_18930 hε'0 hg h_loc_10576 p q h_arg_5860 h_loc_14615 (primes_above L S)
    (algebraMap F L μ) (algebraMap F L w) (algebraMap F L x) (algebraMap F L z)
    ((_root_.map_ne_zero _).2 hμ) hw.prime_support_algebra_map ((_root_.map_ne_zero _).2 hz) hx.prime_support_algebra_map
    h_mem_158.prime_support_algebra_map hF'
  rw [← map_div₀, height_algebra_map, height_algebra_map] at key
  have special_linear := prime_weight_above_le (L := L) S
  have h_loc_17399 := finite_place_sum_nonneg (primes_above L S)
  have hμ0 := ht_nonneg_of_number_field μ
  have h_le_1635 : 0 ≤ polynomial_height f := Finset.sum_nonneg fun i _ => ht_nonneg_of_number_field _
  have h_le_1049 := log_abs_discriminant_nonneg F
  set X := 1 + polynomial_height f + Real.log |(discr F : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have hH : ∑ i, (ht (p i) + ht (q i)) ≤ 3 * C * X := by
    have h : ∀ i, ht (p i) + ht (q i) ≤ C * X := fun i =>
      (h_loc_19600 i).trans (mul_le_mul_of_nonneg_left (by linarith) analytic_geometry)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at this
    linarith
  have h_ne_zero_173 : 0 ≤ ∑ i, (ht (p i) + ht (q i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (ht_nonneg_of_number_field _) (ht_nonneg_of_number_field _)
  have e1 : (1 + ε') * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) ≤ 2 * ((24 * C + 6) * X) :=
    mul_le_mul (by linarith) (by nlinarith) (by linarith) (by norm_num)
  have e2 : A' * (1 + Real.log |(discr L : ℝ)|) ≤ A' * ((1 + C) * X) :=
    mul_le_mul_of_nonneg_left (by nlinarith) h_ne_zero_385
  have spe_100 : (1 + ε') * (finite_prime_weight (primes_above L S) + ht μ) ≤ (1 + ε) * (finite_prime_weight S + ht μ) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have finite_prime_condition_of_max_valuation_diff : ((integral_extension_bound_2 A d n N : ℕ) : ℝ) * X =
      2 * ((24 * C + 6) * X) + A' * ((1 + C) * X) + 15 * C * X + 5 * X := by
    simp only [integral_extension_bound_2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hA',
      h_loc_13171]
    ring
  rw [finite_prime_condition_of_max_valuation_diff]
  nlinarith

end IntegralModel
