import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace logarithmic_sum_bound_holds

def mk (r : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : WithZero _)

lemma value_mk_ne_zero (r : ℝ) (k : ℤ) : mk r k ≠ 0 := WithZero.coe_ne_zero

lemma lex_real_part_of_pair (r : ℝ) (k : ℤ) : eta_100 (mk r k) = r := by
  simp [eta_100, mk]

lemma mem_level_of_galois_compatibility (r : ℝ) (k : ℤ) : sum_109 (mk r k) = -k := by
  simp [sum_109, mk]


lemma eq_lex_coordinates_of_ne_zero {γ : Γ} (h : γ ≠ 0) : γ = mk (eta_100 γ) (-sum_109 γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [eta_100, sum_109, mk, h, ↓reduceDIte, neg_neg, WithZero.unzero_coe]
  congr 1

lemma compatible_correspondences_mul (r r' : ℝ) (k k' : ℤ) : mk r k * mk r' k' = mk (r + r') (k + k') := by
  simp only [mk, ← WithZero.coe_mul]
  rfl

lemma mk_zero_zero_1 : mk 0 0 = 1 := rfl

lemma order_one_of_is_big_o : sum_109 (1 : Γ) = 0 := by rw [← mk_zero_zero_1, mem_level_of_galois_compatibility]; rfl

lemma multiplier_one : eta_100 (1 : Γ) = 0 := by rw [← mk_zero_zero_1, lex_real_part_of_pair]

lemma lex_le_iff_1 (r r' : ℝ) (k k' : ℤ) : mk r k ≤ mk r' k' ↔ r < r' ∨ r = r' ∧ k ≤ k' := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

lemma mul_103 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  rw [eq_lex_coordinates_of_ne_zero ha, eq_lex_coordinates_of_ne_zero hb, compatible_correspondences_mul, mem_level_of_galois_compatibility, mem_level_of_galois_compatibility, mem_level_of_galois_compatibility]; ring

lemma val_131 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  rw [eq_lex_coordinates_of_ne_zero ha, eq_lex_coordinates_of_ne_zero hb, compatible_correspondences_mul, lex_real_part_of_pair, lex_real_part_of_pair, lex_real_part_of_pair]

lemma sum_compl_coordinates_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ n ih => rw [pow_succ, mul_103 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma matrix_bounds_of_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [multiplier_one]
  | succ n ih => rw [pow_succ, val_131 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma sum_104 {a : Γ} (ha : a ≠ 0) : sum_109 a⁻¹ = -sum_109 a := by
  have h := mul_103 (inv_ne_zero ha) ha
  rw [inv_mul_cancel₀ ha] at h
  rw [order_one_of_is_big_o] at h
  omega

lemma mem_valuation_subring_iff {a : Γ} (ha : a ≠ 0) (hl : eta_100 a = 0) : a ≤ 1 ↔ 0 ≤ sum_109 a := by
  have e := eq_lex_coordinates_of_ne_zero ha
  rw [hl] at e
  rw [e, ← mk_zero_zero_1, lex_le_iff_1, mem_level_of_galois_compatibility]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨rfl, by omega⟩

lemma valuation_aeval_lt_one_iff_mem_span {a : Γ} (ha : a ≠ 0) (hl : eta_100 a = 0) : a < 1 ↔ 0 < sum_109 a := by
  have e := eq_lex_coordinates_of_ne_zero ha
  rw [hl] at e
  rw [← not_le, e, ← mk_zero_zero_1, lex_le_iff_1, mem_level_of_galois_compatibility]
  constructor
  · intro h; by_contra h'; exact h (Or.inr ⟨rfl, by omega⟩)
  · rintro h (h' | ⟨-, h'⟩)
    · exact absurd h' (lt_irrefl _)
    · omega

lemma lt_one_of_level_neg_1 {a : Γ} (ha : a ≠ 0) (hl : eta_100 a < 0) : a < 1 := by
  have e := eq_lex_coordinates_of_ne_zero ha
  rw [← not_le, e, ← mk_zero_zero_1, lex_le_iff_1]
  rintro (h | ⟨h, -⟩) <;> linarith

lemma negative_of_coordinate_sum_zero {a : Γ} (ha : a ≠ 0) (h : a < 1) (ho : sum_109 a = 0) : eta_100 a < 0 := by
  have e := eq_lex_coordinates_of_ne_zero ha
  rw [ho] at e
  rw [e, ← mk_zero_zero_1, ← not_le, lex_le_iff_1] at h
  by_contra h'
  push Not at h'
  rcases eq_or_lt_of_le h' with h'' | h''
  · exact h (Or.inr ⟨h'', le_refl _⟩)
  · exact h (Or.inl h'')

lemma valuation_eq_one_of_sum_zero {a : Γ} (ha : a ≠ 0) (hl : eta_100 a = 0) (ho : sum_109 a = 0) : a = 1 := by
  rw [eq_lex_coordinates_of_ne_zero ha, hl, ho]; rfl

end logarithmic_sum_bound_holds

namespace logarithmic_sum_bound_holds
variable {K : Type} [Field K]

lemma rat_func_valuation_constant_eq_one {v : Valuation (RatFunc K) Γ} (wed_100 : Place_1 K v) {c : K} (hc : c ≠ 0) :
    v (algebraMap K (RatFunc K) c) = 1 :=
  valuation_eq_one_of_sum_zero (v.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)) (wed_100.1 _) (wed_100.2 c)

lemma valuation_monomial {v : Valuation (RatFunc K) Γ} (wed_100 : Place_1 K v) {c : K} (hc : c ≠ 0) (n : ℕ) :
    v (algebraMap K[X] (RatFunc K) (C c * X ^ n)) = v RatFunc.X ^ n := by
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
    ← RatFunc.algebraMap_eq_C, rat_func_valuation_constant_eq_one wed_100 hc, one_mul]

lemma valuation_polynomial_le_one {v : Valuation (RatFunc K) Γ} (wed_100 : Place_1 K v) (hX : v RatFunc.X ≤ 1) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.map_add_le hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    by_cases hc : c = 0
    · simp [hc]
    · rw [valuation_monomial wed_100 hc]; exact pow_le_one' hX n

lemma valuation_poly_eq_one_of_eval_ne_zero {v : Valuation (RatFunc K) Γ} (wed_100 : Place_1 K v) (hX : v RatFunc.X ≤ 1) {b : K}
    (hb : v (RatFunc.X - algebraMap K (RatFunc K) b) < 1) (p : K[X]) (hp : p.eval b ≠ 0) :
    v (algebraMap K[X] (RatFunc K) p) = 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := p)
  have e : p = C (p.eval b) + (X - C b) * s := by rw [← hs]; ring
  have h1 : v (algebraMap K[X] (RatFunc K) (C (p.eval b))) = 1 := by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact rat_func_valuation_constant_eq_one wed_100 hp
  have h2 : v (algebraMap K[X] (RatFunc K) ((X - C b) * s)) < 1 := by
    rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_polynomial_le_one wed_100 hX s)) hb
  rw [e, map_add, Valuation.map_add_eq_of_lt_left v (by rwa [h1]), h1]

lemma local_implicit_function_estimate [IsAlgClosed K] {v : Valuation (RatFunc K) Γ} (wed_100 : Place_1 K v)
    {p : K[X]} (hp : p ≠ 0) (h : v (algebraMap K[X] (RatFunc K) p) < 1) :
    ∃ b, p.eval b = 0 ∧ v (RatFunc.X - algebraMap K (RatFunc K) b) < 1 := by
  by_contra eva_108
  push Not at eva_108
  have hr := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  refine (not_le.2 h) ?_
  rw [← hr, map_mul, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    rat_func_valuation_constant_eq_one wed_100 (leadingCoeff_ne_zero.2 hp), one_mul, map_multiset_prod, map_multiset_prod]
  apply Multiset.one_le_prod
  intro a ha
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  exact eva_108 b ((mem_roots hp).1 hb)

lemma valuation_poly_le_pow_nat_degree {v : Valuation (RatFunc K) Γ} (wed_100 : Place_1 K v) (hX : 1 ≤ v RatFunc.X) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow p]
  rw [map_sum]
  apply v.map_sum_le
  intro i hi
  by_cases hc : p.coeff i = 0
  · simp [hc]
  · rw [valuation_monomial wed_100 hc]
    exact pow_le_pow_right₀ hX (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma valuation_polynomial_eq_pow_nat_degree {v : Valuation (RatFunc K) Γ} (wed_100 : Place_1 K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : v (algebraMap K[X] (RatFunc K) p) = v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
  have hm := valuation_monomial wed_100 (leadingCoeff_ne_zero.2 hp) p.natDegree
  rw [map_add, Valuation.map_add_eq_of_lt_right v, hm]
  rw [hm]
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h | h
  · exact lt_of_le_of_lt (valuation_poly_le_pow_nat_degree wed_100 hX.le _) (pow_lt_pow_right₀ hX h)
  · rw [h, map_zero, v.map_zero]
    exact pow_pos (lt_trans zero_lt_one hX) _

lemma polynomial_valuation_eq_degree_mul {v : Valuation (RatFunc K) Γ} (wed_100 : Place_1 K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : sum_109 (v (algebraMap K[X] (RatFunc K) p)) = p.natDegree * sum_109 (v RatFunc.X) := by
  rw [valuation_polynomial_eq_pow_nat_degree wed_100 hX hp, sum_compl_coordinates_pow (v.ne_zero_iff.2 RatFunc.X_ne_zero)]

variable (D : Derivation K (RatFunc K) (RatFunc K))

lemma derivation_polynomial_of_coordinate_one (hD : D RatFunc.X = 1) (p : K[X]) :
    D (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n c =>
    have e1 : ∀ m (a : K), algebraMap K[X] (RatFunc K) (monomial m a) = a • RatFunc.X ^ m := by
      intro m a
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, Algebra.smul_def]
    rw [e1, D.map_smul, D.leibniz_pow, hD, derivative_monomial, e1]
    simp only [Algebra.smul_def, nsmul_eq_mul, map_mul, map_natCast, Algebra.algebraMap_self,
      RingHom.id_apply]
    try ring

lemma derivation_div_mul_sq {a b : RatFunc K} (hb : b ≠ 0) : D (a / b) * b ^ 2 = b * D a - a * D b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  rw [h]; field_simp; ring

lemma wronskian_nat_degree_le (p q : K[X]) (h : derivative p * q - p * derivative q ≠ 0) :
    (derivative p * q - p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
  have hA : derivative p * q = 0 ∨
      (derivative p * q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hp : p.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hp, zero_mul]
    · right
      have := natDegree_derivative_lt hp
      have := natDegree_mul_le (p := derivative p) (q := q)
      omega
  have hB : p * derivative q = 0 ∨
      (p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hq : q.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hq, mul_zero]
    · right
      have := natDegree_derivative_lt hq
      have := natDegree_mul_le (p := p) (q := derivative q)
      omega
  have hs := natDegree_sub_le (derivative p * q) (p * derivative q)
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (by rw [hA, hB, sub_zero]) h
  · rw [hA, zero_sub, natDegree_neg]
    rw [hA, zero_sub] at h
    exact hB
  · rw [hB, sub_zero]; rw [hB, sub_zero] at h; omega
  · have := max_le_iff.2 ⟨Nat.le_of_succ_le hA, Nat.le_of_succ_le hB⟩
    omega

end logarithmic_sum_bound_holds

namespace logarithmic_sum_bound_holds
variable {K : Type} [Field K] (D : Derivation K (RatFunc K) (RatFunc K))

lemma ratfunc_derivation_order_bound (hD : D RatFunc.X = 1) {v : Valuation (RatFunc K) Γ} (wed_100 : Place_1 K v)
    (hX : 1 < v RatFunc.X) (g : RatFunc K) (hg : D g ≠ 0) :
    (0 ≤ sum_109 (v g) → 2 * -sum_109 (v RatFunc.X) ≤ sum_109 (v (D g))) ∧
      -sum_109 (v RatFunc.X) ≤ sum_109 (v (D g)) - sum_109 (v g) := by
  have h_loc_24386 : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have ho : sum_109 (v RatFunc.X) < 0 := by
    have := mt (mem_valuation_subring_iff h_loc_24386 (wed_100.1 _)).2 (not_le.2 hX); omega
  have hinj := RatFunc.algebraMap_injective K
  obtain ⟨p, q, hq, rfl⟩ : ∃ p q : K[X], q ≠ 0 ∧
      g = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
    ⟨g.num, g.denom, g.denom_ne_zero, g.num_div_denom.symm⟩
  have h_loc_3991 : algebraMap K[X] (RatFunc K) q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq
  have h_loc_2606 := derivation_div_mul_sq D (a := algebraMap K[X] (RatFunc K) p) h_loc_3991
  rw [derivation_polynomial_of_coordinate_one D hD, derivation_polynomial_of_coordinate_one D hD, ← map_mul, ← map_mul, ← map_sub] at h_loc_2606
  set r := q * derivative p - p * derivative q with hr
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_loc_2606
    exact hg ((mul_eq_zero.1 h_loc_2606).resolve_right (pow_ne_zero _ h_loc_3991))
  have hp : p ≠ 0 := by rintro rfl; simp at hg
  have h_ne_zero_641 : v (D (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) ≠ 0 :=
    v.ne_zero_iff.2 hg
  have h_le_85 : v (algebraMap K[X] (RatFunc K) q) ≠ 0 := v.ne_zero_iff.2 h_loc_3991
  have e1 := congrArg (fun z => sum_109 (v z)) h_loc_2606
  simp only [map_mul, map_pow] at e1
  rw [mul_103 h_ne_zero_641 (pow_ne_zero _ h_le_85), sum_compl_coordinates_pow h_le_85, polynomial_valuation_eq_degree_mul wed_100 hX hq, polynomial_valuation_eq_degree_mul wed_100 hX hr0] at e1
  have h_loc_4404 : v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ≠ 0 :=
    v.ne_zero_iff.2 (div_ne_zero ((map_ne_zero_iff _ hinj).2 hp) h_loc_3991)
  have e2 : sum_109 (v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) +
      sum_109 (v (algebraMap K[X] (RatFunc K) q)) = sum_109 (v (algebraMap K[X] (RatFunc K) p)) := by
    rw [← mul_103 h_loc_4404 h_le_85, ← map_mul, div_mul_cancel₀ _ h_loc_3991]
  rw [polynomial_valuation_eq_degree_mul wed_100 hX hq, polynomial_valuation_eq_degree_mul wed_100 hX hp] at e2
  have hw : r = derivative p * q - p * derivative q := by rw [hr]; ring
  have hdr := wronskian_nat_degree_le p q (hw ▸ hr0)
  rw [← hw] at hdr
  set o := sum_109 (v RatFunc.X)
  constructor
  · intro hg0
    have hpq : p.natDegree ≤ q.natDegree := by
      by_contra h; push Not at h
      have : (0 : ℤ) < (p.natDegree - q.natDegree : ℤ) := by omega
      nlinarith
    have key : r.natDegree + 2 ≤ 2 * q.natDegree := by
      rcases lt_or_eq_of_le hpq with hlt | heq
      · omega
      · set c := p.leadingCoeff / q.leadingCoeff
        have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
        have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hp) hlq
        set p1 := p - C c * q
        have hw1 : r = derivative p1 * q - p1 * derivative q := by
          rw [hr]; simp only [p1, derivative_sub, derivative_C_mul]; ring
        have hp1 : p1 ≠ 0 := by intro h0; rw [h0] at hw1; simp at hw1; exact hr0 hw1
        have exists_weighted_homogeneous_monic_relation : p.degree = (C c * q).degree := by
          rw [degree_C_mul hc, degree_eq_natDegree hp, degree_eq_natDegree hq, heq]
        have hlc : p.leadingCoeff = (C c * q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlq]
        have h1 := natDegree_lt_natDegree hp1 (degree_sub_lt_left exists_weighted_homogeneous_monic_relation hp hlc)
        have h2 := wronskian_nat_degree_le p1 q (hw1 ▸ hr0)
        rw [← hw1] at h2
        omega
    have h3 : (0 : ℤ) ≤ 2 * q.natDegree - r.natDegree - 2 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]
  · have h3 : (0 : ℤ) ≤ p.natDegree + q.natDegree - r.natDegree - 1 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]

lemma mat_109 [IsAlgClosed K] [CharZero K] (hD : D RatFunc.X = 1) (u : Fin 4 → K[X])
    (eva_108 : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) {i0 : Fin 4}
    (hd : 0 < (u i0).natDegree) :
    ∃ i j, D (algebraMap K[X] (RatFunc K) (u i) / algebraMap K[X] (RatFunc K) (u j)) ≠ 0 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (u i0)
    (by rw [degree_eq_natDegree (eva_108 i0)]; exact_mod_cast hd.ne')
  obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
  have h_loc_6251 : (u j).eval b ≠ 0 := fun h => hj (dvd_iff_isRoot.2 h)
  refine ⟨i0, j, fun h0 => ?_⟩
  have hinj := RatFunc.algebraMap_injective K
  have h_loc_21592 : algebraMap K[X] (RatFunc K) (u j) ≠ 0 := (map_ne_zero_iff _ hinj).2 (eva_108 j)
  have e := derivation_div_mul_sq D (a := algebraMap K[X] (RatFunc K) (u i0)) h_loc_21592
  rw [h0, zero_mul, derivation_polynomial_of_coordinate_one D hD, derivation_polynomial_of_coordinate_one D hD, ← map_mul, ← map_mul, ← map_sub, eq_comm,
    map_eq_zero_iff _ hinj] at e
  have hk := (rootMultiplicity_pos (eva_108 i0)).2 hb
  obtain ⟨s, hs, module_condition_of_valuation_and_aut⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (u i0) (eva_108 i0) b
  generalize rootMultiplicity b (u i0) = k at hs hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hs, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel] at e
  have finite_prime_condition_of_max_valuation_diff : (X - C b) ^ k' * (u j * (C ((k' + 1 : ℕ) : K) * s + (X - C b) * derivative s) -
      (X - C b) * s * derivative (u j)) = 0 := by
    rw [← e]; ring
  rcases mul_eq_zero.1 finite_prime_condition_of_max_valuation_diff with h | h
  · exact pow_ne_zero _ (X_sub_C_ne_zero b) h
  · have := congrArg (eval b) h
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, zero_mul, add_zero,
      sub_zero, eval_zero] at this
    have qua_113 : s.eval b ≠ 0 := fun h' => module_condition_of_valuation_and_aut (dvd_iff_isRoot.2 h')
    have val_151 : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 k'.succ_ne_zero
    exact mul_ne_zero h_loc_6251 (mul_ne_zero val_151 qua_113) this

end logarithmic_sum_bound_holds

namespace logarithmic_sum_bound_holds

lemma bounded_multi_indices_finite {F : Type} [Field F] (N : ℕ) (L : List F) : (bounded_multi_indices N L).Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin L.length => Set.Icc (-(N : ℤ)) N)
    (fun _ => Set.finite_Icc _ _)).image (fun e => ∏ i, L.get i ^ e i)).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i _ => abs_le.mp (he i), rfl⟩

lemma lattice_product_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} {D : Derivation K F F}
    {base : Set F} {T : (F → F) → Set F} (C : PolyValuations.Complex p K F D base T) (L : C.V → ℝ)
    (s : (Σ x, (C.S x).Dir) → ℤ)
    (h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ d, s ⟨x, d⟩ ≤ f d) ∧ ∑ᶠ d, f d ≤ 0)
    (h2 : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e)
    (h3 : ∀ x d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ s ⟨x, d⟩)
    (d0 : (C.S C.root).Dir) (h4 : 0 < s ⟨C.root, d0⟩) : False := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_max L
  have key : ∀ x, L x = L x0 → ∀ d, s ⟨x, d⟩ = 0 := by
    intro x hx d
    have hnn : ∀ d, 0 ≤ s ⟨x, d⟩ := by
      intro d
      by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := he
        obtain ⟨len, hlen, hL⟩ := h2 _ _ lie_bracket_eq_zero_of_ne
        have hle := hx0 e'.1
        by_contra hneg
        push Not at hneg
        have hs : (s ⟨x, d⟩ : ℝ) < 0 := by exact_mod_cast hneg
        have : L e'.1 > L x0 := by rw [hL, ← hx]; nlinarith
        linarith
      · exact h3 x d he
    obtain ⟨f, hfin, finite_place_sum_of_projective_image, hsum⟩ := h1 x
    have eq_zero_of_rat_mul_integral : ∀ d, 0 ≤ f d := fun d => (hnn d).trans (finite_place_sum_of_projective_image d)
    have := single_le_finsum d hfin eq_zero_of_rat_mul_integral
    have := hnn d
    have := finite_place_sum_of_projective_image d
    omega
  have step : ∀ a c, (∃ d d', C.Edge ⟨a, d⟩ ⟨c, d'⟩) → L c = L x0 → L a = L x0 := by
    rintro a c ⟨d, d', he⟩ hc
    obtain ⟨len, -, hL⟩ := h2 _ _ (C.symm _ _ he)
    rw [hL]
    simp only [key c hc d', Int.cast_zero, mul_zero, sub_zero]
    exact hc
  have szp_100 : ∀ a, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) a x0 →
      L a = L x0 := by
    intro a h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hac _ ih => exact step _ _ hac ih
  exact absurd (key _ (szp_100 _ (C.conn x0)) d0) h4.ne'

end logarithmic_sum_bound_holds

namespace logarithmic_sum_bound_holds
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

lemma two_block_scale_estimate (D : Derivation K (RatFunc K) (RatFunc K)) (hD : D RatFunc.X = 1)
    (h_arg_12345 : pol_112) (u : Fin 4 → K[X]) (m : K[X]) (d r : ℕ)
    (hme_100 : w_arith.LevelSeven_1.Com_101 D (fun i => algebraMap K[X] (RatFunc K) (u i)))
    (eva_108 : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i)
    (exists_weighted_homogeneous_monic_relation : ∃ i, (u i).natDegree = d)
    (h_le_2070 : ∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r))
    (hm : m ≠ 0) (height_ratio_le : ∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)
    (hlt : m.natDegree + r < 14)
    (w : Valuation (RatFunc K) Γ) (δ : RatFunc K → RatFunc K) (v : Valuation (RatFunc K) Γ)
    (n : ℤ) (hn : 0 ≤ n) (wed_100 : Place_1 K v)
    (h_loc_17076 : ∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → n ≤ sum_109 (v (D g))) ∧ n - 1 ≤ sum_109 (v (D g)) - sum_109 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g)
    (hT : ∀ g ∈ w_arith.LevelSeven_1.valuation_monomial_lt_comparison D δ (fun i => algebraMap K[X] (RatFunc K) (u i)) ∪
      {algebraMap K[X] (RatFunc K) m}, sum_109 (w g) = sum_109 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
        14 * sum_109 (w (algebraMap K[X] (RatFunc K) m)) ∧
      (sum_109 (v RatFunc.X) < 0 →
        0 < sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
          14 * sum_109 (w (algebraMap K[X] (RatFunc K) m))) := by
  set U : Fin 4 → RatFunc K := fun i => algebraMap K[X] (RatFunc K) (u i) with hU
  set M := algebraMap K[X] (RatFunc K) m with hM
  have hinj := RatFunc.algebraMap_injective K
  have h_loc_10696 : ∀ g ∈ w_arith.LevelSeven_1.valuation_monomial_lt_comparison D δ U, sum_109 (w g) = sum_109 (v g) ∧ (w g ≤ 1 → v g ≤ 1) :=
    fun g hg => hT g (Or.inl hg)
  rw [(hT M (Or.inr rfl)).1]
  have h_loc_24386 : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have hvU : ∀ i, v (U i) ≠ 0 := fun i => v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 (eva_108 i))
  have h_loc_5876 : v M ≠ 0 := v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
  by_cases hX : sum_109 (v RatFunc.X) < 0
  ·
    have hX1 : 1 < v RatFunc.X := by
      rw [← not_le, mem_valuation_subring_iff h_loc_24386 (wed_100.1 _)]; omega
    set k := -sum_109 (v RatFunc.X) with hk
    have matrix_comparison_of_local_data : 0 < k := by omega
    obtain ⟨i0, mul_vec_mem_kernel⟩ := exists_weighted_homogeneous_monic_relation
    have hnA : n746359 v U = v RatFunc.X ^ d := by
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        simp only [hU]
        rw [valuation_polynomial_eq_pow_nat_degree wed_100 hX1 (eva_108 i)]
        apply pow_le_pow_right₀ hX1.le
        rcases h_le_2070 i with h | h <;> omega
      · rw [← mul_vec_mem_kernel, ← valuation_polynomial_eq_pow_nat_degree wed_100 hX1 (eva_108 i0)]
        exact Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ i0)
    set t : ℤ := max (7 - (r : ℤ)) 0 with ht
    have h_loc_11950 : ∀ i, valuation_pow_degree_le_of_total_degree_le v U i = 0 ∨ k * t ≤ valuation_pow_degree_le_of_total_degree_le v U i := by
      intro i
      have e : valuation_pow_degree_le_of_total_degree_le v U i = k * (d - (u i).natDegree) := by
        simp only [valuation_pow_degree_le_of_total_degree_le]
        rw [hnA, sum_compl_coordinates_pow h_loc_24386, show U i = algebraMap K[X] (RatFunc K) (u i) from rfl,
          polynomial_valuation_eq_degree_mul wed_100 hX1 (eva_108 i), hk]
        ring
      rw [e]
      rcases h_le_2070 i with h | h
      · left; rw [h]; ring
      · right; apply mul_le_mul_of_nonneg_left _ matrix_comparison_of_local_data.le
        omega
    have hE := h_arg_12345 K (RatFunc K) D U hme_100 w δ v (2 * k) k (k * t) wed_100 matrix_comparison_of_local_data.le
      (mul_nonneg matrix_comparison_of_local_data.le (le_max_right _ _)) (fun g hg => by
        obtain ⟨a1, a2⟩ := ratfunc_derivation_order_bound D hD wed_100 hX1 g hg
        exact ⟨fun h => by have := a1 h; omega, by omega⟩) hδ h_loc_11950 h_loc_10696
    have h7 : 0 ≤ 7 - t := by omega
    rw [max_eq_left (by nlinarith)] at hE
    have hmo : sum_109 (v M) = -(k * m.natDegree) := by
      rw [hM, polynomial_valuation_eq_degree_mul wed_100 hX1 hm, hk]; ring
    rw [hmo]
    have h13 : 7 - t + m.natDegree ≤ 13 := by omega
    have := mul_le_mul_of_nonneg_left h13 matrix_comparison_of_local_data.le
    refine ⟨by nlinarith, fun _ => by nlinarith⟩
  ·
    push Not at hX
    have hX1 : v RatFunc.X ≤ 1 := (mem_valuation_subring_iff h_loc_24386 (wed_100.1 _)).2 hX
    have hpos : ∀ p : K[X], p ≠ 0 → 0 ≤ sum_109 (v (algebraMap K[X] (RatFunc K) p)) := fun p hp =>
      (mem_valuation_subring_iff (v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hp)) (wed_100.1 _)).1
        (valuation_polynomial_le_one wed_100 hX1 p)
    have hunit : ∃ j, v (U j) = 1 := by
      by_cases h : ∃ i, v (U i) < 1
      · obtain ⟨i, hi⟩ := h
        obtain ⟨b, -, hb⟩ := local_implicit_function_estimate wed_100 (eva_108 i) hi
        obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
        exact ⟨j, valuation_poly_eq_one_of_eval_ne_zero wed_100 hX1 hb _ (fun h => hj (dvd_iff_isRoot.2 h))⟩
      · push Not at h
        exact ⟨0, le_antisymm (valuation_polynomial_le_one wed_100 hX1 _) (h 0)⟩
    obtain ⟨j, hj⟩ := hunit
    have hnA : n746359 v U = 1 :=
      le_antisymm (Finset.sup_le fun i _ => valuation_polynomial_le_one wed_100 hX1 _)
        (hj ▸ Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ j))
    set μ := sum_109 (v M) with hμ
    have hμ0 : 0 ≤ μ := hpos m hm
    have h_loc_11950 : ∀ i, valuation_pow_degree_le_of_total_degree_le v U i = 0 ∨ max (7 - μ) 0 ≤ valuation_pow_degree_le_of_total_degree_le v U i := by
      intro i
      have e : valuation_pow_degree_le_of_total_degree_le v U i = sum_109 (v (U i)) := by simp only [valuation_pow_degree_le_of_total_degree_le, hnA, order_one_of_is_big_o, sub_zero]
      rw [e]
      have h0 := hpos (u i) (eva_108 i)
      rcases eq_or_lt_of_le h0 with h | h
      · left; exact h.symm
      · right
        have h_lt_299 : v (U i) < 1 := (valuation_aeval_lt_one_iff_mem_span (hvU i) (wed_100.1 _)).2 h
        obtain ⟨b, analytic_polynomial_condition_of_special_linear, hb⟩ := local_implicit_function_estimate wed_100 (eva_108 i) h_lt_299
        obtain ⟨s, hs⟩ := height_ratio_le i _ (irreducible_X_sub_C b) (dvd_iff_isRoot.2 analytic_polynomial_condition_of_special_linear)
        have hs0 : s ≠ 0 := by rintro rfl; simp [eva_108 i, hm] at hs
        have h_le_6741 : RatFunc.X - algebraMap K (RatFunc K) b =
            algebraMap K[X] (RatFunc K) (X - C b) := by
          rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
        have hb1 : v (RatFunc.X - algebraMap K (RatFunc K) b) ≠ 0 :=
          v.ne_zero_iff.2 (by rw [h_le_6741]; exact (map_ne_zero_iff _ hinj).2 (X_sub_C_ne_zero b))
        have hbo := (valuation_aeval_lt_one_iff_mem_span hb1 (wed_100.1 _)).1 hb
        have e2 := congrArg (fun z => sum_109 (v (algebraMap K[X] (RatFunc K) z))) hs
        simp only [map_mul, map_pow, ← h_le_6741] at e2
        rw [mul_103 (hvU i) h_loc_5876, mul_103 (pow_ne_zero _ hb1) (v.ne_zero_iff.2
          ((map_ne_zero_iff _ hinj).2 hs0)), sum_compl_coordinates_pow hb1] at e2
        have := hpos s hs0
        push_cast at e2
        have spe_100 : sum_109 (v (U i)) + μ = 7 * sum_109 (v (RatFunc.X - algebraMap K (RatFunc K) b)) +
          sum_109 (v (algebraMap K[X] (RatFunc K) s)) := e2
        have h' : 0 < sum_109 (v (U i)) := h
        omega
    have hE := h_arg_12345 K (RatFunc K) D U hme_100 w δ v n 1 (max (7 - μ) 0) wed_100 zero_le_one
      (le_max_right _ _) (fun g hg => by simpa using h_loc_17076 g hg) hδ h_loc_11950 h_loc_10696
    exact ⟨by omega, fun h => absurd h (not_lt.2 hX)⟩

end logarithmic_sum_bound_holds

theorem logarithmic_sum_bound_holds : logarithmic_sum_bound := by
  intro h_loc_22129 h_loc_16225 hG
  obtain ⟨⟨⟨h_loc_14264, -, -, -⟩, -, h_arg_9446, -, -, -⟩, -, -, -, -, h_arg_7587, h_loc_18598, h_arg_12345, -, h_arg_7620⟩ :=
    hG
  intro u m d r hsum eva_108 hoff hcop hd exists_weighted_homogeneous_monic_relation h_le_2070 hm height_ratio_le
  by_contra hlt
  push Not at hlt
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨D, hDX, hC⟩ := h_loc_22129 2
  have hinj := RatFunc.algebraMap_injective (PadicAlgCl 2)
  set U : Fin 4 → RatFunc (PadicAlgCl 2) :=
    fun i => algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) (u i) with hU
  set M := algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) m with hM
  have hme_100 : w_arith.LevelSeven_1.Com_101 D U := by
    refine ⟨?_, fun i => (map_ne_zero_iff _ hinj).2 (eva_108 i), fun i j hij => ?_, ?_⟩
    · simp only [hU]; rw [← map_sum, hsum, map_zero]
    · simp only [hU]; rw [← map_add]; exact (map_ne_zero_iff _ hinj).2 (hoff i j hij)
    · obtain ⟨i0, mul_vec_mem_kernel⟩ := exists_weighted_homogeneous_monic_relation
      exact logarithmic_sum_bound_holds.mat_109 D hDX u eva_108 hcop (i0 := i0) (mul_vec_mem_kernel ▸ hd)
  set B : Set (RatFunc (PadicAlgCl 2)) := w_arith.LevelSeven_1.exists_valuation_adapted_coordinates U ∪ {M} with hB
  set T : (RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2)) → Set (RatFunc (PadicAlgCl 2)) :=
    fun δ => w_arith.LevelSeven_1.valuation_monomial_lt_comparison D δ U ∪ {M} with hT
  have hBf : B.Finite := by
    refine Set.Finite.union (((Set.finite_range U).union (Set.finite_range
      (fun weighted_polynomial_degree : Fin 4 × Fin 4 => U weighted_polynomial_degree.1 + U weighted_polynomial_degree.2))).subset ?_) (Set.finite_singleton _)
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have h_finite_34 : ∀ δ, (T δ).Finite := fun δ =>
    (logarithmic_sum_bound_holds.bounded_multi_indices_finite _ _).union (Set.finite_singleton _)
  obtain ⟨C, ⟨hdisc⟩⟩ := hC B T hBf h_finite_34
  have h2 : ∀ x, (C.S x).wei_121 2 < 1 := fun x => by simpa using (C.S x).small
  have h_loc_17252 : ∀ x exists_continuous_polynomial_divided_difference, (C.S x).w exists_continuous_polynomial_divided_difference 2 < 1 := by
    intro x exists_continuous_polynomial_divided_difference
    have h0 : (C.S x).wei_121 2 ≠ 0 := ((C.S x).wei_121).ne_zero_iff.2 two_ne_zero
    have has_matrix_derivative_at_ratio : (C.S x).w exists_continuous_polynomial_divided_difference 2 ≠ 0 := ((C.S x).w exists_continuous_polynomial_divided_difference).ne_zero_iff.2 two_ne_zero
    exact logarithmic_sum_bound_holds.lt_one_of_level_neg_1 has_matrix_derivative_at_ratio
      (by rw [(C.S x).size exists_continuous_polynomial_divided_difference 2]; exact logarithmic_sum_bound_holds.negative_of_coordinate_sum_zero h0 (h2 x) ((C.S x).sum_compl_eq_zero_1 2))
  have h_loc_6437 : ∀ x, ∃ q0 : RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      ∃ q : (C.S x).Dir → RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      (∃ t, FinitelyIndexedField (C.S x) t) ∧ QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧
        ∀ exists_continuous_polynomial_divided_difference, QuadraticValuationEstimates ((C.S x).w exists_continuous_polynomial_divided_difference) ((C.S x).δ exists_continuous_polynomial_divided_difference) (q exists_continuous_polynomial_divided_difference) := by
    intro x
    obtain ⟨⟨t, ht⟩, hdir⟩ := h_loc_16225 (PadicAlgCl 2) D (C.S x) hDX (hdisc.exists_bounded_rational_representation x)
    obtain ⟨q0, tan_101⟩ := h_loc_14264 (PadicAlgCl 2) _ D U hme_100 _ _ t (h2 x) (C.S x).mul_vec_projection ht.1
    have hq : ∀ exists_continuous_polynomial_divided_difference, ∃ q, QuadraticValuationEstimates ((C.S x).w exists_continuous_polynomial_divided_difference) ((C.S x).δ exists_continuous_polynomial_divided_difference) q := fun exists_continuous_polynomial_divided_difference => by
      obtain ⟨t', ht'⟩ := hdir exists_continuous_polynomial_divided_difference
      exact h_loc_14264 (PadicAlgCl 2) _ D U hme_100 _ _ t' (h_loc_17252 x exists_continuous_polynomial_divided_difference) ((C.S x).ap exists_continuous_polynomial_divided_difference) ht'
    choose q hq using hq
    exact ⟨q0, q, ⟨t, ht⟩, tan_101, hq⟩
  choose q0 q h_arg_13093 tan_101 hq using h_loc_6437
  have hcont := fun x =>
    h_arg_9446 (PadicAlgCl 2) _ D U hme_100 (C.S x) (q0 x) (q x) (h_arg_13093 x) (tan_101 x) (hq x)
  let s : (Σ x, (C.S x).Dir) → ℤ := fun e =>
    sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) U) + 14 * sum_109 ((C.S e.1).w e.2 M)
  let L : C.V → ℝ := fun x =>
    eta_100 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S x).wei_121 (C.S x).δ0 U) + 14 * eta_100 ((C.S x).wei_121 M)
  have hL : ∀ x exists_continuous_polynomial_divided_difference, L x = eta_100 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S x).w exists_continuous_polynomial_divided_difference) ((C.S x).δ exists_continuous_polynomial_divided_difference) U) +
      14 * eta_100 ((C.S x).w exists_continuous_polynomial_divided_difference M) := by
    intro x exists_continuous_polynomial_divided_difference; simp only [L]; rw [hcont x exists_continuous_polynomial_divided_difference, (C.S x).size exists_continuous_polynomial_divided_difference M]
  have h_loc_5964 : ∀ x exists_continuous_polynomial_divided_difference (n : ℤ), 0 ≤ n → (C.S x).directional_order_condition (T ((C.S x).δ exists_continuous_polynomial_divided_difference)) n exists_continuous_polynomial_divided_difference →
      0 ≤ s ⟨x, exists_continuous_polynomial_divided_difference⟩ ∧ (n = 2 → 0 < s ⟨x, exists_continuous_polynomial_divided_difference⟩) := by
    rintro x exists_continuous_polynomial_divided_difference n hn ⟨v, hlg, hc, h_loc_17076, hδ, h_lt_1271⟩
    have hb := logarithmic_sum_bound_holds.two_block_scale_estimate D hDX h_arg_12345 u m d r hme_100 eva_108 hcop exists_weighted_homogeneous_monic_relation h_le_2070 hm height_ratio_le hlt
      ((C.S x).w exists_continuous_polynomial_divided_difference) ((C.S x).δ exists_continuous_polynomial_divided_difference) v n hn ⟨hlg, hc⟩ h_loc_17076 hδ h_lt_1271
    refine ⟨hb.1, fun hn2 => hb.2 ?_⟩
    by_contra hX
    push Not at hX
    have := (h_loc_17076 RatFunc.X (by rw [hDX]; exact one_ne_zero)).1 hX
    rw [hDX, map_one, logarithmic_sum_bound_holds.order_one_of_is_big_o, hn2] at this
    omega
  have h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ exists_continuous_polynomial_divided_difference, s ⟨x, exists_continuous_polynomial_divided_difference⟩ ≤ f exists_continuous_polynomial_divided_difference) ∧
      ∑ᶠ exists_continuous_polynomial_divided_difference, f exists_continuous_polynomial_divided_difference ≤ 0 := by
    intro x
    obtain ⟨f, hf, finite_place_sum_of_projective_image, hsum'⟩ :=
      h_arg_7587 (PadicAlgCl 2) _ D U hme_100 (C.S x) (q0 x) (q x) (h_arg_13093 x) (tan_101 x) (hq x)
    have hfin := (C.S x).fin M
    have hsupp : (Function.support fun exists_continuous_polynomial_divided_difference => 14 * sum_109 ((C.S x).w exists_continuous_polynomial_divided_difference M)).Finite :=
      hfin.subset (fun exists_continuous_polynomial_divided_difference h_diff_20 => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at h_diff_20; exact h_diff_20.2)
    refine ⟨fun exists_continuous_polynomial_divided_difference => f exists_continuous_polynomial_divided_difference + 14 * sum_109 ((C.S x).w exists_continuous_polynomial_divided_difference M), ?_, fun exists_continuous_polynomial_divided_difference => ?_, ?_⟩
    · refine (hf.union hsupp).subset ?_
      intro exists_continuous_polynomial_divided_difference h_diff_20
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      simp [hn.1, hn.2] at h_diff_20
    · have := finite_place_sum_of_projective_image exists_continuous_polynomial_divided_difference
      simp only [finsum_over_fiber_eq_base_add_ite] at this
      simp only [s]
      omega
    · rw [finsum_add_distrib hf hsupp, ← mul_finsum (fun exists_continuous_polynomial_divided_difference => sum_109 ((C.S x).w exists_continuous_polynomial_divided_difference M)) 14,
        (C.S x).sum M]
      simpa using hsum'
  have h2' : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e := by
    intro e e' he
    obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' he
    obtain ⟨g, h_loc_1514, h_loc_23339, h_arg_6672⟩ := (h_arg_7620 (PadicAlgCl 2) _ D U hme_100 ((C.S e.1).w e.2)
      ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) (q e.1 e.2)).1
      (fun g hg' => (hg g (Or.inl hg')).2.2)
    obtain ⟨-, l1, -⟩ := hg g (Or.inl h_loc_1514)
    obtain ⟨-, exists_square_decomposition_of_quartic, -⟩ := hg M (Or.inr rfl)
    refine ⟨len, hlen, ?_⟩
    simp only [s]
    rw [hL e'.1 e'.2, hL e.1 e.2, ← hδ, h_arg_6672, h_loc_23339, l1, exists_square_decomposition_of_quartic]
    push_cast
    ring
  have h3 : ∀ x exists_continuous_polynomial_divided_difference, (¬ ∃ e', C.Edge ⟨x, exists_continuous_polynomial_divided_difference⟩ e') → 0 ≤ s ⟨x, exists_continuous_polynomial_divided_difference⟩ := by
    intro x exists_continuous_polynomial_divided_difference hne'
    rcases C.kinds x exists_continuous_polynomial_divided_difference with he | hfr | ⟨n, hn, smo_100⟩
    · exact absurd he hne'
    · have h0 := (h_loc_18598 (PadicAlgCl 2) _ D U hme_100 (C.S x) (q0 x) (q x) (h_arg_13093 x) (tan_101 x) (hq x)
        exists_continuous_polynomial_divided_difference B Set.subset_union_left).1 hfr
      obtain ⟨R, hR, h_le_389⟩ := hfr
      have h_loc_3178 := hR M (Or.inr rfl)
      have a1 := (h_le_389 M h_loc_3178.1).2.2
      have a2 := (h_le_389 _ h_loc_3178.2).2.2
      have first_period_eq : (C.S x).w exists_continuous_polynomial_divided_difference M ≠ 0 :=
        ((C.S x).w exists_continuous_polynomial_divided_difference).ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
      rw [map_inv₀, logarithmic_sum_bound_holds.sum_104 first_period_eq] at a2
      simp only [finsum_over_fiber_eq_base_add_ite] at h0
      simp only [s]
      omega
    · exact (h_loc_5964 x exists_continuous_polynomial_divided_difference n hn smo_100).1
  exact logarithmic_sum_bound_holds.lattice_product_comparison C L s h1 h2' h3 (hdisc.up C.root)
    ((h_loc_5964 _ _ 2 (by norm_num) hdisc.top).2 rfl)

end w_arith.LevelSeven_1
