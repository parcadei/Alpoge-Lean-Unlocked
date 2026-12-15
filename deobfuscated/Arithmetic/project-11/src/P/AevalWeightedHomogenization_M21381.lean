import P.ExistsHomogeneousExtension_M44798

noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 MvPolynomial

section Height

private theorem integer_derivation_eq_zero {a : ℤ} (h : |(a : ℝ)| ≤ 1) : w_arith.derivation_finset_prod a = 0 := by
  rw [w_arith.derivation_finset_prod, max_eq_left h, Real.log_one]

private theorem log_height_add_le_1 (a b : ℤ) : w_arith.derivation_finset_prod (a + b) ≤ w_arith.derivation_finset_prod a + w_arith.derivation_finset_prod b + Real.log 2 := by
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' := le_max_right 1 |(a : ℝ)|
  have hb' := le_max_right 1 |(b : ℝ)|
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) two_ne_zero]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
    _ ≤ _ := by nlinarith

private theorem log_height_sub_le (a b : ℤ) : w_arith.derivation_finset_prod (a - b) ≤ w_arith.derivation_finset_prod a + w_arith.derivation_finset_prod b + Real.log 2 := by
  have h : w_arith.derivation_finset_prod (-b) = w_arith.derivation_finset_prod b := by rw [w_arith.derivation_finset_prod, w_arith.derivation_finset_prod, Int.cast_neg, abs_neg]
  rw [sub_eq_add_neg, ← h]
  exact log_height_add_le_1 a (-b)

variable {σ : Type}

private theorem derivation_coeff_mul_vars_eq_zero (i j : σ) (m : σ →₀ ℕ) :
    w_arith.derivation_finset_prod ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply integer_derivation_eq_zero
  rw [coeff_mul_X', coeff_X]
  split_ifs <;> simp

private theorem log_height_coeff_one (m : σ →₀ ℕ) : w_arith.derivation_finset_prod ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply integer_derivation_eq_zero
  rw [coeff_one]
  split_ifs <;> simp

private theorem log_height_coeff_sub_quadratic (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    w_arith.derivation_finset_prod ((F - X i * X j).coeff m) ≤ w_arith.derivation_finset_prod (F.coeff m) + Real.log 2 := by
  have h := log_height_sub_le (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [derivation_coeff_mul_vars_eq_zero, add_zero] at h
  rwa [coeff_sub]

private theorem log_height_coeff_quadratic_relation (a b c d : σ) (m : σ →₀ ℕ) :
    w_arith.derivation_finset_prod ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  have h1 := log_height_sub_le ((X a * X b + X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := log_height_add_le_1 ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d).coeff m)
  rw [derivation_coeff_mul_vars_eq_zero, derivation_coeff_mul_vars_eq_zero] at h2
  rw [log_height_coeff_one] at h1
  rw [coeff_sub]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
  linarith

private theorem total_degree_mul_vars_le_two (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Homogenize
variable {ι φ : Type} {s : ℕ}

private theorem exists_integral_homogeneous_extension (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    exists_homogeneous_extension (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X distinguished_tower_index ^ (E - Finsupp.weight w a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

private theorem homogeneous_extension_coeff_cases (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (m : tower_index ι φ s →₀ ℕ) :
    (exists_homogeneous_extension w E U).coeff m = 0 ∨ ∃ a, (exists_homogeneous_extension w E U).coeff m = U.coeff a := by
  classical
  unfold exists_homogeneous_extension
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support, Finsupp.mapDomain Sum.inl a +
      Finsupp.single (distinguished_tower_index : tower_index ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, (Finset.sum_eq_single a (fun b _ hba => ite_eq_right fun h => hba ?_)
      (fun h => absurd ha h)).trans (ite_eq_left rfl)⟩
    ext i
    simpa [Finsupp.mapDomain_apply, Sum.inl_injective, distinguished_tower_index, Finsupp.single_apply] using
      congrArg (fun m => m (Sum.inl i)) h
  · exact Or.inl (Finset.sum_eq_zero fun a ha => ite_eq_right fun h => hm ⟨a, ha, h⟩)

private theorem total_degree_homogeneous_extension_le {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : (exists_homogeneous_extension (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [exists_integral_homogeneous_extension]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

private theorem weighted_degree_le_mul {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : weighted_degree_2 w U ≤ B * d := by
  refine Finset.sup_le fun a ha =>
    le_trans ?_ (Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU))
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

private theorem aeval_weighted_monomial_1 {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ)
    (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
      aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul, Finset.prod_pow_eq_pow_sum,
    mul_comm (w _)]
  ring

private theorem aeval_weighted_homogenization_1 {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι ℤ) (x : tower_index ι φ s → R) (y : ι → R)
    (hx : ∀ i, x (Sum.inl i) = y i * x distinguished_tower_index ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (exists_homogeneous_extension (φ := φ) (s := s) w E U) = x distinguished_tower_index ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x distinguished_tower_index ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [exists_integral_homogeneous_extension, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_weighted_monomial_1, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Homogenize

private theorem aeval_integer_cast {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on <;> simp [*]

private theorem coordinate_degree_le {ι : Type} {n k : ℕ} {τ : ι → ℝ} (hτ : ∀ l, τ l ≤ 1 / 4)
    (l : ι) :
    weighted_coordinate_degree n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [weighted_coordinate_degree, Nat.ceil_le, monomial_count_1]
  push_cast
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [hτ l]

section Values

private theorem reciprocal_pow_sub_div_eq_zero (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (valuation_map_eq_one_1 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (valuation_map_eq_one_1 : ℚ) -
      (valuation_map_eq_one_1 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm,
    mul_comm (valuation_map_eq_one_1 : ℚ) ((q : ℚ) ^ b), mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

private theorem rational_remainder_identity (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (valuation_map_eq_one_1 : ℤ) (hu : valuation_map_eq_one_1 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % valuation_map_eq_one_1 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) *
        (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1) - (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) % valuation_map_eq_one_1) / valuation_map_eq_one_1 : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((valuation_map_eq_one_1 : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have h_le_5948 : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / valuation_map_eq_one_1 = B
  push_cast
  rw [h_le_5948]
  field_simp
  ring

end Values

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] in
private theorem packing_transform_bound {integral_transform_congruence Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (h_le_6143 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ integral_transform_congruence)
    (hC : w_arith.ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ) (i : homogeneous_extension_parameter_space κ φ s) :
    w_arith.has_negligible_height (polynomial_degree_bound_12 k) Q' (polynomial_index_bound_2 k * J) (weighted_coordinate_polynomial n k τ ρ u i) := by
  have h_ne_zero_368 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have exh_100 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_le_6877 : 3 * J ≤ (polynomial_index_bound_2 k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [polynomial_index_bound_2]
    push_cast
    nlinarith
  have h_le_6758 : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left exh_100 h_ne_zero_368).trans (by linarith)
  have h_loc_9582 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have exists_weighted_homogeneous_monic_relation : k + (n + 1) * k ^ 2 * k ≤ polynomial_degree_bound_12 k := by
    have : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
      calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
        _ = 2 * k ^ 4 := by ring
    rw [polynomial_degree_bound_12]
    omega
  have h2 : 2 ≤ polynomial_degree_bound_12 k := by
    rw [polynomial_degree_bound_12]
    have := Nat.one_le_pow 8 k hk
    omega
  have hhom : ∀ P : MvPolynomial ι ℤ, w_arith.has_negligible_height k integral_transform_congruence J P →
      w_arith.has_negligible_height (polynomial_degree_bound_12 k) Q' J (exists_homogeneous_extension (φ := φ) (s := s) (weighted_coordinate_degree n k τ)
        (weighted_degree_2 (weighted_coordinate_degree n k τ) P) P) := fun P hP =>
    ⟨(total_degree_homogeneous_extension_le _ _ _ hP.1).trans <| (Nat.add_le_add_left
      (weighted_degree_le_mul _ (coordinate_degree_le fun l => (hC.1 l).2) _ hP.1) k).trans exists_weighted_homogeneous_monic_relation,
      fun m => by
        rcases homogeneous_extension_coeff_cases (weighted_coordinate_degree n k τ) (weighted_degree_2 (weighted_coordinate_degree n k τ) P) P m
          with h | ⟨a, h⟩
        · rw [h, integer_derivation_eq_zero (by simp), mul_zero]
          exact h_ne_zero_368.trans h_le_6143
        · rw [h]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.log_nonneg
            (le_max_left _ _))).trans (hP.2 a)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · change w_arith.has_negligible_height _ _ _ (exists_homogeneous_extension _ _ (u j f) - X (block_coordinate_index_1 j f 0) * X (block_coordinate_index_1
        j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((total_degree_mul_vars_le_two _ _).trans h2)),
        fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (log_height_coeff_sub_quadratic (exists_homogeneous_extension (φ := φ) (s := s)
        (weighted_coordinate_degree n k τ) (weighted_degree_2 (weighted_coordinate_degree n k τ) (u j f)) (u j f))
        (block_coordinate_index_1 j f 0) (block_coordinate_index_1 j f 1) m) h_ne_zero_368
      have := hc m
      nlinarith
    · change w_arith.has_negligible_height _ _ _ (X (block_coordinate_index_1 j f 2) * X distinguished_tower_index +
        X (block_coordinate_index_1 j f 3) * X (block_coordinate_index_1 j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((total_degree_mul_vars_le_two _ _).trans h2) ((total_degree_mul_vars_le_two _ _).trans h2)))
        (by rw [totalDegree_one]; exact Nat.zero_le _)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (log_height_coeff_quadratic_relation
        (block_coordinate_index_1 j f 2 : tower_index ι φ s) distinguished_tower_index (block_coordinate_index_1 j f 3) (block_coordinate_index_1 j f 0) m)
        h_ne_zero_368
      nlinarith

omit [Fintype ι] [Fintype κ] in
private theorem packing_index_estimate {integral_transform_congruence : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {q : ℕ} (hq : q ≠ 0) (hC : w_arith.ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ)
    (i : homogeneous_extension_parameter_space κ φ s) :
    aeval (fun l => (tower_coordinates n k q J z u l : ℚ) / (q : ℚ) ^ auxiliary_index_weight n k q J τ z u l)
      (weighted_coordinate_polynomial n k τ ρ u i) = 0 := by
  have tan_101 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  set x : tower_index ι φ s → ℚ :=
    fun l => (tower_coordinates n k q J z u l : ℚ) / (q : ℚ) ^ auxiliary_index_weight n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x distinguished_tower_index ^ weighted_coordinate_degree n k τ i := fun i => by
    change (z i : ℚ) / (q : ℚ) ^ (discretization_size n k q J * weighted_coordinate_degree n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ discretization_size n k q J) ^ weighted_coordinate_degree n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  have hU := fun U => aeval_weighted_homogenization_1 (φ := φ) (s := s) (weighted_coordinate_degree n k τ)
    (weighted_degree_2 (weighted_coordinate_degree n k τ) U) U x (fun i => (z i : ℚ)) hx
    (fun a ha => Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · change aeval x (exists_homogeneous_extension _ _ (ρ i)) = 0
    rw [hU, aeval_integer_cast, (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · fin_cases a
    · change aeval x (exists_homogeneous_extension _ _ (u j f) - X (block_coordinate_index_1 j f 0) * X (block_coordinate_index_1 j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X, hU, aeval_integer_cast]
      exact reciprocal_pow_sub_div_eq_zero q _ _ _ tan_101 _
    · change aeval x (X (block_coordinate_index_1 j f 2) * X distinguished_tower_index +
        X (block_coordinate_index_1 j f 3) * X (block_coordinate_index_1 j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact rational_remainder_identity q _ _ tan_101 _ ((hC.2.2 j j.isLt).1 f).2.2.1.ne'

theorem polynomial_family_auxiliary_estimate (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {integral_transform_congruence Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (blo_104 : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ integral_transform_congruence) (hC : w_arith.ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ) (hq : q.Prime)
    (h_le_6852 : (q : ℝ) ≤ 2 * (polynomial_index_bound_2 k * J) ^ 10) (i : homogeneous_extension_parameter_space κ φ s) :
    w_arith.has_negligible_height (polynomial_degree_bound_12 k) Q' (polynomial_index_bound_2 k * J) (weighted_coordinate_polynomial n k τ ρ u i) ∧
      aeval (fun l => (tower_coordinates n k q J z u l : ℚ) / (q : ℚ) ^ auxiliary_index_weight n k q J τ z u l)
        (weighted_coordinate_polynomial n k τ ρ u i) = 0 := by
  have hk : 0 < k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_self_pow two_ne_zero _))
  exact ⟨packing_transform_bound hk hnk (le_trans (by exact_mod_cast hN) blo_104) (by omega) hC i,
    packing_index_estimate hq.ne_zero hC i⟩

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem eval_coordinate_generator {q : ℕ} {J : ℝ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {j : ℕ} (hj : j < s) (f : φ) :
    tower_coordinates n k q J z u (tower_generator_index s j f) = eval z (u j f) := by
  simp only [tower_generator_index, hj, ↓reduceDIte]
  rfl

end ExplicitBounds_1.polynomial_lifting_property
