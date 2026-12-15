import P.FiniteComparisonData_M80093

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
variable {p n : ℕ}
abbrev prime_matrix_type (p : ℕ) := {q : Nat.Primes // q.1 ≠ p}
def exists_ring_realization_of_stabilizer (p : ℕ) : ℚ →+* EventuallyRingHom p := Pi.ringHom fun _ => Rat.castHom _
theorem residue_matrix_eq_map_matrix (α : transform_compatible n ℚ) : skew_adjoint_of_hermitian_contraction p α = (exists_ring_realization_of_stabilizer p).mapMatrix α := rfl
theorem local_matrix_map_mul (α β : transform_compatible n ℚ) : skew_adjoint_of_hermitian_contraction p (α * β) = skew_adjoint_of_hermitian_contraction p α * skew_adjoint_of_hermitian_contraction p β := map_mul (exists_ring_realization_of_stabilizer p).mapMatrix α β
theorem endpoint_order_one : skew_adjoint_of_hermitian_contraction p (1 : transform_compatible n ℚ) = 1 := map_one (exists_ring_realization_of_stabilizer p).mapMatrix
theorem padic_map_pow (α : transform_compatible n ℚ) (k : ℕ) : skew_adjoint_of_hermitian_contraction p (α ^ k) = skew_adjoint_of_hermitian_contraction p α ^ k := map_pow (exists_ring_realization_of_stabilizer p).mapMatrix α k
theorem skew_adjoint_sub (α β : transform_compatible n ℚ) : skew_adjoint_of_hermitian_contraction p (α - β) = skew_adjoint_of_hermitian_contraction p α - skew_adjoint_of_hermitian_contraction p β := map_sub (exists_ring_realization_of_stabilizer p).mapMatrix α β
theorem padic_cast_mul_vec (α : transform_compatible n ℚ) (x : complex_coordinate_condition n ℚ) : skew_adjoint_of_hermitian_contraction p α *ᵥ isa_101 p x = isa_101 p (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (exists_ring_realization_of_stabilizer p) α x i).symm
theorem exists_rational_functional_and_solution (p : ℕ) : Nonempty (prime_matrix_type p) := by
  obtain ⟨q, h, hq⟩ := Nat.exists_infinite_primes (p + 1)
  exact ⟨⟨⟨q, hq⟩, fun e => by simp only at e; omega⟩⟩
theorem stabilizer_realization_injective : Function.Injective (exists_ring_realization_of_stabilizer p) := fun _ _ h => (exists_rational_functional_and_solution p).elim fun q => Rat.cast_injective (congrFun h q)
theorem modulus_inj : Function.Injective (skew_adjoint_of_hermitian_contraction p : transform_compatible n ℚ → _) := Matrix.map_injective stabilizer_realization_injective
theorem rational_coordinate_embedding_injective : Function.Injective (isa_101 p : complex_coordinate_condition n ℚ → _) := fun _ _ h => funext fun i => stabilizer_realization_injective (congrFun h i)
theorem coordinate_map_mul_vec (A B : transform_compatible n ℤ) : pairing_condition_of_abs_det_le (A * B) = pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_embedding_pow (A : transform_compatible n ℤ) (k : ℕ) : pairing_condition_of_abs_det_le (A ^ k) = pairing_condition_of_abs_det_le A ^ k := map_pow (Int.castRingHom ℚ).mapMatrix A k
def CartierOperator (q : prime_matrix_type p) (r : ℝ) (a : transform_compatible n (EventuallyRingHom p)) : Prop := ∀ i j, ‖a i j q‖ ≤ r
variable {q : prime_matrix_type p} {r s : ℝ} {a b a' b' : transform_compatible n (EventuallyRingHom p)} {M : ℕ}
theorem CartierOperator.mul (h : CartierOperator q r a) (h' : CartierOperator q s b) (hr : 0 ≤ r) (hs : 0 ≤ s) : CartierOperator q (r * s) (a * b) := fun i j => by
  rw [Matrix.mul_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem CartierOperator.add (h : CartierOperator q r a) (h' : CartierOperator q r b) : CartierOperator q r (a + b) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem CartierOperator.exi_106 (h : CartierOperator q r a) : CartierOperator q r (-a) := fun i j => (norm_neg _).trans_le (h i j)
theorem CartierOperator.mono (h : CartierOperator q r a) (e : r ≤ s) : CartierOperator q s a := fun i j => (h i j).trans e
theorem CartierOperator.symm (h : CartierOperator q r (a - b)) : CartierOperator q r (b - a) := neg_sub a b ▸ h.exi_106
theorem CartierOperator.trans (h : CartierOperator q r (a - b)) (h' : CartierOperator q r (b - b')) : CartierOperator q r (a - b') := sub_add_sub_cancel a b b' ▸ h.add h'
theorem cartier_operator_of_integer_matrix (A : transform_compatible n ℤ) : CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le A)) := fun i j =>
  (congrArg norm (Rat.cast_intCast (A i j))).trans_le (IsUltrametricDist.norm_intCast_le_one _ _)
theorem one_out_action_eq_self : CartierOperator q 1 (1 : transform_compatible n (EventuallyRingHom p)) := by
  have := cartier_operator_of_integer_matrix (q := q) (1 : transform_compatible n ℤ)
  rwa [pairing_condition_of_abs_det_le, Matrix.map_one _ Int.cast_zero Int.cast_one, endpoint_order_one] at this
theorem CartierOperator.definable_matrix_mul_eq_one (h : CartierOperator q 1 a) (h' : CartierOperator q 1 b) : CartierOperator q 1 (a * b) := one_mul (1 : ℝ) ▸ h.mul h' one_pos.le one_pos.le
theorem CartierOperator.pow (h : CartierOperator q 1 a) (k : ℕ) : CartierOperator q 1 (a ^ k) := by
  induction k with
  | zero => exact pow_zero a ▸ one_out_action_eq_self
  | succ k ih => exact pow_succ a k ▸ ih.definable_matrix_mul_eq_one h
theorem CartierOperator.coeff_mul_sub_extremes_mem (h : CartierOperator q r (a - a')) (h' : CartierOperator q r (b - b')) (hr : 0 ≤ r) (ha : CartierOperator q 1 a) (hb : CartierOperator q 1 b') :
    CartierOperator q r (a * b - a' * b') := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by noncomm_ring]
  exact (one_mul r ▸ ha.mul h' one_pos.le hr).add (mul_one r ▸ h.mul hb hr one_pos.le)
theorem cartier_sub_self (hr : 0 ≤ r) : CartierOperator q r (a - a) := fun i j => by simpa using hr
theorem CartierOperator.cartier_operator_pow_sub_pow (h : CartierOperator q r (a - a')) (hr : 0 ≤ r) (ha : CartierOperator q 1 a) (ha' : CartierOperator q 1 a') (k : ℕ) : CartierOperator q r (a ^ k - a' ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact cartier_sub_self hr
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.coeff_mul_sub_extremes_mem h hr (ha.pow k) ha'
theorem valuation_condition_iff_cartier_1 : matrix_congruent_at_level M a b ↔ ∀ q : prime_matrix_type p, CartierOperator q ‖(M : ℚ_[q.1.1])‖ (a - b) := ⟨fun h q i j => h i j q, fun h i j q => h q i j⟩
theorem padic_inv_norm_le_of_dvd (q : prime_matrix_type p) (M : ℕ) : ‖(M : ℚ_[q.1.1])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ M
theorem padic_norm_le_of_dvd (q : prime_matrix_type p) {M' : ℕ} (h : M ∣ M') : ‖(M' : ℚ_[q.1.1])‖ ≤ ‖(M : ℚ_[q.1.1])‖ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (padic_inv_norm_le_of_dvd q k)
theorem CartierOperator.cartier_of_sub (h : CartierOperator q r (a - b)) (hr : r ≤ 1) (hb : CartierOperator q 1 b) : CartierOperator q 1 a := sub_add_cancel a b ▸ (h.mono hr).add hb
theorem TwoPointTestFunction.int {u : ℕ → transform_compatible n ℤ} (h : TwoPointTestFunction u a) : CartierOperator q 1 a :=
  (valuation_condition_iff_cartier_1.1 (h 1 one_pos (Nat.coprime_one_left p)) q).symm.cartier_of_sub (padic_inv_norm_le_of_dvd q 1) (cartier_operator_of_integer_matrix _)
theorem not_dvd_den_of_padic_norm_le_one {x : ℚ} (h : ‖(x : ℚ_[q.1.1])‖ ≤ 1) : ¬ q.1.1 ∣ x.den := fun e => by
  have h1 : ‖((x.num : ℤ) : ℚ_[q.1.1])‖ < 1 := by
    rw [← Rat.cast_intCast, ← Rat.mul_den_eq_num, Rat.cast_mul, norm_mul, Rat.cast_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt ?_
    exact_mod_cast (Padic.norm_intCast_lt_one_iff (k := (x.den : ℤ))).2 (Int.natCast_dvd_natCast.2 e)
  exact q.1.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h1)) e)
theorem exists_local_integral_of_valuation_mem (S : Set (prime_matrix_type p)) (hM : 0 < M) {α : transform_compatible n ℚ} (h : ∀ q ∈ S, CartierOperator q ‖(M : ℚ_[q.1.1])‖ (skew_adjoint_of_hermitian_contraction p α)) :
    ∃ (d : ℕ) (A : transform_compatible n ℤ), 0 < d ∧ (∀ q ∈ S, ¬ q.1.1 ∣ d) ∧ (d : ℚ) • α = (M : ℚ) • pairing_condition_of_abs_det_le A := by
  have h0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h1 : ∀ i : Fin n × Fin n, ∃ k, ∏ j : Fin n × Fin n, (α j.1 j.2 / M).den = (α i.1 i.2 / M).den * k := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using h1
  refine ⟨_, .of fun i j => (α i j / M).num * k (i, j), Finset.prod_pos fun (j : Fin n × Fin n) (_ : j ∈ Finset.univ) => (α j.1 j.2 / M).den_pos, fun q hq e => ?_,
    Matrix.ext fun i j => ?_⟩
  · obtain ⟨j, -, e⟩ := (Prime.dvd_finset_prod_iff q.1.2.prime _).1 e
    refine not_dvd_den_of_padic_norm_le_one ?_ e
    rw [Rat.cast_div, norm_div, Rat.cast_natCast]
    exact div_le_one_of_le₀ (h q hq j.1 j.2) (norm_nonneg _)
  · rw [hk (i, j)]
    simp only [pairing_condition_of_abs_det_le, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      ← Rat.mul_den_eq_num]
    field_simp
theorem eqv_of_affine_relation {α β : transform_compatible n ℚ} (hM : 0 < M) (h : matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p α) (skew_adjoint_of_hermitian_contraction p β)) : Eqv p M α β := by
  obtain ⟨d, A, h0, h1, h2⟩ := exists_local_integral_of_valuation_mem Set.univ hM (α := α - β) fun q _ => skew_adjoint_sub α β ▸ valuation_condition_iff_cartier_1.1 h q
  refine ⟨d.primeFactorsList.length, A, ?_⟩
  rw [← Nat.cast_pow, ← Nat.eq_prime_pow_of_unique_prime_dvd h0.ne' fun {l} hl e => by_contra fun e' =>
    h1 ⟨⟨l, hl⟩, e'⟩ trivial e, h2]
theorem valuation_eq_uniformizer_pow_2 (hp : p.Prime) (q : prime_matrix_type p) : ‖(p : ℚ_[q.1.1])‖ = 1 := (padic_inv_norm_le_of_dvd q p).antisymm (not_lt.1 fun h => q.2
  ((Nat.prime_dvd_prime_iff_eq q.1.2 hp).1 (Int.natCast_dvd_natCast.1 (Padic.norm_intCast_lt_one_iff.1 (by exact_mod_cast h)))))
theorem matrix_congruent_of_equiv (hp : p.Prime) {α β : transform_compatible n ℚ} (h : Eqv p M α β) : matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p α) (skew_adjoint_of_hermitian_contraction p β) := fun i j q => by
  obtain ⟨k, A, e⟩ := h
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (congrFun (congrFun e i) j)
  simp only [pairing_condition_of_abs_det_le, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, valuation_eq_uniformizer_pow_2 hp q,
    one_pow, one_mul, Rat.cast_intCast] at this
  rw [← skew_adjoint_sub]
  exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))
theorem germ_bound_of_coordinate_lifts {A B : transform_compatible n ℤ} (hM : 0 < M) (hc : M.Coprime p) (h : matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le A)) (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le B))) : ConjugatePeriodLattice M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := eqv_of_affine_relation hM h
  have := congrFun (congrFun e i) j
  simp only [pairing_condition_of_abs_det_le, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.sub_apply] at this
  refine (Nat.isCoprime_iff_coprime.2 (hc.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  rw [Matrix.sub_apply]
  exact_mod_cast this
theorem eq_of_all_level_congruences (hp : p.Prime) (h3 : 3 < p) (h : ∀ M, Ari_100 p M → matrix_congruent_at_level M a b) : a = b := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => funext fun q => norm_le_zero_iff.1 ?_)
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))) fun k => ?_
  refine (h (3 * q.1.1 ^ k) ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos k), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp).2 h3.ne) (((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left k)⟩
    i j q).trans ((padic_norm_le_of_dvd q (dvd_mul_left _ 3)).trans_eq ?_)
  rw [Nat.cast_pow, norm_pow]

end finite_scale_index.RankedValueSpace
