import P.EquivariantRadialContraction_M76444

namespace w_arith.ValuedFieldExtensions_5.RingExpr.PolynomialAbsoluteValue_1

open Filter

variable {K : Type} [Field K]

def filtered_witt_bound (s : Finset K) (τ : supported_on K) : Prop := ∀ a ∈ s, τ.v (τ.φ a) ≤ 1

def projective_point_field_condition (s : Finset K) (D B : ℕ) (c : K) (τ : supported_on K) : Prop :=
  filtered_witt_bound s τ → τ.v ((D : τ.k) * τ.φ c) ≤ B ∧ (IsNonarchimedean τ.v → τ.v ((D : τ.k) * τ.φ c) ≤ 1)

def SublatticeShiftAndTailConditions (s : Finset K) (c : K) : Prop := ∃ D B : ℕ, D ≠ 0 ∧ ∀ᶠ τ in gen K, projective_point_field_condition s D B c τ

theorem mul_le_one_of_bounds {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

theorem nat_cast_le_one_of_nonarchimedean_1 {k : Type} [Field k] {v : AbsoluteValue k ℝ} (hna : IsNonarchimedean v) (n : ℕ) :
    v (n : k) ≤ 1 :=
  hna.apply_natCast_le_one (by simp) (by simp)

omit [Field K] in
theorem projective_point_field_condition_mono_1 {s : Finset K} {D B B' : ℕ} {c : K} {τ : supported_on K} (h : projective_point_field_condition s D B c τ) (hB : B ≤ B') :
    projective_point_field_condition s D B' c τ := fun hs =>
  ⟨(h hs).1.trans (by exact_mod_cast hB), (h hs).2⟩

omit [Field K] in
theorem projective_field_condition_scale {s : Finset K} {D B : ℕ} {c : K} {τ : supported_on K} (h : projective_point_field_condition s D B c τ) (E : ℕ) :
    projective_point_field_condition s (E * D) (E * B) c τ := by
  intro hs
  obtain ⟨h1, h2⟩ := h hs
  have e : ((E * D : ℕ) : τ.k) * τ.φ c = (E : τ.k) * ((D : τ.k) * τ.φ c) := by push_cast; ring
  rw [e, map_mul]
  refine ⟨?_, fun hna => mul_le_one_of_bounds (nat_cast_le_one_of_nonarchimedean_1 hna E) (τ.v.nonneg _) (h2 hna)⟩
  push_cast
  exact mul_le_mul (τ.v.apply_nat_le_self E) h1 (τ.v.nonneg _) (Nat.cast_nonneg _)

theorem field_condition_mul {s : Finset K} {D1 vector_submodule_of_matrix D2 differential_field_condition_11 : ℕ} {c1 c2 : K} {τ : supported_on K} (h1 : projective_point_field_condition s D1 vector_submodule_of_matrix c1 τ)
    (h2 : projective_point_field_condition s D2 differential_field_condition_11 c2 τ) (he : τ.φ (c1 + c2) = τ.φ c1 + τ.φ c2) :
    projective_point_field_condition s (D1 * D2) (D2 * vector_submodule_of_matrix + D1 * differential_field_condition_11) (c1 + c2) τ := by
  intro hs
  obtain ⟨a1, evr_100⟩ := h1 hs
  obtain ⟨a2, blm_100⟩ := h2 hs
  have e : ((D1 * D2 : ℕ) : τ.k) * τ.φ (c1 + c2) =
      (D2 : τ.k) * ((D1 : τ.k) * τ.φ c1) + (D1 : τ.k) * ((D2 : τ.k) * τ.φ c2) := by
    rw [he]; push_cast; ring
  rw [e]
  refine ⟨?_, fun hna => ?_⟩
  · calc _ ≤ τ.v ((D2 : τ.k) * ((D1 : τ.k) * τ.φ c1)) + τ.v ((D1 : τ.k) * ((D2 : τ.k) * τ.φ c2)) :=
          τ.v.add_le _ _
      _ ≤ (D2 : ℝ) * vector_submodule_of_matrix + D1 * differential_field_condition_11 := by
        rw [map_mul τ.v (D2 : τ.k) ((D1 : τ.k) * τ.φ c1), map_mul τ.v (D1 : τ.k) ((D2 : τ.k) * τ.φ c2)]
        exact add_le_add (mul_le_mul (τ.v.apply_nat_le_self _) a1 (τ.v.nonneg _) (Nat.cast_nonneg _))
          (mul_le_mul (τ.v.apply_nat_le_self _) a2 (τ.v.nonneg _) (Nat.cast_nonneg _))
      _ = _ := by push_cast; ring
  · refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_one_of_bounds (nat_cast_le_one_of_nonarchimedean_1 hna _) (τ.v.nonneg _) (evr_100 hna)
    · exact mul_le_one_of_bounds (nat_cast_le_one_of_nonarchimedean_1 hna _) (τ.v.nonneg _) (blm_100 hna)

theorem projective_point_field_condition_mul {s : Finset K} {D1 vector_submodule_of_matrix D2 differential_field_condition_11 : ℕ} {c1 c2 : K} {τ : supported_on K} (h1 : projective_point_field_condition s D1 vector_submodule_of_matrix c1 τ)
    (h2 : projective_point_field_condition s D2 differential_field_condition_11 c2 τ) (he : τ.φ (c1 * c2) = τ.φ c1 * τ.φ c2) :
    projective_point_field_condition s (D1 * D2) (vector_submodule_of_matrix * differential_field_condition_11) (c1 * c2) τ := by
  intro hs
  obtain ⟨a1, evr_100⟩ := h1 hs
  obtain ⟨a2, blm_100⟩ := h2 hs
  have e : ((D1 * D2 : ℕ) : τ.k) * τ.φ (c1 * c2) = ((D1 : τ.k) * τ.φ c1) * ((D2 : τ.k) * τ.φ c2) := by
    rw [he]; push_cast; ring
  rw [e, map_mul]
  refine ⟨?_, fun hna => mul_le_one_of_bounds (evr_100 hna) (τ.v.nonneg _) (blm_100 hna)⟩
  push_cast
  exact mul_le_mul a1 a2 (τ.v.nonneg _) (Nat.cast_nonneg _)

theorem eventually_projective_bound_rat [CharZero K] (s : Finset K) (q : ℚ) :
    ∀ᶠ τ in gen K, projective_point_field_condition s q.den q.num.natAbs (algebraMap ℚ K q) τ := by
  have hq : ((q.den : ℕ) : K) * algebraMap ℚ K q = (q.num : K) := by
    have hd : ((q.den : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    rw [eq_ratCast, Rat.cast_def]
    field_simp
  have h := eventually_field_hom_supported (K := K)
  filter_upwards [h.mul ((q.den : ℕ) : K) (algebraMap ℚ K q), h.natCast q.den, h.power_series_condition_map q.num]
    with τ e1 e2 spe_100
  have e : ((q.den : ℕ) : τ.k) * τ.φ (algebraMap ℚ K q) = (q.num : τ.k) := by
    rw [← e2, ← e1, hq, spe_100]
  intro _
  rw [e]
  refine ⟨?_, fun hna => hna.apply_intCast_le_one (by simp) (by simp) fun a => map_neg_eq_map τ.v a⟩
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg q.num <;> rw [hm] <;> simp [τ.v.apply_nat_le_self]

theorem bounded_sum_of_mem_adjoin [CharZero K] (s : Finset K) {c : K} (hc : c ∈ Algebra.adjoin ℚ (s : Set K)) :
    SublatticeShiftAndTailConditions s c := by
  have h := eventually_field_hom_supported (K := K)
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨1, 1, one_ne_zero, .of_forall fun τ hs => ?_⟩
    have hx1 := hs x hx
    simp only [Nat.cast_one, one_mul]
    exact ⟨hx1, fun _ => hx1⟩
  | algebraMap q => exact ⟨q.den, q.num.natAbs, q.den_ne_zero, eventually_projective_bound_rat s q⟩
  | add x y _ _ hx hy =>
    obtain ⟨D1, vector_submodule_of_matrix, h1, e1⟩ := hx
    obtain ⟨D2, differential_field_condition_11, h2, e2⟩ := hy
    refine ⟨D1 * D2, D2 * vector_submodule_of_matrix + D1 * differential_field_condition_11, mul_ne_zero h1 h2, ?_⟩
    filter_upwards [e1, e2, h.add x y] with τ a b e
    exact field_condition_mul a b e
  | mul x y _ _ hx hy =>
    obtain ⟨D1, vector_submodule_of_matrix, h1, e1⟩ := hx
    obtain ⟨D2, differential_field_condition_11, h2, e2⟩ := hy
    refine ⟨D1 * D2, vector_submodule_of_matrix * differential_field_condition_11, mul_ne_zero h1 h2, ?_⟩
    filter_upwards [e1, e2, h.mul x y] with τ a b e
    exact projective_point_field_condition_mul a b e

theorem exists_uniform_projective_bound_1 (s : Finset K) (c : ℕ → K) (n : ℕ) (h : ∀ i < n, SublatticeShiftAndTailConditions s (c i)) :
    ∃ D B : ℕ, D ≠ 0 ∧ ∀ᶠ τ in gen K, ∀ i < n, projective_point_field_condition s D B (c i) τ := by
  induction n with
  | zero => exact ⟨1, 0, one_ne_zero, .of_forall fun τ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨D1, vector_submodule_of_matrix, h1, e1⟩ := ih fun i hi => h i (by omega)
    obtain ⟨D2, differential_field_condition_11, h2, e2⟩ := h n (by omega)
    refine ⟨D2 * D1, D2 * vector_submodule_of_matrix + D1 * differential_field_condition_11, mul_ne_zero h2 h1, ?_⟩
    filter_upwards [e1, e2] with τ a b i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact projective_point_field_condition_mono_1 (projective_field_condition_scale (a i hi) D2) (by omega)
    · have := projective_field_condition_scale b D1
      rw [mul_comm D1 D2] at this
      exact projective_point_field_condition_mono_1 this (by omega)

theorem valuation_sum_le_1 {k : Type} [Field k] (v : AbsoluteValue k ℝ) (hna : IsNonarchimedean v) {ι : Type}
    (S : Finset ι) (f : ι → k) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ S, v (f i) ≤ M) :
    v (∑ i ∈ S, f i) ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hM
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (hna _ _).trans (max_le (h j (Finset.mem_insert_self j S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem root_abs_le_of_coeff_bound {k : Type} [Field k] (v : AbsoluteValue k ℝ) (n : ℕ) (b : ℕ → k) (w : k)
    (hw : ∑ i ∈ Finset.range n, b i * w ^ i + w ^ n = 0) (C : ℕ) (hb : ∀ i < n, v (b i) ≤ C) :
    v w ≤ ((max 1 (n * C) : ℕ) : ℝ) ∧ (IsNonarchimedean v → (∀ i < n, v (b i) ≤ 1) → v w ≤ 1) := by
  have key : v w ^ n = v (∑ i ∈ Finset.range n, b i * w ^ i) := by
    rw [← map_pow, eq_neg_of_add_eq_zero_right hw, map_neg_eq_map]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero => simp at hw
    | succ m => exact ⟨m, rfl⟩
  constructor
  · by_contra hlt
    replace hlt := not_le.mp hlt
    have h1 : 1 < v w := lt_of_le_of_lt (by exact_mod_cast le_max_left 1 ((m + 1) * C)) hlt
    have h2 : (((m + 1) * C : ℕ) : ℝ) < v w :=
      lt_of_le_of_lt (by exact_mod_cast le_max_right 1 ((m + 1) * C)) hlt
    have hs : v (∑ i ∈ Finset.range (m + 1), b i * w ^ i) ≤
        ∑ _i ∈ Finset.range (m + 1), (C : ℝ) * v w ^ m := by
      refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [map_mul, map_pow]
      exact mul_le_mul (hb i (Finset.mem_range.mp hi))
        (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (pow_nonneg (v.nonneg _) _) (Nat.cast_nonneg _)
    rw [← key, Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ] at hs
    have hp : 0 < v w ^ m := pow_pos (zero_lt_one.trans h1) m
    push_cast at h2 hs
    nlinarith
  · intro hna hb1
    by_contra hlt
    replace hlt := not_le.mp hlt
    have hs : v (∑ i ∈ Finset.range (m + 1), b i * w ^ i) ≤ v w ^ m :=
      valuation_sum_le_1 v hna _ _ (pow_nonneg (v.nonneg _) _) fun i hi => by
        rw [map_mul, map_pow]
        calc v (b i) * v w ^ i ≤ 1 * v w ^ m :=
              mul_le_mul (hb1 i (Finset.mem_range.mp hi))
                (pow_le_pow_right₀ hlt.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
                (pow_nonneg (v.nonneg _) _) zero_le_one
          _ = _ := one_mul _
    rw [← key, pow_succ] at hs
    have hp : 0 < v w ^ m := pow_pos (zero_lt_one.trans hlt) m
    nlinarith

end w_arith.ValuedFieldExtensions_5.RingExpr.PolynomialAbsoluteValue_1

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Filter PolynomialAbsoluteValue_1

theorem intermediate_polynomial_condition_holds_3 : intermediate_field_polynomial_condition_21 := by
  intro K _ _ s y hy
  obtain ⟨p, hm, hp⟩ := hy
  let c : ℕ → K := fun i => (p.coeff i : K)
  have hrel : ∑ i ∈ Finset.range p.natDegree, c i * y ^ i + y ^ p.natDegree = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree] at hp
    simpa [c] using hp
  obtain ⟨n, hrel⟩ : ∃ n, ∑ i ∈ Finset.range n, c i * y ^ i + y ^ n = 0 := ⟨_, hrel⟩
  obtain ⟨D, B, hD, exi_115⟩ := exists_uniform_projective_bound_1 s c n fun i _ => bounded_sum_of_mem_adjoin s (p.coeff i).2
  refine ⟨D, max 1 (n * (D ^ n * B)), hD, ?_⟩
  have h := eventually_field_hom_supported (K := K)
  filter_upwards [exi_115, h.weighted_laurent_linear_combination (Finset.range n) c (fun i => y ^ i),
    (eventually_all_finset (Finset.range n)).mpr fun i _ => h.pow y i,
    h.add (∑ i ∈ Finset.range n, c i * y ^ i) (y ^ n), h.pow y n, h.exists_bounded_local_ideal_expansion] with τ eval2_smul_of_is_homogeneous e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions hs
  have hk : ∑ i ∈ Finset.range n, τ.φ (c i) * τ.φ y ^ i + τ.φ y ^ n = 0 := by
    rw [← integral_polynomial_hypothesis_of_aux_conditions, ← hrel, spe_100, e1, finite_prime_condition_of_max_valuation_diff]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [e2 i hi]
  have hw : ∑ i ∈ Finset.range n, ((D : τ.k) ^ (n - i) * τ.φ (c i)) * ((D : τ.k) * τ.φ y) ^ i +
      ((D : τ.k) * τ.φ y) ^ n = 0 := by
    have h0 : (D : τ.k) ^ n * (∑ i ∈ Finset.range n, τ.φ (c i) * τ.φ y ^ i + τ.φ y ^ n) = 0 := by
      rw [hk, mul_zero]
    rw [← h0, mul_add, Finset.mul_sum, mul_pow]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, ← pow_sub_mul_pow (D : τ.k) (Finset.mem_range.mp hi).le]
    ring
  have hb : ∀ i < n, τ.v ((D : τ.k) ^ (n - i) * τ.φ (c i)) ≤ ((D ^ n * B : ℕ) : ℝ) ∧
      (IsNonarchimedean τ.v → τ.v ((D : τ.k) ^ (n - i) * τ.φ (c i)) ≤ 1) := by
    intro i hi
    obtain ⟨a1, a2⟩ := eval2_smul_of_is_homogeneous i hi hs
    have e : (D : τ.k) ^ (n - i) * τ.φ (c i) = (D : τ.k) ^ (n - i - 1) * ((D : τ.k) * τ.φ (c i)) := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n - i)]
    rw [e, map_mul, map_pow]
    constructor
    · calc _ ≤ (D : ℝ) ^ (n - i - 1) * B :=
            mul_le_mul (pow_le_pow_left₀ (τ.v.nonneg _) (τ.v.apply_nat_le_self D) _) a1 (τ.v.nonneg _)
              (pow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ (D : ℝ) ^ n * B := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD) (by omega))
            (Nat.cast_nonneg _)
        _ = _ := by push_cast; ring
    · intro hna
      exact mul_le_one_of_bounds (pow_le_one₀ (τ.v.nonneg _) (nat_cast_le_one_of_nonarchimedean_1 hna D)) (τ.v.nonneg _) (a2 hna)
  obtain ⟨r1, r2⟩ := root_abs_le_of_coeff_bound τ.v n _ _ hw (D ^ n * B) fun i hi => (hb i hi).1
  rw [← map_mul]
  exact ⟨r1, fun hna => r2 hna fun i hi => (hb i hi).2 hna⟩

end w_arith.ValuedFieldExtensions_5.RingExpr
