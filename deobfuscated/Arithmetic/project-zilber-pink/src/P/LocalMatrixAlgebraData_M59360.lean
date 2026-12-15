module
public import P.LocalSqErrorCutoffEstimate_M62496
public import P.InvariantSiegelFamily_M67256

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem finite_place_prime_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem one_lt_exponent_1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem weight_of_column_sums (w : RelationTerm dep → ℝ) (s : Mat_100 dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype s (fun i c => c • w i) fun _ => zero_smul ℕ _]
  exact Finset.sum_congr rfl fun _ _ => nsmul_eq_mul _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weighted_span_value_add (ω : ι → ℝ) (s s' : Mat_100 dep) : weighted_span_value p ω (s + s') = weighted_span_value p ω s + weighted_span_value p ω s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem affine_height_add (s s' : Mat_100 dep) : affineHeight_1 p (s + s') = affineHeight_1 p s + affineHeight_1 p s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weighted_span_value_single (ω : ι → ℝ) (β : RelationTerm dep) (e : ℕ) :
    weighted_span_value p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  rw [weighted_span_value, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] [Fintype ι] in
theorem singleton_indicator_apply (l l' : ι) : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l} l' = if l' = l then 1 else 0 := by
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; by_cases h : l' = l <;> simp [h]

omit [Fact p.Prime] [Fintype ι] in
theorem coefficient_bound_nonneg (l l' : ι) : 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l} l' := by
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num

theorem inv_prime_pow_le_weighted_span {s : Mat_100 dep} {β : RelationTerm dep} (h : s β ≠ 0) :
    1 / (p : ℝ) ^ β.1.2 ≤ weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1}) s := by
  have hp := finite_place_prime_pos (p := p)
  have hs : (1 : ℝ) ≤ s β := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  calc 1 / (p : ℝ) ^ β.1.2 ≤ s β * (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) := by
        rw [singleton_indicator_apply, if_pos rfl]; exact le_mul_of_one_le_left (by positivity) hs
    _ ≤ weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1}) s := by
        rw [weighted_span_value, weight_of_column_sums]
        exact Finset.single_le_sum
          (f := fun γ : RelationTerm dep => (s γ : ℝ) * (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
          (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (coefficient_bound_nonneg _ _) (by positivity)))
          (Finset.mem_univ β)

variable (p) in
def weighted_tuple_condition (u : ι → ℕ) (s : Mat_100 dep) : Prop :=
  ∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def adjoint_span_degree_condition (u : ι → ℕ) (s : Mat_100 dep) : Prop := weighted_tuple_condition p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem weighted_tuple_additive_relation : AdditiveRelation (weighted_tuple_condition p (dep := dep)) :=
  ⟨fun l => by rw [weighted_span_value, map_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, zero_div],
    fun u u' s s' h h' l => by
      rw [weighted_span_value_add, h l, h' l, Pi.add_apply, Nat.cast_add, add_mul, add_div]⟩

omit [Fintype ι] in
theorem weighted_tuple_condition.degree_pos_of_tuple_ne_zero {u : ι → ℕ} {s : Mat_100 dep} (h : weighted_tuple_condition p u s) (hu : u ≠ 0) :
    1 ≤ s.degree := by
  have hp := finite_place_prime_pos (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have h1 := h l
  rw [show s = 0 by simpa [Finsupp.degree_eq_zero_iff] using h0, weighted_span_value, map_zero] at h1
  have hul : (0 : ℝ) < u l := by exact_mod_cast Nat.pos_of_ne_zero hl
  linarith [show (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l by positivity]

omit [Fintype ι] in
theorem weighted_tuple_add (u u' : ι → ℕ) (s s' : Mat_100 dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : weighted_tuple_condition p u s)
    (h' : weighted_tuple_condition p u' s') : adjoint_span_degree_condition p (u + u') (s + s') := by
  have h1 := h.degree_pos_of_tuple_ne_zero hu
  have h2 := h'.degree_pos_of_tuple_ne_zero hu'
  exact ⟨weighted_tuple_additive_relation.add _ _ _ _ h h', by rw [map_add]; omega⟩

omit [Fintype ι] in
theorem prime_power_single_condition (β : RelationTerm dep) {k : ℕ} (hk : k ≤ β.1.2) :
    weighted_tuple_condition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := finite_place_prime_pos (p := p)
  intro l
  rw [weighted_span_value_single, singleton_indicator_apply]
  by_cases hl : β.1.1 = l
  · subst hl
    rw [if_pos rfl, Pi.single_eq_same]
    push_cast
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← pow_succ, ← pow_add,
      ← pow_add]
    have := β.2
    congr 1; omega
  · simp [hl, Pi.single_apply, Ne.symm hl]

variable (p) in
def LocalMatrixAlgebraData (a s : Mat_100 dep) : Prop :=
  (∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s = weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a) ∧ affineHeight_1 p a ≤ affineHeight_1 p s

variable (p) in
def adjoint_span_relation (a s : Mat_100 dep) : Prop :=
  (∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s = weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a) ∧ affineHeight_1 p a < affineHeight_1 p s

omit [Fact p.Prime] [Fintype ι] in
theorem local_matrix_additive_relation : AdditiveRelation (LocalMatrixAlgebraData p (dep := dep)) :=
  ⟨⟨fun _ => rfl, le_rfl⟩, fun a b s s' h h' =>
    ⟨fun l => by simp only [weighted_span_value_add, h.1 l, h'.1 l],
      by simpa only [affine_height_add] using add_le_add h.2 h'.2⟩⟩

omit [Fact p.Prime] [Fintype ι] in
theorem local_matrix_condition_add (a b s s' : Mat_100 dep) (h : adjoint_span_relation p a s) (h' : LocalMatrixAlgebraData p b s') : adjoint_span_relation p (a + b) (s + s') :=
  ⟨fun l => by simp only [weighted_span_value_add, h.1 l, h'.1 l],
    by simpa only [affine_height_add] using add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem adjoint_span_degree_condition.local_matrix_condition_single {β : RelationTerm dep} {s : Mat_100 dep}
    (h : adjoint_span_degree_condition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    adjoint_span_relation p (Finsupp.single β 1) s := by
  have hp := finite_place_prime_pos (p := p)
  have exists_weighted_homogeneous_monic_relation : ∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s = weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) (Finsupp.single β 1) := fun l => by
    have h1 := prime_power_single_condition (p := p) β (le_refl β.1.2) l
    rw [Nat.sub_self, pow_zero, ← h.1 l] at h1; exact h1.symm
  have hβ : weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [exists_weighted_homogeneous_monic_relation, weighted_span_value_single, singleton_indicator_apply, if_pos rfl, Nat.cast_one, one_mul]
  have hsupp : ∀ γ : RelationTerm dep, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := inv_prime_pow_le_weighted_span (p := p) hγ
    have h_le_893 : γ.1.1 = β.1.1 := by
      by_contra eva_108
      rw [exists_weighted_homogeneous_monic_relation, weighted_span_value_single, singleton_indicator_apply, if_neg (Ne.symm eva_108), zero_div, mul_zero] at h1
      linarith [show (0 : ℝ) < 1 / (p : ℝ) ^ γ.1.2 by positivity]
    refine ⟨h_le_893, not_lt.1 fun hlt => ?_⟩
    rw [h_le_893, hβ] at h1
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (p : ℝ) ^ γ.1.2)
      (pow_lt_pow_right₀ one_lt_exponent_1 hlt)]
  have h_loc_5629 : ∀ γ : RelationTerm dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1} γ.1.1 /
      (p : ℝ) ^ γ.1.2)) = s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [singleton_indicator_apply, if_pos (hsupp γ hγ).1]
    ring
  obtain ⟨γ₀, h_loc_18427, height_linear_forms_le⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra! hno
    have hsum : weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1}) s = (s.degree : ℝ) * (1 / (p : ℝ) ^ β.1.2) := by
      rw [weighted_span_value, weight_of_column_sums, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rcases eq_or_ne (s γ) 0 with h0 | h0
      · simp [h0]
      rw [singleton_indicator_apply, if_pos (hsupp γ h0).1, le_antisymm (hno γ h0) (hsupp γ h0).2]
    have h2 : (2 : ℝ) ≤ s.degree := by exact_mod_cast h.2
    have hx : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    rw [hβ] at hsum
    nlinarith
  refine ⟨exists_weighted_homogeneous_monic_relation, ?_⟩
  have hei_109 : affineHeight_1 p (Finsupp.single β 1) = β.1.2 * weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1}) s := by
    rw [hβ, affineHeight_1, Finsupp.weight_single, one_smul, mul_one_div]
  rw [hei_109, weighted_span_value, affineHeight_1, weight_of_column_sums, weight_of_column_sums, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ₀, Finset.mem_univ _, ?_⟩
  · rcases eq_or_ne (s γ) 0 with h0 | h0
    · simp [h0]
    have : (β.1.2 : ℝ) ≤ γ.1.2 := by exact_mod_cast (hsupp γ h0).2
    rw [h_loc_5629 γ h0]; gcongr
  · have : (0 : ℝ) < s γ₀ := by exact_mod_cast Nat.pos_of_ne_zero h_loc_18427
    have : (β.1.2 : ℝ) < γ₀.1.2 := by exact_mod_cast height_linear_forms_le
    rw [h_loc_5629 γ₀ h_loc_18427]; gcongr

theorem weighted_tuple_condition.log_sum_le_weighted_fibre_sum {l : ι} {n : ℕ} {s : Mat_100 dep} (h : weighted_tuple_condition p (Pi.single l n) s) (hn : p ^ dep l ≤ n)
    (D : ℕ) : (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := finite_place_prime_pos (p := p)
  have hn' : (p : ℝ) ^ dep l ≤ n := by exact_mod_cast hn
  have h1 : (p : ℝ) ≤ weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hn' hp.le
  refine h1.trans ?_
  rw [weighted_span_value, weight_of_column_sums]
  refine Finset.sum_le_sum fun β _ => ?_
  have hle : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l} β.1.1 ≤ 1 := by rw [singleton_indicator_apply]; split_ifs <;> norm_num
  rw [Nat.cast_mul, Nat.cast_pow, pow_add, mul_div_mul_left _ _ (by positivity)]
  rw [← mul_one_div (s β : ℝ)]; gcongr

theorem sum_prime_powers_le_1 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, show p ^ (j + 1) * p ^ D = p ^ (D + j) * p by ring,
      show p ^ (D + 1 + j) = p ^ (D + j) * p by ring]
    have h3 : p ^ (D + j) * 2 ≤ p ^ (D + j) * p := Nat.mul_le_mul_left _ hp2
    omega

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
