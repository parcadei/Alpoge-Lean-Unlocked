module
public import P.LocalSqErrorCutoffEstimate_M62496
public import P.InvariantSiegelFamily_M67256

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem finite_place_prime_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

theorem one_lt_exponent_1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem weight_of_column_sums (w : RelationTerm dep → ℝ) (s : Mat_100 dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weighted_span_value_add (ω : ι → ℝ) (s s' : Mat_100 dep) : weighted_span_value p ω (s + s') = weighted_span_value p ω s + weighted_span_value p ω s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem affine_height_add (s s' : Mat_100 dep) : affineHeight_1 p (s + s') = affineHeight_1 p s + affineHeight_1 p s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weighted_span_value_single (ω : ι → ℝ) (β : RelationTerm dep) (e : ℕ) :
    weighted_span_value p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  simp [weighted_span_value, Finsupp.weight_single]

omit [Fact p.Prime] [Fintype ι] in
theorem singleton_indicator_apply (l l' : ι) : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l} l' = if l' = l then 1 else 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem coefficient_bound_nonneg (l l' : ι) : 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l} l' := by
  rw [singleton_indicator_apply]
  split_ifs <;> norm_num

theorem inv_prime_pow_le_weighted_span {s : Mat_100 dep} {β : RelationTerm dep} (h : s β ≠ 0) : 1 / (p : ℝ) ^ β.1.2 ≤ weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1}) s := by
  have hp := finite_place_prime_pos (p := p)
  rw [weighted_span_value, weight_of_column_sums]
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ : RelationTerm dep => s γ * (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
    (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (coefficient_bound_nonneg _ _) (by positivity))) (Finset.mem_univ β))
  rw [singleton_indicator_apply, ite_eq_left rfl]
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h))

variable (p) in
def weighted_tuple_condition (u : ι → ℕ) (s : Mat_100 dep) : Prop := ∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def adjoint_span_degree_condition (u : ι → ℕ) (s : Mat_100 dep) : Prop := weighted_tuple_condition p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem weighted_tuple_additive_relation : AdditiveRelation (weighted_tuple_condition p (dep := dep)) where
  zero l := by simp [weighted_span_value]
  add u u' s s' h h' l := by
    rw [weighted_span_value_add, h l, h' l, Pi.add_apply, Nat.cast_add]
    ring

omit [Fintype ι] in
theorem weighted_tuple_condition.degree_pos_of_tuple_ne_zero {u : ι → ℕ} {s : Mat_100 dep} (h : weighted_tuple_condition p u s) (hu : u ≠ 0) : 1 ≤ s.degree := by
  have hp := finite_place_prime_pos (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  rintro rfl
  have h1 : (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l := by
    have : (0 : ℝ) < u l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    positivity
  rw [← h l] at h1
  simp [weighted_span_value] at h1

omit [Fintype ι] in
theorem weighted_tuple_add (u u' : ι → ℕ) (s s' : Mat_100 dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : weighted_tuple_condition p u s) (h' : weighted_tuple_condition p u' s') :
    adjoint_span_degree_condition p (u + u') (s + s') :=
  ⟨weighted_tuple_additive_relation.add _ _ _ _ h h', by
    rw [map_add]
    exact add_le_add (h.degree_pos_of_tuple_ne_zero hu) (h'.degree_pos_of_tuple_ne_zero hu')⟩

omit [Fintype ι] in
theorem prime_power_single_condition (β : RelationTerm dep) {k : ℕ} (hk : k ≤ β.1.2) :
    weighted_tuple_condition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := finite_place_prime_pos (p := p)
  intro l
  rw [weighted_span_value_single, singleton_indicator_apply]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt β.2
    have e1 : β.1.2 - k = a := by omega
    have e2 : dep β.1.1 - 1 - k = a + b := by omega
    rw [Pi.single_eq_same, e1, e2, hb, ha]
    push_cast
    field_simp
    ring
  · rw [Pi.single_eq_of_ne' h]
    simp

variable (p) in
def LocalMatrixAlgebraData (a s : Mat_100 dep) : Prop := (∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s = weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a) ∧ affineHeight_1 p a ≤ affineHeight_1 p s

variable (p) in
def adjoint_span_relation (a s : Mat_100 dep) : Prop := (∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s = weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a) ∧ affineHeight_1 p a < affineHeight_1 p s

omit [Fact p.Prime] [Fintype ι] in
theorem local_matrix_additive_relation : AdditiveRelation (LocalMatrixAlgebraData p (dep := dep)) where
  zero := ⟨fun _ => rfl, le_rfl⟩
  add a b s s' h h' := ⟨fun l => by rw [weighted_span_value_add, weighted_span_value_add, h.1, h'.1], by
    rw [affine_height_add, affine_height_add]
    exact add_le_add h.2 h'.2⟩

omit [Fact p.Prime] [Fintype ι] in
theorem local_matrix_condition_add (a b s s' : Mat_100 dep) (h : adjoint_span_relation p a s) (h' : LocalMatrixAlgebraData p b s') : adjoint_span_relation p (a + b) (s + s') :=
  ⟨fun l => by rw [weighted_span_value_add, weighted_span_value_add, h.1, h'.1], by
    rw [affine_height_add, affine_height_add]
    exact add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem adjoint_span_degree_condition.local_matrix_condition_single {β : RelationTerm dep} {s : Mat_100 dep} (h : adjoint_span_degree_condition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    adjoint_span_relation p (Finsupp.single β 1) s := by
  have hp := finite_place_prime_pos (p := p)
  have exists_weighted_homogeneous_monic_relation : ∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s = weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) (Finsupp.single β 1) := fun l => by
    have := prime_power_single_condition (p := p) β le_rfl l
    rw [Nat.sub_self, pow_zero] at this
    rw [h.1 l, this]
  have hβ : weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [exists_weighted_homogeneous_monic_relation, weighted_span_value_single, singleton_indicator_apply, ite_eq_left rfl, Nat.cast_one, one_mul]
  have hlo_127 : ∀ γ, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := inv_prime_pow_le_weighted_span (p := p) hγ
    have hl : γ.1.1 = β.1.1 := by
      by_contra eva_108
      rw [exists_weighted_homogeneous_monic_relation, weighted_span_value_single, singleton_indicator_apply, ite_eq_right (Ne.symm eva_108), zero_div, mul_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    rw [hl, hβ, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ one_lt_exponent_1] at h1
    exact ⟨hl, h1⟩
  obtain ⟨γ, hγ, hlt⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra hn
    have hs : s = Finsupp.single β (s β) := by
      ext γ
      by_cases e : γ = β
      · simp [e]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra hγ
        exact e (Subtype.ext (Prod.ext (hlo_127 γ hγ).1 (le_antisymm (not_lt.1 fun hlt => hn ⟨γ, hγ, hlt⟩)
          (hlo_127 γ hγ).2)))
    have h2 := h.2
    rw [hs, Finsupp.degree_single] at h2
    rw [hs, weighted_span_value_single, singleton_indicator_apply, ite_eq_left rfl, mul_eq_right₀ (by positivity), Nat.cast_eq_one] at hβ
    omega
  refine ⟨exists_weighted_homogeneous_monic_relation, ?_⟩
  have e : affineHeight_1 p (Finsupp.single β 1) = β.1.2 * weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1}) s := by
    rw [hβ, affineHeight_1, Finsupp.weight_single, one_smul, mul_one_div]
  have key : ∀ γ : RelationTerm dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2)) =
      s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [singleton_indicator_apply, ite_eq_left (hlo_127 γ hγ).1]
    ring
  rw [e, weighted_span_value, affineHeight_1, weight_of_column_sums, weight_of_column_sums, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ, Finset.mem_univ _, ?_⟩
  · by_cases h0 : s γ = 0
    · simp [h0]
    · rw [key γ h0]
      gcongr
      exact (hlo_127 γ h0).2
  · rw [key γ hγ]
    have : (0 : ℝ) < s γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
    gcongr

theorem weighted_tuple_condition.log_sum_le_weighted_fibre_sum {l : ι} {n : ℕ} {s : Mat_100 dep} (h : weighted_tuple_condition p (Pi.single l n) s) (hn : p ^ dep l ≤ n) (D : ℕ) :
    (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := finite_place_prime_pos (p := p)
  have h1 : (p : ℝ) ≤ weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact_mod_cast hn
  rw [weighted_span_value, weight_of_column_sums] at h1
  refine h1.trans (Finset.sum_le_sum fun β _ => ?_)
  have e : ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) = s β * (1 / (p : ℝ) ^ β.1.2) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, singleton_indicator_apply]
  gcongr
  split_ifs <;> norm_num

theorem sum_prime_powers_le_1 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : 2 * p ^ (D + j) ≤ p * p ^ (D + j) := Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
    have e1 : p ^ (j + 1) * p ^ D = p * p ^ (D + j) := by ring
    have e2 : p ^ (D + 1 + j) = p * p ^ (D + j) := by ring
    rw [Finset.sum_range_succ, e1, e2]
    omega

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
