import P.ChainOfInjectiveReindexing_M50399

namespace is_dependent_over_set.PolynomialSystems

open Matrix MvPolynomial ComplexArithmetic.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ → k} {θ : auxiliary_index_type n → k}
  {a b c l : auxiliary_index_type n}

omit [Fintype n] [DecidableEq n] in
theorem pow_mul_mem_of_span_mul_le : a ∈ NondegenerateAdjointRepresentation n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧ ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [NondegenerateAdjointRepresentation, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

omit [DecidableEq n] in
theorem exists_int_dot_product {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (wed_100 : ∀ i, ∃ z : ℤ, v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using wed_100
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem auxiliary_substitution_mem (ha : a ∈ NondegenerateAdjointRepresentation n) (hb : b ∈ NondegenerateAdjointRepresentation n) : ∃ z : ℤ, auxiliary_polynomial_substitution_1 a b = z := by
  obtain ⟨s, hs⟩ := exists_int_dot_product (pow_mul_mem_of_span_mul_le.1 ha).1 (pow_mul_mem_of_span_mul_le.1 hb).2
  obtain ⟨t, ht⟩ := exists_int_dot_product (pow_mul_mem_of_span_mul_le.1 ha).2 (pow_mul_mem_of_span_mul_le.1 hb).1
  exact ⟨s - t, by rw [auxiliary_polynomial_substitution_1, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem up {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ NondegenerateAdjointRepresentation n) : N • a ∈ NondegenerateAdjointRepresentation n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem smul_coordinate_mem (hm : m ≠ 0) (b : FiniteRelationWitnesses n m) : m • exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation n := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  exact pow_mul_mem_of_span_mul_le.2 ⟨fun i => ⟨b.1 i, by simp [exists_coordinate_slice_degree_lt_three]; field_simp⟩, fun i => ⟨b.2 i, by simp [exists_coordinate_slice_degree_lt_three]; field_simp⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem exists_relation_mod_adjoint (hm : m ≠ 0) (h : m • c ∈ NondegenerateAdjointRepresentation n) : ∃ b : FiniteRelationWitnesses n m, c - exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((pow_mul_mem_of_span_mul_le.1 h).1 i)
  choose t ht using fun i => this _ ((pow_mul_mem_of_span_mul_le.1 h).2 i)
  exact ⟨(s, t), pow_mul_mem_of_span_mul_le.2 ⟨hs, ht⟩⟩

theorem theta_character_int_mul_ne_zero (h : EvenThetaCharacter r e θ) (z : ℤ) (s : ℚ) : e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end is_dependent_over_set.PolynomialSystems
