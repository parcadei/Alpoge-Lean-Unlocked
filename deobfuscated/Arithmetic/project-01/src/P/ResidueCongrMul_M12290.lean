import P.ModelLiftingPrinciples_M96061

noncomputable section

open MvPolynomial

namespace w_arith.dyadic_derivation_condition.FinitePlaces_1

theorem exists_nat_valuation_lt_one_or_contains_base {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) :
    (∃ n : ℕ, O.valuation ((n + 2 : ℕ) : K) < 1) ∨ ∀ a : k, algebraMap k K a ∈ O := by
  classical
  by_cases h : ∃ n : ℕ, O.valuation ((n + 2 : ℕ) : K) < 1
  · exact Or.inl h
  right
  push Not at h
  have log_height_nat_cast_le_finrank_mul : ∀ m : ℕ, 0 < m → O.valuation (m : K) = 1 := by
    intro m hm
    obtain _ | _ | n := m
    · omega
    · simp
    · exact le_antisymm ((O.valuation_le_one_iff _).mpr (natCast_mem O _)) (h n)
  have log_height_rat_cast_le_1 : ∀ q : ℚ, algebraMap k K (algebraMap ℚ k q) ∈ O := by
    intro q
    rw [eq_ratCast, map_ratCast, Rat.cast_def, div_eq_mul_inv]
    refine mul_mem (intCast_mem O _) ((O.valuation_le_one_iff _).mp ?_)
    rw [map_inv₀, log_height_nat_cast_le_finrank_mul _ q.pos, inv_one]
  intro a
  let ψ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O log_height_rat_cast_le_1
  have hint : IsIntegral O (algebraMap k K a) :=
    IsIntegral.map_of_comp_eq ψ (algebraMap k K) (by ext q; rfl) (Algebra.IsIntegral.isIntegral a)
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).mp hint
  rw [← hy]
  exact y.2

variable {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {a b : K}

theorem val_eq_hom_of_mem (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  simp [w_arith.V.FieldValuedPoint.val, ha]

theorem residue_congr_mul (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem z (mul_mem ha hb), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, ← map_mul]
  rfl

theorem has_value_at_add (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem z (add_mem ha hb), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, ← map_add]
  rfl

theorem val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z (one_mem _)]
  exact map_one z.φ

theorem valuation_bound_of_curve_expansion (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => simp only [pow_zero, val_100]
  | succ n ih => rw [pow_succ, residue_congr_mul z (pow_mem ha n) ha, ih, pow_succ]

theorem map_inv_of_mem (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h
  · rw [inv_zero, val_eq_hom_of_mem z (zero_mem _), show z.φ ⟨0, zero_mem _⟩ = 0 from map_zero z.φ, inv_zero]
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← residue_congr_mul z ha ha', mul_inv_cancel₀ h, val_100]

theorem specialization_bound_of_alg_size (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h : a ≠ 0) : z.val a ≠ 0 := by
  intro h0
  have h1 := residue_congr_mul z ha ha'
  rw [mul_inv_cancel₀ h, val_100, h0, zero_mul] at h1
  exact one_ne_zero h1

theorem val_aeval_div (ha : a ∈ z.A) (hb : b ∈ z.A) (hb' : b⁻¹ ∈ z.A) : z.val (a / b) = z.val a / z.val b := by
  rw [div_eq_mul_inv, residue_congr_mul z ha hb', map_inv_of_mem z hb hb', div_eq_mul_inv]

variable {k : Type} [Field k] [Algebra k K] [Algebra k F]

theorem algebra_map_mem_of_generator_mem (hk : ∀ c : k, z.val (algebraMap k K c) = algebraMap k F c) (c : k) :
    algebraMap k K c ∈ z.A := by
  by_cases hc : c = 0
  · rw [hc, map_zero]
    exact zero_mem _
  by_contra hm
  have h := hk c
  simp only [w_arith.V.FieldValuedPoint.val, hm, dite_false] at h
  exact (map_ne_zero (algebraMap k F)).mpr hc h.symm

theorem valuation_aeval {σ : Type} (hk : ∀ c : k, z.val (algebraMap k K c) = algebraMap k F c) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ k) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact ⟨algebra_map_mem_of_generator_mem z hk c, hk c⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [has_value_at_add z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [residue_congr_mul z hp.1 (hx i), hp.2]⟩

end w_arith.dyadic_derivation_condition.FinitePlaces_1
