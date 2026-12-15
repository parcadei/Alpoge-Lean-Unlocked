module
public import P.ExistsAnalyticInverseAdd_M62924
public import P.NumberFieldValuationHypothesis_M79652

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
open w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.ProperIntegralVariety w_arith.V Module

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

variable (A : V.CartierDivisor)

theorem weighted_frame_zero (m : ℕ) : A.Wei_100 m 0 := fun x => by
  rw [zero_mul]
  exact (localRing_1 x).zero_mem

theorem weighted_frame_add {m : ℕ} {f g : V.K} (hf : A.Wei_100 m f) (hg : A.Wei_100 m g) : A.Wei_100 m (f + g) := fun x => by
  rw [add_mul]
  exact (localRing_1 x).add_mem (hf x) (hg x)

theorem weighted_frame_smul {m : ℕ} (c : k) {f : V.K} (hf : A.Wei_100 m f) : A.Wei_100 m (c • f) := fun x => by
  rw [Algebra.smul_def, mul_assoc]
  exact (localRing_1 x).mul_mem (formal_relation_constant x c) (hf x)

theorem weighted_frame_polynomials_mul {m m' : ℕ} {f g : V.K} (hf : A.Wei_100 m f) (hg : A.Wei_100 m' g) :
    A.Wei_100 (m + m') (f * g) := fun x => by
  rw [pow_add, mul_mul_mul_comm]
  exact (localRing_1 x).mul_mem (hf x) (hg x)

def exists_polynomial_of_independent_ratios (m : ℕ) : Submodule k V.K where
  carrier := {f | A.Wei_100 m f}
  add_mem' := weighted_frame_add A
  zero_mem' := weighted_frame_zero A m
  smul_mem' c _ hf := weighted_frame_smul A c hf

theorem weighted_frame_set_eq (m : ℕ) : Submodule.span k {f | A.Wei_100 m f} = exists_polynomial_of_independent_ratios A m :=
  Submodule.span_eq (exists_polynomial_of_independent_ratios A m)

theorem exists_nonzero_section_of_projective_measure (hA : A.projective_measure_condition) : ∃ m, 0 < m ∧ ∃ f, f ≠ 0 ∧ A.Wei_100 m f := by
  obtain ⟨c, hc, h_exists_106⟩ := hA
  obtain ⟨m, hm, hm1⟩ := (h_exists_106.and_eventually (Filter.eventually_ge_atTop 1)).exists
  have ten_101 : (1 : ℝ) ≤ (m : ℝ) ^ V.dim := one_le_pow₀ (by exact_mod_cast hm1)
  have hpos : (0 : ℝ) < finrank k (Submodule.span k {f | A.Wei_100 m f}) :=
    lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le one_pos ten_101)) hm
  rw [weighted_frame_set_eq] at hpos
  have eva_108 : exists_polynomial_of_independent_ratios A m ≠ ⊥ := fun h => by
    rw [h, finrank_bot, Nat.cast_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, eq_zero_of_rat_mul_integral⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
  exact ⟨m, hm1, f, eq_zero_of_rat_mul_integral, hf⟩

def field_generated_by_family : IntermediateField k V.K :=
  IntermediateField.adjoin k {f | ∃ m, 0 < m ∧ ∃ s s', A.Wei_100 m s ∧ A.Wei_100 m s' ∧ s' ≠ 0 ∧ f = s / s'}

theorem frame_polynomial_ratio_mem {m : ℕ} (hm : 0 < m) {s s' : V.K} (hs : A.Wei_100 m s) (hs' : A.Wei_100 m s')
    (h0 : s' ≠ 0) : s / s' ∈ field_generated_by_family A :=
  IntermediateField.subset_adjoin _ _ ⟨m, hm, s, s', hs, hs', h0, rfl⟩

end w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
