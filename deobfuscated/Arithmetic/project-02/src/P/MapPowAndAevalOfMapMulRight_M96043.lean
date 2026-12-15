import P.TendstoOfFlatValuationTransfer_M08963

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal Classical

namespace IntegralCoordinates_3

variable {F M : Type} [Field F] [Field M] [Algebra F M] (A : Finset M)

theorem up {c c' : ℕ} (h : c ≤ c') : EquivariantPeriodMap F (c • is_algebraic_of_mem_adjoin_1 id A) ⊆ EquivariantPeriodMap F (c' • is_algebraic_of_mem_adjoin_1 id A) :=
  EquivariantPeriodMap.mono (nsmul_le_nsmul_left (matrix_intertwining_size_nonneg id A) h)

theorem map_pow_and_aeval_of_map_mul_right {z : M} (h : z ∈ Algebra.adjoin F (A : Set M)) : ∃ c : ℕ, z ∈ EquivariantPeriodMap F (c • is_algebraic_of_mem_adjoin_1 id A) := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1, by simpa using EquivariantPeriodMap.is_algebraic_of_mem_adjoin_1 id ha⟩
  | algebraMap c => exact ⟨0, by simpa using EquivariantPeriodMap.const c⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', (effective_form_submodule F _).add_mem (up A (by omega) ha) (up A (by omega) hb)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', add_nsmul (is_algebraic_of_mem_adjoin_1 id A) c c' ▸ EquivariantPeriodMap.mul ha hb⟩

theorem int {z : M} (h : IsIntegral (Algebra.adjoin F (A : Set M)) z) : ∃ c : ℕ, z ∈ EquivariantPeriodMap F (c • is_algebraic_of_mem_adjoin_1 id A) := by
  obtain ⟨p, hp, h0⟩ := h
  choose c hc using fun i => map_pow_and_aeval_of_map_mul_right A (p.coeff i).2
  refine ⟨(Finset.range p.natDegree).sup c, fun v wed_100 => not_lt.1 fun h => ?_⟩
  have h1 : 1 < v z := by exact_mod_cast (Real.one_le_exp (nsmul_nonneg (matrix_intertwining_size_nonneg id A) _ v)).trans_lt h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at h0
  refine absurd (v.map_sum_lt (g := v z ^ p.natDegree) (by positivity) fun i hi => ?_) (by rw [h0]; simp)
  have h2 : v (p.coeff i) < v z := by exact_mod_cast (up A (Finset.le_sup hi) (hc i) v wed_100).trans_lt h
  rw [map_mul, map_pow]
  refine (mul_lt_mul_of_pos_right h2 (by positivity)).trans_le ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)

end IntegralCoordinates_3

open IntegralCoordinates_3 in
theorem integral_extension_valuation_condition : valuation_ramification_condition_1 := by
  intro F M _ _ _ A B hA
  simp only [EffectiveForm_1, mem_setOf_eq, EquivariantPeriodMap.mem_period_sub_iff, id]
  induction B using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by simpa using EquivariantPeriodMap.tendsto_of_flat_valuation_transfer⟩
  | insert b B _ ih =>
    obtain ⟨c, f, pair_eq_code_of_equality, hf, hB⟩ := ih
    obtain ⟨y, frame_residual, hy⟩ := (isAlgebraic_adjoin_iff.1 (hA.1 b)).exists_integral_multiple
    obtain ⟨c₁, h1⟩ := map_pow_and_aeval_of_map_mul_right A y.2
    obtain ⟨c₂, h2⟩ := int A hy
    have h3 := up A (c₁.le_add_right c₂) h1
    refine ⟨c + (c₁ + c₂), f * y, mul_ne_zero pair_eq_code_of_equality fun e => frame_residual (Subtype.ext e), ?_⟩
    rw [add_nsmul, Finset.forall_mem_insert, mul_assoc]
    exact ⟨EquivariantPeriodMap.mul hf h3, EquivariantPeriodMap.mul hf (up A (c₂.le_add_left c₁) h2), fun a ha =>
      mul_right_comm f a y ▸ EquivariantPeriodMap.mul (hB a ha) h3⟩

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
