import P.IterateGrowthBounds_M33989

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuationIndices.W
open Set UniformPoints_1.W

section base
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem integral_mem_valuation_subring_1 (O : ValuationSubring K) (o : ValuedFieldExtensions_6.Over k O) {x : K} (h : IsIntegral k x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap k K).codRestrict O o) (RingHom.id K) rfl)
  exact y.2

theorem valuation_eq_one_of_algebraic [Algebra.IsAlgebraic k K] (O : ValuationSubring K) (o : ValuedFieldExtensions_6.Over k O) {x : K} (z : x ≠ 0) :
    O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, integral_mem_valuation_subring_1 O o (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩).1
    (.of_mul_eq_one ⟨_, integral_mem_valuation_subring_1 O o (Algebra.IsAlgebraic.isAlgebraic x⁻¹).isIntegral⟩ (Subtype.ext (mul_inv_cancel₀ z)))

theorem algebraic_of_empty_transcendence_basis {z : Fin 0 → K} (tb : IsTranscendenceBasis k z) : Algebra.IsAlgebraic k K := by
  first
  | exact tb.isEmpty_iff_isAlgebraic.1 inferInstance
  | exact tb.h_arg_6282.2 inferInstance
  | exact ⟨fun x => by
      by_contra hx
      have i : AlgebraicIndependent k ((↑) : ({x} : Set K) → K) := algebraicIndependent_unique_type_iff.2 (by simpa using hx)
      have := tb.2 {x} i (by simp)
      simp at this⟩

theorem one_le_local_height {ι : Type} [Fintype ι] (z : ι → K) (O : ValuationSubring K) : 1 ≤ UniformBounds_1.ht z O := by
  unfold UniformBounds_1.ht
  exact le_max_left _ _

theorem auxiliary_matrix_minor_mono {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {x : κ → K} {c c' : ℕ} (h : auxiliary_matrix_minor k z c x) (e : c ≤ c') :
    auxiliary_matrix_minor k z c' x := by
  unfold auxiliary_matrix_minor at h ⊢
  obtain ⟨φ, base_change_morphism, hφ⟩ := h
  exact ⟨φ, base_change_morphism, fun O o => (hφ O o).trans (by
    first
    | exact pow_le_pow_right' (one_le_local_height z O) e
    | exact pow_le_pow_right_of_le_one' (one_le_local_height z O) e
    | exact (pow_le_pow_iff_right_of_lt_one₀ (one_le_local_height z O) e))⟩
end base

theorem dependent_over_set_mono_1 {n s B B' : ℕ} (h : is_dependent_over_set n s B) (e : B ≤ B') : is_dependent_over_set n s B' := by
  unfold is_dependent_over_set UniformBounds_1.lie_valuation_induction at h ⊢
  intro k K _ _ _ _ z θ T d
  obtain ⟨Ξ, c, m, v⟩ := h k K z θ T d
  exact ⟨Ξ, c.trans e, fun ξ hξ => auxiliary_matrix_minor_mono (m ξ hξ) e, v⟩

theorem dependent_of_card_lt_dimension {n s B : ℕ} (e : s < n) : is_dependent_over_set n s B := by
  unfold is_dependent_over_set UniformBounds_1.lie_valuation_induction
  intro k K _ _ _ _ z θ T d
  obtain ⟨hn, -⟩ := d
  omega

theorem dependent_over_set_zero {s B : ℕ} (b : 1 ≤ B) : is_dependent_over_set 0 s B := by
  unfold is_dependent_over_set UniformBounds_1.lie_valuation_induction
  intro k K _ _ _ _ z θ T d
  obtain ⟨-, tb, top, -, -, adjoint_relation_of_local_coordinates, -⟩ := d
  haveI := algebraic_of_empty_transcendence_basis tb
  refine ⟨{1}, by rw [Finset.card_singleton]; exact b, fun ξ hξ => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hξ
    subst hξ
    unfold auxiliary_matrix_minor
    refine ⟨1, one_ne_zero, fun O o => ?_⟩
    have h1 : UniformBounds_1.ht ![(1 : K)] O ≤ 1 := by
      unfold UniformBounds_1.ht ValuedFieldExtensions_6.sup_coordinate_valuation
      exact max_le le_rfl (Finset.sup_le fun i _ => by fin_cases i; simp)
    rw [map_one, one_mul]
    refine h1.trans ?_
    first
    | exact one_le_pow_of_one_le' (one_le_local_height z O) B
    | exact one_le_pow' (one_le_local_height z O)
    | exact (pow_zero (UniformBounds_1.ht z O)).symm.trans_le (pow_le_pow_right' (one_le_local_height z O) (Nat.zero_le B))
  · intro O o
    have fg : (⊤ : IntermediateField k K).FG := by
      unfold IntermediateField.FG
      refine ⟨{θ}, ?_⟩
      rw [Finset.coe_singleton, ← top]
      simp
    refine ⟨{1}, 1, z, subset_rfl, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact O.one_mem, ?_⟩
    refine ⟨⟨Finset.mem_singleton_self 1, one_ne_zero, fun i => i.elim0⟩, fun O' o' _ _ τ hτ => ?_,
      ⟨fun i => i.elim0, ⟨fg, tb, fun a => a.elim0⟩, fun i => i.elim0⟩⟩
    rcases hτ with hτ | ⟨i, -⟩
    · exact valuation_eq_one_of_algebraic O' o' fun h0 => adjoint_relation_of_local_coordinates (by subst h0; exact Finset.mem_coe.1 hτ)
    · exact i.elim0

theorem dependence_of_adic_fiber_lifting (exists_theta_approximation : successor_growth_step) : ∀ n s, is_dependent_over_set n s (AdicFiberLiftingHypotheses 6 (5 * n + 1) s) := by
  intro n
  induction n with
  | zero => intro s; exact dependent_over_set_zero (has_normalized_inverse_data.exists_exponential_counting_parameters (k := 6) (j := 0) (x := s) (a := 1))
  | succ n ih =>
    intro s
    refine dependent_over_set_mono_1 (exists_theta_approximation n s _ (ih _)) ?_
    have hf : has_normalized_inverse_data 6 3 s ((s + 2) ^ (s + 2) ^ 9) := .pow (.resolution_step_of_smooth .measure_singleton_eq_zero) (.pow (.resolution_step_of_smooth .measure_singleton_eq_zero) .exists_exponential_counting_parameters)
    have hE : has_normalized_inverse_data 6 (5 * n + 1 + 3) s (AdicFiberLiftingHypotheses 6 (5 * n + 1) ((s + 2) ^ (s + 2) ^ 9)) := has_normalized_inverse_data.cont_diff_at_complex_linear_apply le_rfl hf
    have hs := has_normalized_inverse_data.add hE (hf.mono (by omega))
    exact (pow_two _).trans_le ((has_normalized_inverse_data.mul hs hs).mono (by omega))

end UniformPoints_1.ValuationIndices.W
