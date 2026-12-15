import P.EquivariantRadialContraction_M86133
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open Module IntermediateFieldIndependence_2

namespace SubmoduleSequence

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

theorem divisor_space_zero (L : Bou_101) : galois_double_theta_translate k (0 : CartierDivisor k K) = Submodule.span k {(1 : K)} := by
  apply le_antisymm
  · intro f hf
    rw [L.algebraic_extension_condition_1 k K] at hf
    obtain ⟨c, rfl⟩ := L.field_algebra_condition_20 k K f fun P => by simpa using hf P
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa using constant_mem_zero_divisor_space (F := K) L.algebraic_extension_condition_1 L.field_algebra_condition (1 : k)

theorem finrank_zero_divisor_space (L : Bou_101) : finrank k (galois_double_theta_translate k (0 : CartierDivisor k K)) = 1 := by
  rw [divisor_space_zero L]
  exact finrank_span_singleton one_ne_zero

end SubmoduleSequence

open SubmoduleSequence in
theorem finite_submodule_condition_holds : prime_ideal_condition_of_finite_submodule := by
  intro L k K _ _ _ _ X w hg
  have hK : X.K.finrank_adjoin_le_card_of_galois_labels = 2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) - 2 := L.algebraic_extension_condition_2 k K X
  refine ⟨?_, ?_, ?_⟩
  · exact L.field_algebra_condition_18 k K _
  · rintro rfl
    have h := L.chart_compatibility k K X X.K
    rw [sub_self, finrank_zero_divisor_space L, hK] at h
    have h1 : finrank k (galois_double_theta_translate k X.K) = prime_matrix_condition_of_siegel_geometry k K := by omega
    unfold Frame.R
    have e : ((1 : ℕ) : ℤ) • X.K + 0 = X.K := by
      ext P
      simp
    rw [e]
    exact h1
  · intro hw
    have exists_weighted_homogeneous_monic_relation : ((w : ℤ) • X.K + 0).finrank_adjoin_le_card_of_galois_labels = w * (2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) - 2) := by
      rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, hK]
    have hlt : 2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) - 2 < ((w : ℤ) • X.K + 0).finrank_adjoin_le_card_of_galois_labels := by
      rw [exists_weighted_homogeneous_monic_relation]
      have hg' : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k K := by exact_mod_cast hg
      have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
      nlinarith
    have h := L.field_algebra_condition_16 k K _ hlt
    rw [exists_weighted_homogeneous_monic_relation] at h
    unfold Frame.R
    have e : ((dim (prime_matrix_condition_of_siegel_geometry k K) w : ℕ) : ℤ) = (2 * w - 1) * (prime_matrix_condition_of_siegel_geometry k K - 1) := by
      unfold dim
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * w), Nat.cast_sub (by omega : 1 ≤ prime_matrix_condition_of_siegel_geometry k K)]
      ring
    have : (finrank k (galois_double_theta_translate k ((w : ℤ) • X.K + 0)) : ℤ) = (dim (prime_matrix_condition_of_siegel_geometry k K) w : ℕ) := by
      rw [h, e]
      ring
    exact_mod_cast this

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds
