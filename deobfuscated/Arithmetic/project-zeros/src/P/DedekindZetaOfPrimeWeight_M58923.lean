module

public import P.ExistsFiniteGaloisExtensionContaining_M15433
public import P.IntermediateFieldAnalyticCondition_M18855

@[expose] public section

namespace com_125

open NumberField

theorem dedekind_zeta_of_prime_weight
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      shift_density_condition (galois_prime_weight L) (exceptional_primes L) δ) :
    dedekind_zeta_condition_1 := by
  intro K _ _
  obtain ⟨L, _, _, _, K', ⟨e⟩⟩ := exists_finite_galois_extension_containing_1 K
  have hK' := intermediate_field_analytic_condition_2 L K' (h L)
  unfold number_field_strip_condition at hK' ⊢
  rwa [dedekind_zeta_ring_equiv e]

end com_125
