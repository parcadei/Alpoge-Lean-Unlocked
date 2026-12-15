import P.AnalyticOrderUnique_M98278

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem intermediate_field_differential_condition_3 : intermediate_differential_of_field_hypotheses := by
  intro admissible_polynomial_family_estimate dl exists_integral_commutator_expansion A γ k d φ f u hA hk ⟨hφ, hf, he, hD⟩
  obtain ⟨B, γ', -, i, hγ, hn, hiff⟩ := (admissible_polynomial_family_estimate.2 A γ hA).2.2.2
  obtain ⟨D', η, hD', hd', hη, hmul, -, hmem⟩ := dl.exists_monic_pair_decomposition hA hγ i hk hφ hf (specialization_monic _) hD
  have hnormal : IsIntegrallyClosed A → u.RelatedMatrixImages := fun h β =>
    let ⟨hb, hm, _⟩ := exists_integral_commutator_expansion A γ k d φ f u _ β hA hk hφ hf he h hD
    ⟨_, hb, hm⟩
  have hunit : IsUnit η → IsIntegrallyClosed A := fun h => hiff.2 (le_antisymm (fun y hy => by
    simpa only [hη.eq_one_of_isUnit h, map_one, one_mul] using hmem y hy) i)
  refine ⟨⟨fun h => hunit ?_, hnormal⟩, fun h => ⟨hnormal (hunit (h.squarefree η ⟨D', by rw [hmul]; ring⟩)), h⟩,
    fun h hc => ⟨hnormal h, ?_⟩⟩
  · by_contra hu
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root η fun e => hu (isUnit_iff_degree_eq_zero.2 e)
    obtain ⟨n, h₂, h₃⟩ := h β
    obtain ⟨hb, hm, -⟩ := exists_integral_commutator_expansion B γ' k d _ _ u D' β hγ hk hφ hf (relation_inclusion_eq_zero i he) hn hd'
    have eva_108 : D' * (η * η) ≠ 0 := (hD'.mul (hη.mul hη)).ne_zero
    rw [hmul, pow_two, rootMultiplicity_mul eva_108, rootMultiplicity_mul (right_ne_zero_of_mul eva_108),
      analytic_order_unique h₂ hb] at h₃
    have := (rootMultiplicity_pos hη.ne_zero).2 hβ
    omega
  · classical
    refine (nodup_roots_iff_of_splits (specialization_monic _).ne_zero (IsAlgClosed.splits _)).1
      (Multiset.nodup_iff_count_le_one.2 fun β => ?_)
    obtain ⟨-, hm, -⟩ := exists_integral_commutator_expansion A γ k d φ f u _ β hA hk hφ hf he h hD
    have := hc β
    rw [count_roots]
    omega

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
