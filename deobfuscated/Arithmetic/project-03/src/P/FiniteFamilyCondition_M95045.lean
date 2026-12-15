module
public import P.FiniteFamilyCondition_M17961

@[expose] public section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

universe u

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma vertex_operator_zero (vertex : (ι → ℤ) → ι) :
    vertex_coefficient_transform vertex (0 : Finset ι → κ → polynomial_algebra_2 ι B) = 0 := by
  funext K l
  ext a
  simp [vertex_coefficient_transform]

private lemma support_exponent_bound {n : ℕ} {μ : κ → ℤ}
    {c : Finset ι → κ → polynomial_algebra_2 ι B} (hc : FixedSupportCoefficients n c) (hμ : weighted_coefficient_condition μ c)
    (htop : n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) (J : Finset ι) (l : κ)
    (a : ι → ℤ) (ha : a ∈ (c J l).coeff.support) : ∃ i, 0 ≤ a i := by
  by_cases blo_104 : ∃ i, i ∉ J
  · obtain ⟨i, hi⟩ := blo_104
    exact ⟨i, hc.supported_on_of_depends_on J l a ha i hi⟩
  push Not at blo_104
  have eva_108 : c J ≠ 0 := fun h => by simp [h] at ha
  have hn : n = Fintype.card ι := by
    rw [← hc.card_eq J eva_108, Finset.eq_univ_iff_forall.2 blo_104, Finset.card_univ]
  by_contra hneg
  push Not at hneg
  have hle : ∑ i, a i ≤ ∑ _i : ι, (-1 : ℤ) :=
    Finset.sum_le_sum fun i _ => by linarith [hneg i]
  have := htop hn l
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at hle
  linarith [hμ J l a ha]

theorem finite_family_condition_29 : finite_index_condition_62.{u} := by
  intro hcone hcc ι B κ _ _ _ _ n μ c hc hμ hδ htop
  obtain ⟨hb, h_mem_1078⟩ := hcc ι B κ (Classical.arbitrary ι) n μ c hc hμ
    (support_exponent_bound hc hμ htop)
  refine ⟨_, hb, h_mem_1078, ?_⟩
  have h := hcone ι B κ (selected_integer_index (Classical.arbitrary ι)) c
  rwa [hδ, vertex_operator_zero, add_zero] at h

end w_arith.AbelianHeights_1.curve_open_pair_data
