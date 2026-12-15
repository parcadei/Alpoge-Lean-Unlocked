module
public import P.HomogeneousVanishingPoint_M60411

public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial curve_open_pair_data

private lemma finset_endomorphism_singleton {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M]
    [Module B M] (y : C → Module.End B M) (a : C) : finset_endomorphism y {a} = y a := by
  simp [finset_endomorphism]

theorem polynomial_relation_condition_53 : polynomial_specialization_condition_119 := by
  intro R K C _ _ _ _ _ 𝔞 x m hx wed_100 G hG hne_106
  obtain ⟨N', b, -, hb⟩ := wed_100 0 (fun _ => Ideal.Quotient.mk 𝔞 G)
    (fun _ _ => ⟨⟨G, (mem_homogeneousSubmodule m G).2 hG⟩, rfl⟩) (by
      intro J blo_104
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 blo_104
      obtain ⟨n, hn⟩ := hx.ideal_membership_of_rename_span m G hG hne_106 a
      refine ⟨n, ?_⟩
      simp only [finset_operator_sum, finset_endomorphism_singleton, Finset.sum_singleton, Finset.filter_singleton,
        lt_self_iff_false, ite_false, Finset.card_empty, pow_zero, one_smul,
        LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]
      simpa [← map_pow, ← map_mul] using (Ideal.Quotient.eq_zero_iff_mem.2 hn))
  have h := hb ∅ rfl
  simp only [finset_endomorphism, finset_operator_sum, Finset.sum_empty] at h
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h

end w_arith.AbelianHeights_1.valuation_level_condition
