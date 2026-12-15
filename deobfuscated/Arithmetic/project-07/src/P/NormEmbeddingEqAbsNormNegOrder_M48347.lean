module
public import P.WeierstrassLevelStructure_M66912

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

private theorem norm_embedding_eq_abs_norm_neg_order (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-finite_place_order v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [finite_place_order, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem finite_order_support_1 (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | finite_place_order v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finite_place_order]
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage
    FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v wed_100 => ?_
  change ‖FinitePlace.embedding v x‖ ≠ 1
  rw [norm_embedding_eq_abs_norm_neg_order v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
    (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
  exact wed_100

private theorem bad_places_subset (j : F) :
    {v : HeightOneSpectrum (𝓞 F) | local_invariant_condition_1 v j} ⊆
      {v | finite_place_order v j ≠ 0} ∪ {v | finite_place_order v (j - 1728) ≠ 0} := by
  rintro v (h | h | h)
  · exact Or.inl (ne_of_lt h)
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)
theorem finite_exceptional_primes (M p : ℕ) (j : F) : (exceptional_finite_places M p j).Finite := by
  refine ((finite_order_support_1 j).union (finite_order_support_1 (j - 1728))).subset ?_
  rintro v ⟨-, h | h | h⟩
  · exact Or.inl (ne_of_lt (neg_pos.mp h.1))
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)

theorem exceptional_height_eq_normalized_sum (M p : ℕ) (j : F) :
    weierstrass_height_bound_1 M p j = (∑ᶠ v ∈ exceptional_finite_places M p j, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

theorem finite_pair_exceptional_primes (M p : ℕ) (j₁ j₂ : F) : (exceptional_places_1 M p j₁ j₂).Finite := by
  refine (((finite_order_support_1 j₁).union (finite_order_support_1 (j₁ - 1728))).union
    ((finite_order_support_1 j₂).union (finite_order_support_1 (j₂ - 1728)))).subset ?_
  rintro v ⟨-, -, -, h | h⟩
  · exact Or.inl (bad_places_subset j₁ h)
  · exact Or.inr (bad_places_subset j₂ h)

theorem pair_height_eq_normalized_sum (M p : ℕ) (j₁ j₂ : F) :
    j_pair_height_bound M p j₁ j₂ =
      (∑ᶠ v ∈ exceptional_places_1 M p j₁ j₂, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

end Corollaries_1
