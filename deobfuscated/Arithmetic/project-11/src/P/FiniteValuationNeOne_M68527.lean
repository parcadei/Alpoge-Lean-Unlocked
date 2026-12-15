import P.LogResidueNorm_M68960
import P.EtaleSolution_M71087
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open NumberField Module

private lemma finsum_le_add_of_subset_union {α : Type*} {f : α → ℝ} (hf : 0 ≤ f) {s t u : Set α}
    (ht : t.Finite) (hu : u.Finite) (h : s ⊆ t ∪ u) :
    ∑ᶠ a ∈ s, f a ≤ ∑ᶠ a ∈ t, f a + ∑ᶠ a ∈ u, f a := by
  rw [finsum_mem_def, finsum_mem_def, finsum_mem_def,
    ← finsum_add_distrib (ht.subset Set.support_indicator_subset)
      (hu.subset Set.support_indicator_subset)]
  refine finsum_le_finsum (((ht.union hu).subset h).subset Set.support_indicator_subset)
    ((ht.union hu).subset ((Function.support_add _ _).trans
      (Set.union_subset_union Set.support_indicator_subset Set.support_indicator_subset)))
    fun a ↦ ?_
  rw [← Set.indicator_union_add_inter_apply]
  exact le_add_of_le_of_nonneg (Set.indicator_le_indicator_of_subset h hf a)
    (Set.indicator_nonneg (fun a _ ↦ hf a) a)

section Primes

open IsDedekindDomain HeightOneSpectrum FinitePlace Height Real

variable {F : Type} [Field F] [NumberField F]

private lemma finite_valuation_ne_one_2 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((Support.finite (𝓞 F) x).union (Support.finite (𝓞 F) x⁻¹)).subset fun v wed_100 ↦ ?_
  rcases wed_100.lt_or_gt with h | h
  · right
    rwa [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
  · exact Or.inl h

private lemma abs_norm_le_of_one_lt_norm {v : HeightOneSpectrum (𝓞 F)} {x : v.adicCompletion F}
    (h : 1 < ‖x‖) : (Ideal.absNorm v.asIdeal : ℝ) ≤ ‖x‖ := by
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply (absNorm_ne_zero v) (by aesop)]
  push_cast
  conv_lhs => rw [← zpow_one (v.asIdeal.absNorm : ℝ)]
  apply zpow_le_zpow_right₀ (mod_cast (one_lt_absNorm v).le)
  simpa [← Int.sub_one_lt_iff, sub_self, ← toAdd_one, Multiplicative.toAdd_lt,
    WithZero.lt_unzero_iff] using Valued.toNormedField.one_lt_norm_iff.1 h

private lemma sum_log_norm_le_log_height {y : F} (hy : y ≠ 0) :
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1},
      Real.log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ y := by
  have com_102 (v : HeightOneSpectrum (𝓞 F)) : Valued.v (embedding v y⁻¹) = v.valuation F y⁻¹ :=
    valuedAdicCompletion_eq_valuation' v _
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
    (finite_valuation_ne_one_2 hy).subset fun _ h ↦ ne_of_lt h
  have hT := finite_valuation_ne_one_2 (inv_ne_zero hy)
  calc _ ≤ ∑ᶠ v : HeightOneSpectrum (𝓞 F), log⁺ ‖embedding v y⁻¹‖ := by
        rw [finsum_mem_def]
        refine finsum_le_finsum (hS.subset Set.support_indicator_subset)
          (hT.subset fun v wed_100 ↦ mt (fun h ↦ ?_) wed_100) fun v ↦ ?_
        · change log⁺ ‖embedding v y⁻¹‖ = 0
          rw [Valued.toNormedField.norm_eq_one_iff.mpr ((com_102 v).trans h), Real.posLog_one]
        rw [Set.indicator_apply]
        split_ifs with wed_100
        · have h1 : 1 < ‖embedding v y⁻¹‖ := by
            rw [Valued.toNormedField.one_lt_norm_iff, com_102, map_inv₀,
              one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy))]
            exact wed_100
          exact (Real.log_le_log (mod_cast (one_lt_absNorm v).trans' zero_lt_one)
            (abs_norm_le_of_one_lt_norm h1)).trans (le_max_right _ _)
        · exact Real.posLog_nonneg
    _ = ∑ᶠ w : FinitePlace F, log⁺ (w y⁻¹) :=
      finsum_comp_equiv (f := fun w : FinitePlace F ↦ log⁺ (w y⁻¹)) equivHeightOneSpectrum.symm
    _ ≤ logHeight₁ y⁻¹ := by
        rw [NumberField.logHeight₁_eq]
        exact le_add_of_nonneg_left
          (Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)
    _ = logHeight₁ y := logHeight₁_inv y

private lemma exceptional_places_subset_union {X : F} (h_loc_10496 : 1 + X ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) |
        v.valuation F (field_transform X) ≠ 1 ∨ v.valuation F (field_transform X - 1) ≠ 1} ⊆
      {v | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1} ∪
        {v | v.valuation F (2 * (1 + X)) < 1} := by
  intro v wed_100
  by_contra! h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, ne_eq, not_not] at h
  obtain ⟨⟨hX, hX1⟩, h2⟩ := h
  have h_le_4976 : v.valuation F 2 ≤ 1 := by
    simpa [one_add_one_eq_two] using (v.valuation F).map_add (1 : F) 1
  have h_le_5683 : v.valuation F (1 + X) ≤ 1 := by simpa [hX] using (v.valuation F).map_add 1 X
  rw [map_mul] at h2
  have e2 : v.valuation F 2 = 1 := le_antisymm h_le_4976 (h2.trans (mul_le_of_le_one_right' h_le_5683))
  have h_loc_6207 : v.valuation F (1 + X) = 1 := le_antisymm h_le_5683 (by simpa [e2] using h2)
  have hψ : field_transform X = 2 * 2 * X / (1 + X) ^ 2 := by unfold field_transform; norm_num
  have h_loc_9372 : field_transform X - 1 = -(X - 1) ^ 2 / (1 + X) ^ 2 := by unfold field_transform; field_simp; ring
  rcases wed_100 with wed_100 | wed_100 <;> apply wed_100
  · rw [hψ, map_div₀, map_mul, map_mul, map_pow, e2, hX, h_loc_6207]
    simp
  · rw [h_loc_9372, map_div₀, Valuation.map_neg, map_pow, map_pow, hX1, h_loc_6207]
    simp

end Primes

theorem field_transform_radical_le {F : Type} [Field F] [NumberField F] (X : F) (h_loc_24386 : X ≠ 0) (hX1 : X ≠ 1)
    (h_loc_310 : X ≠ -1) : AbcStatement_1.logarithmicRadical_1 (field_transform X) ≤ AbcStatement_1.logarithmicRadical_1 X + AbcStatement_1.ht X + 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h_loc_10496 : 1 + X ≠ 0 := fun h ↦ h_loc_310 (by linear_combination h)
  have h_le_511 : (2 : F) * (1 + X) ≠ 0 := mul_ne_zero two_ne_zero h_loc_10496
  have hS : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) |
      v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1}.Finite :=
    (finite_valuation_ne_one_2 h_loc_24386).union (finite_valuation_ne_one_2 (sub_ne_zero.mpr hX1))
  have hT : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) |
      v.valuation F (2 * (1 + X)) < 1}.Finite :=
    (finite_valuation_ne_one_2 h_le_511).subset fun _ h ↦ ne_of_lt h
  have h_loc_19600 : Height.logHeight₁ (2 * (1 + X)) ≤ Height.logHeight₁ X + 2 * finrank ℚ F := by
    have h2 := Height.logHeight₁_add_le (1 : F) 1
    have h1 := Height.logHeight₁_add_le (1 : F) X
    rw [one_add_one_eq_two] at h2
    simp only [Height.logHeight₁_one, totalWeight_eq_finrank] at h2 h1
    have exh_100 : finrank ℚ F * Real.log 2 ≤ finrank ℚ F :=
      mul_le_of_le_one_right hd.le (Real.log_two_lt_d9.trans (by norm_num)).le
    linarith [Height.logHeight₁_mul_le (2 : F) (1 + X)]
  unfold AbcStatement_1.logarithmicRadical_1 AbcStatement_1.ht
  rw [← add_div, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd, add_assoc]
  exact (finsum_le_add_of_subset_union (fun _ ↦ Real.log_natCast_nonneg _) hS hT
    (exceptional_places_subset_union h_loc_10496)).trans
      (add_le_add le_rfl ((sum_log_norm_le_log_height h_le_511).trans h_loc_19600))

end ExplicitBounds_1.NumberFieldIdeals_2
