module
public import P.ProjectiveEndomorphismLowerBound_M77287

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField IsDedekindDomain Module Real WithZeroMulInt Height

variable {F : Type} [Field F] [NumberField F]

private lemma log_norm_le_pos_log {v : HeightOneSpectrum (𝓞 F)} {z : F}
    (h : 1 < v.valuation F z) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ log⁺ (FinitePlace.mk v z) := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have h0 : v.valuation F z ≠ 0 := (zero_lt_one.trans h).ne'
  have com_102 : FinitePlace.mk v z =
      ((Ideal.absNorm v.asIdeal : NNReal) ^ (WithZero.unzero h0).toAdd : NNReal) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', toNNReal_neg_apply _ h0]
  have val_151 : 1 < (Ideal.absNorm v.asIdeal : NNReal) ^ (WithZero.unzero h0).toAdd := by
    have := toNNReal_strictMono hN h
    rwa [map_one, toNNReal_neg_apply _ h0] at this
  have hk : 1 ≤ (WithZero.unzero h0).toAdd := (one_lt_zpow_iff_right₀ hN).1 val_151
  have hle : (Ideal.absNorm v.asIdeal : NNReal) ≤
      (Ideal.absNorm v.asIdeal : NNReal) ^ (WithZero.unzero h0).toAdd := by
    simpa using zpow_le_zpow_right₀ hN.le hk
  have hle' : (Ideal.absNorm v.asIdeal : ℝ) ≤ FinitePlace.mk v z := by
    rw [com_102]; exact_mod_cast hle
  have hpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
    have : (1 : ℝ) < Ideal.absNorm v.asIdeal := by exact_mod_cast hN
    linarith
  exact (log_le_log hpos hle').trans (le_max_right _ _)

private lemma sum_finite_pos_log_le_height_3 (z : F) :
    ∑ᶠ w : FinitePlace F, log⁺ (w z) ≤ logHeight₁ z := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v z) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  linarith

private lemma sum_finite_pos_log_le_height {z : F} (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, log⁺ (FinitePlace.mk v z) ≤ logHeight₁ z := by
  classical
  refine le_trans ?_ (sum_finite_pos_log_le_height_3 z)
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  have hsupp : (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      log⁺ (FinitePlace.equivHeightOneSpectrum.symm v z)) ⊆
        ↑(S ∪ (HeightOneSpectrum.Support.finite (𝓞 F) z).toFinset) := by
    intro v wed_100
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    by_contra h_loc_12225
    apply wed_100
    have hle : v.valuation F z ≤ 1 := not_lt.1 h_loc_12225
    have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal :=
      NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
    have h1 : toNNReal hN.ne_zero (v.valuation F z) ≤ 1 := (toNNReal_le_one_iff hN).2 hle
    rw [posLog_eq_zero_iff]
    change |FinitePlace.mk v z| ≤ 1
    rw [FinitePlace.mk_apply, abs_norm, FinitePlace.norm_embedding']
    exact_mod_cast h1
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ ↦ posLog_nonneg)

private noncomputable def prime_support_1 (z : F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  ((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).toFinset

private lemma mem_exceptional_primes {z : F} {v : HeightOneSpectrum (𝓞 F)} (hz : z ≠ 0)
    (wed_100 : v.valuation F z ≠ 1) : v ∈ prime_support_1 z := by
  simp only [prime_support_1, Set.Finite.mem_toFinset, Set.mem_union]
  rcases wed_100.lt_or_gt with h | h
  · right
    change 1 < v.valuation F z⁻¹
    rw [map_inv₀]
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hz) |>.2 h
  · left
    exact h

private lemma sum_log_norm_le (z : F) :
    ∑ v ∈ prime_support_1 z, log (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * logHeight₁ z := by
  have hloc : ∀ v ∈ prime_support_1 z, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      log⁺ (FinitePlace.mk v z) + log⁺ (FinitePlace.mk v z⁻¹) := by
    intro v wed_100
    simp only [prime_support_1, Set.Finite.mem_toFinset, Set.mem_union] at wed_100
    rcases wed_100 with h | h
    · exact (log_norm_le_pos_log h).trans (le_add_of_nonneg_right posLog_nonneg)
    · exact (log_norm_le_pos_log h).trans (le_add_of_nonneg_left posLog_nonneg)
  calc ∑ v ∈ prime_support_1 z, log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ ∑ v ∈ prime_support_1 z, (log⁺ (FinitePlace.mk v z) + log⁺ (FinitePlace.mk v z⁻¹)) :=
        Finset.sum_le_sum hloc
    _ = ∑ v ∈ prime_support_1 z, log⁺ (FinitePlace.mk v z) +
          ∑ v ∈ prime_support_1 z, log⁺ (FinitePlace.mk v z⁻¹) := Finset.sum_add_distrib
    _ ≤ logHeight₁ z + logHeight₁ z⁻¹ :=
        add_le_add (sum_finite_pos_log_le_height _) (sum_finite_pos_log_le_height _)
    _ = 2 * logHeight₁ z := by rw [logHeight₁_inv]; ring

private lemma sum_bi_union_le {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
    linarith

theorem height_one_place_estimate : global_order_condition := by
  intro F _ _ s x hs _ _ hcover
  classical
  have exh_100 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := by
    intro v
    apply log_nonneg
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have hsub : (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      ∑ᶠ (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        log (Ideal.absNorm v.asIdeal : ℝ)) ⊆ ↑(s.biUnion prime_support_1) := by
    intro v wed_100
    by_contra hvU
    apply wed_100
    have hP : ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := by
      intro hP
      obtain ⟨z, hz, h_loc_12225⟩ := hcover v hP
      exact hvU (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨z, hz, mem_exceptional_primes (hs z hz) h_loc_12225⟩))
    beta_reduce
    rw [finsum_eq_if]
    exact ite_eq_right_iff.2 fun h ↦ absurd h hP
  have h1 : (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1), log (Ideal.absNorm v.asIdeal : ℝ))
        ≤ ∑ v ∈ s.biUnion prime_support_1, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [finsum_eq_sum_of_support_subset _ hsub]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    · exact le_rfl
    · exact exh_100 v
  have h2 := sum_bi_union_le s prime_support_1 exh_100
  have h3 : ∑ z ∈ s, ∑ v ∈ prime_support_1 z, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ z ∈ s, 2 * logHeight₁ z := Finset.sum_le_sum fun z _ ↦ sum_log_norm_le z
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have h_loc_19600 : ∑ z ∈ s, ht z = (∑ z ∈ s, logHeight₁ z) / finrank ℚ F := by
    simp only [ht, Finset.sum_div]
  rw [logarithmicRadical_1, h_loc_19600, div_le_iff₀ hd, mul_assoc, div_mul_cancel₀ _ hd.ne', Finset.mul_sum]
  exact h1.trans (h2.trans h3)

end Corollaries_1
