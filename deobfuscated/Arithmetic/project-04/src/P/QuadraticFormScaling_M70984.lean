module
public import P.NumberFieldValuationHypothesis_M79652

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open NumberField Module

namespace local_degree_condition_2

private def place_norm {k : Type} [Field k] [NumberField k] : Place_1 k → ℕ
  | .inl _ => 1
  | .inr v => Ideal.absNorm v.maximalIdeal.asIdeal

private lemma place_norm_pos {k : Type} [Field k] [NumberField k] (v : Place_1 k) : 0 < place_norm v := by
  cases v with
  | inl _ => exact one_pos
  | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)

private lemma max_inv_ne_one {a : ℝ} (ha : a < 1) : max a a⁻¹ ≠ 1 := by
  rcases le_or_gt a 0 with h | h
  · exact ne_of_lt (max_lt (by linarith) (by linarith [inv_nonpos.mpr h]))
  · exact ne_of_gt (lt_max_of_lt_right ((one_lt_inv₀ h).mpr ha))

private lemma finite_place_nat_cast_le_one_4 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 F) F) n]
  exact FinitePlace.norm_le_one F _ _

private lemma quadratic_form_scaling {k : Type} [Field k] [NumberField k] (S : Finset (Place_1 k)) (v : FinitePlace k)
    (wed_100 : (.inr v : Place_1 k) ∈ S) : Place_1.norm (.inr v) ((∏ u ∈ S, place_norm u : ℕ) : k) < 1 := by
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem place_norm wed_100
  change v _ < 1
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
    Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

private lemma not_prime_extension_inr_inl {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : FinitePlace F) (v : InfinitePlace k) : ¬ Place_1.height_one_prime_extension_condition (.inr w) (.inl v) := by
  intro h
  have wed_100 : Place_1.norm (.inl v) ((2 : ℕ) : k)⁻¹ < 1 := by
    change v _ ^ v.mult < 1
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact pow_lt_one₀ (by positivity) (by norm_num) InfinitePlace.mult_ne_zero
  have hw := (h _).mpr wed_100
  change w _ < 1 at hw
  rw [map_inv₀, map_natCast, map_inv₀] at hw
  have h2 : 0 < w ((2 : ℕ) : F) := FinitePlace.pos_iff.mpr (by norm_num)
  have := finite_place_nat_cast_le_one_4 w 2
  rw [inv_lt_one₀ h2] at hw
  linarith

end local_degree_condition_2

open local_degree_condition_2 in
theorem local_degree : local_degree_condition_2 := by
  classical
  intro hL k _ _ S
  let R : ℕ+ := ⟨∏ v ∈ S, place_norm v, Finset.prod_pos fun v _ => place_norm_pos v⟩
  refine ⟨2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ), fun F _ _ _ T hT => ?_⟩
  obtain ⟨-, noe_100, hfin, hsum, -⟩ := hL F
  have house_nonneg_1 : ∀ w : Place_1 F, 0 ≤ Real.log (w.bound R) := fun w => Real.log_nonneg (noe_100 w R R).1
  have h_loc_5629 : ∀ w ∈ T, w.log_residue_norm ≤ Real.log (w.bound R) := by
    intro w hw
    cases w with
    | inl w => exact house_nonneg_1 _
    | inr w =>
      refine (noe_100 _ R R).2.2.2 ?_
      obtain ⟨v, h_mem_1658, wed_100⟩ := hT _ hw
      cases v with
      | inl v => exact absurd wed_100 (not_prime_extension_inr_inl w v)
      | inr v =>
        have hlt := (wed_100 _).mpr (quadratic_form_scaling S v h_mem_1658)
        rw [map_natCast] at hlt
        exact max_inv_ne_one hlt
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  have hsupp : (fun w : Place_1 F => Real.log (w.bound R)).support ⊆ ↑((hfin _ hR).1.toFinset ∪ T) := by
    intro w hw
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ?_))
    intro h1
    apply hw
    simp [Place_1.bound, h1]
  calc ∑ w ∈ T, w.log_residue_norm ≤ ∑ w ∈ T, Real.log (w.bound R) := Finset.sum_le_sum h_loc_5629
    _ ≤ ∑ w ∈ (hfin _ hR).1.toFinset ∪ T, Real.log (w.bound R) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ => house_nonneg_1 w
    _ = ∑ᶠ w : Place_1 F, Real.log (w.bound R) := (finsum_eq_sum_of_support_subset _ hsupp).symm
    _ = 2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ) * finrank k F := by
        rw [hsum, ← Module.finrank_mul_finrank ℚ k F]
        push_cast
        ring

end w_arith.MonotoneChainCompleteness
