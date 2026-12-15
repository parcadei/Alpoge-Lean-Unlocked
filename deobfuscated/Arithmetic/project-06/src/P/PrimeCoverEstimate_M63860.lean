module
public import P.WeierstrassLevelStructure_M66912
public import P.FinitePlaceOrderMap_M61091

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
private theorem finite_places_above_finite (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    {w : HeightOneSpectrum (𝓞 L) | ∃ v ∈ S, prime_lies_over w v}.Finite := by
  have hsub : {w : HeightOneSpectrum (𝓞 L) | ∃ v ∈ S, prime_lies_over w v} ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum (𝓞 L) |
        w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L))} := by
    rintro w ⟨v, wed_100, hw⟩
    refine Set.mem_biUnion wed_100 ?_
    show w.asIdeal ∣ _
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    exact hw.ge
  exact (hS.biUnion fun v _ => Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot v.ne_bot)).subset hsub

theorem prime_cover_estimate [FiniteDimensional F L] (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (m : ℕ) (γ c : ℝ) (hγ : 0 ≤ γ) (good : Fin m → HeightOneSpectrum (𝓞 L) → Prop)
    (hcover : ∀ w v, v ∈ S → prime_lies_over w v → ∃ k, good k w)
    (h_loc_22908 : ∀ k, (∑ᶠ w : HeightOneSpectrum (𝓞 L), (if good k w ∧ ∃ v ∈ S, prime_lies_over w v
      then γ * prime_ideal_index_1 (F := F) w else 0) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ c) :
    γ * ((∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) ≤ m * c := by
  set G : Set (HeightOneSpectrum (𝓞 L)) := {w | ∃ v ∈ S, prime_lies_over w v} with h_loc_7129
  have hG : G.Finite := finite_places_above_finite (F := F) S hS
  set T := hG.toFinset with h_arg_14208
  have exists_weighted_homogeneous_monic_relation : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  set g : Fin m → HeightOneSpectrum (𝓞 L) → ℝ := fun k w =>
    (if good k w ∧ ∃ v ∈ S, prime_lies_over w v then γ * prime_ideal_index_1 (F := F) w else 0) *
      log (Ideal.absNorm w.asIdeal) with hg
  have h_loc_1514 : ∀ k, ∑ᶠ w, g k w = ∑ w ∈ T, g k w := by
    intro k
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [h_arg_14208, Set.Finite.coe_toFinset]
    by_contra hwG
    apply hw
    have hn : ¬ (good k w ∧ ∃ v ∈ S, prime_lies_over w v) := fun h => hwG h.2
    simp only [g]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), zero_mul]
  have hleft : ∑ᶠ (w : HeightOneSpectrum (𝓞 L)) (_ : ∃ v ∈ S, prime_lies_over w v),
      (prime_ideal_index_1 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
      ∑ w ∈ T, (prime_ideal_index_1 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal) :=
    finsum_mem_eq_finite_toFinset_sum _ hG
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w ∈ T, γ * ((prime_ideal_index_1 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal)) ≤
      ∑ k, g k w := by
    intro w hw
    obtain ⟨v, wed_100, hwv⟩ : w ∈ G := hG.mem_toFinset.mp hw
    obtain ⟨k, hk⟩ := hcover w v wed_100 hwv
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ g j w := by
      intro j _
      simp only [g]
      split_ifs
      · exact mul_nonneg (mul_nonneg hγ (Nat.cast_nonneg _)) (log_natCast_nonneg _)
      · simp
    calc γ * ((prime_ideal_index_1 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal)) = g k w := by
          simp only [g]
          rw [ite_eq_left_of_eq_true _ _ (eq_true (And.intro hk ⟨v, wed_100, hwv⟩))]
          ring
      _ ≤ ∑ j, g j w := Finset.single_le_sum hnn (Finset.mem_univ k)
  rw [← finsum_primes_over (L := L) S hS, hleft, ← mul_div_assoc, Finset.mul_sum]
  calc (∑ w ∈ T, γ * ((prime_ideal_index_1 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal))) /
        (finrank ℚ L : ℝ)
      ≤ (∑ w ∈ T, ∑ k, g k w) / (finrank ℚ L : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum exists_ad_nilpotent_eigenvector_of_row_pairings) exists_weighted_homogeneous_monic_relation
    _ = ∑ k, (∑ᶠ w, g k w) / (finrank ℚ L : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
        simp only [h_loc_1514]
    _ ≤ ∑ _k : Fin m, c := Finset.sum_le_sum fun k _ => h_loc_22908 k
    _ = m * c := by simp

end Corollaries_1
