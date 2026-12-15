module
public import P.ReindexCoordinateFamily_M63944
public import P.ExistsUniformDifferentialPointBound_M52908

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.AdelicVolumes
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem small_range_sequence_comparison {w : FlatUltrafilterModel L} {rational_scale_1 : RationalUltrascale} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ]
    {translation_domain_condition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.UltrascaleGrowthEstimates rational_scale_1 σ κ translation_domain_condition β c) {N₁ N₂ : κ → ℕ} (h₁ : U.SmallRangeSequence N₁)
    (h₂ : U.SmallRangeSequence N₂) {X₁ : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N₁ α)} {X₂ : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N₂ α)} (hN : N₁ = N₂)
    (hX : HEq X₁ X₂) : U.small_range_observable N₁ h₁ X₁ = U.small_range_observable N₂ h₂ X₂ := by
  subst hN
  cases hX
  rfl

theorem conjugate_integer_family_cast (w : FlatUltrafilterModel L) {n n' : ℕ} (e : n = n') (X : characteristic_locus → mem_of_coordinate_extension w.D n)
    (h : (characteristic_locus → mem_of_coordinate_extension w.D n) = (characteristic_locus → mem_of_coordinate_extension w.D n')) : w.conjugate_integer_family 1 (cast h X) = w.conjugate_integer_family 1 X := by
  subst e
  rfl

theorem selected_exponent_of_mem {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∈ S) :
    selected_exponent S N N' α = N' α := by
  simp [selected_exponent, h]

theorem selected_exponent_of_not_mem {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∉ S) :
    selected_exponent S N N' α = N α := by
  simp [selected_exponent, h]

theorem combine_coordinates_of_mem (w : FlatUltrafilterModel L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (Y' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N' α)) {α : κ} (h : α ∈ S) :
    HEq (select_coordinate_families_on_finset w S Y Y' α) (Y' α) := by
  unfold select_coordinate_families_on_finset
  split
  · exact cast_heq _ _
  · contradiction

theorem combine_coordinates_of_not_mem (w : FlatUltrafilterModel L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (Y' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N' α)) {α : κ} (h : α ∉ S) :
    HEq (select_coordinate_families_on_finset w S Y Y' α) (Y α) := by
  unfold select_coordinate_families_on_finset
  split
  · contradiction
  · exact cast_heq _ _

theorem conjugate_combine_of_mem (w : FlatUltrafilterModel L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (Y' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N' α)) {α : κ} (h : α ∈ S) :
    w.conjugate_integer_family 1 (select_coordinate_families_on_finset w S Y Y' α) = w.conjugate_integer_family 1 (Y' α) := by
  unfold select_coordinate_families_on_finset
  split
  · exact conjugate_integer_family_cast w (selected_exponent_of_mem h).symm _ _
  · contradiction

theorem conjugate_combine_of_not_mem (w : FlatUltrafilterModel L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (Y' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N' α)) {α : κ} (h : α ∉ S) :
    w.conjugate_integer_family 1 (select_coordinate_families_on_finset w S Y Y' α) = w.conjugate_integer_family 1 (Y α) := by
  unfold select_coordinate_families_on_finset
  split
  · contradiction
  · exact conjugate_integer_family_cast w (selected_exponent_of_not_mem h).symm _ _

theorem exists_ultrascale_ball_threshold (hH : galois_field_measure_condition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : ∀ α, K.finite_scale_condition (N α)) (hN' : ∀ α, K.finite_scale_condition (N' α))
      (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (Y' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N' α)) (polynomial_family_relation : κ → ℕ) [∀ α, NeZero (polynomial_family_relation α)]
      (Z : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (polynomial_family_relation α)), (∀ α, K.finite_scale_condition (polynomial_family_relation α)) → (∀ α, polynomial_family_relation α * K.Γ ≤ 2 * N α) →
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S → siegel_uniformization_1 (fun o => ((fun α => select_coordinate_families_on_finset w S Y Y' α o), Z α₀ o))) →
      (∀ S : Finset κ, siegel_uniformization_1 (fun o α => select_coordinate_families_on_finset w S Y Y' α o)) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      (∀ α, thi_100 (fun o => w.conjugate_integer_family 1 (Y' α) o ≠ w.conjugate_integer_family 1 (Y α) o + m * w.conjugate_integer_family 1 (Z α) o) ≤ sc.τ / 4) →
      dist (w.map_105 p (K.U.small_range_observable N' (K.small_range_sequence_of_bounds hN') Y')) (w.map_105 p (K.U.small_range_observable N (K.small_range_sequence_of_bounds hN) Y)) ≤
        Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
  obtain ⟨c₂, hc₂⟩ := exists_ultrascale_ball_threshold_2 hH
  refine ⟨c₂, fun c hc cF w sc g measure_eq_2 σ p κ _ _ K N N' _ _ hN hN' Y Y' polynomial_family_relation _ Z h_le_7113 h_loc_20193 dedekind_valuation double_le_scaled_pow m hm h_le_3312 hY => ?_⟩
  have hS : ∀ (S : Finset κ) (α : κ), K.finite_scale_condition (selected_exponent S N N' α) := fun S α => by
    unfold selected_exponent
    split_ifs
    exacts [hN' α, hN α]
  have key : ∀ S : Finset κ,
      dist (w.map_105 p (K.U.small_range_observable (selected_exponent S N N') (K.small_range_sequence_of_bounds (hS S)) (select_coordinate_families_on_finset w S Y Y')))
        (w.map_105 p (K.U.small_range_observable N (K.small_range_sequence_of_bounds hN) Y)) ≤ S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · rw [small_range_sequence_comparison K.U (K.small_range_sequence_of_bounds (hS ∅)) (K.small_range_sequence_of_bounds hN)
        (funext fun α => selected_exponent_of_not_mem (Finset.notMem_empty α))
        (Function.hfunext rfl fun α α' h => by
          cases h
          exact combine_coordinates_of_not_mem w Y Y' (Finset.notMem_empty α))]
      simp
    · intro a S ha ih
      have exists_square_parameter_configuration := hc₂ c hc cF w sc g measure_eq_2 σ p κ K a (selected_exponent S N N') (selected_exponent (insert a S) N N')
        (K.small_range_sequence_of_bounds (hS S)) (K.small_range_sequence_of_bounds (hS _)) (hS S) (hS _)
        (fun α hα => by simp [selected_exponent, hα]) (select_coordinate_families_on_finset w S Y Y') (select_coordinate_families_on_finset w (insert a S) Y Y')
        (fun α hα => by
          by_cases h_loc_1049 : α ∈ S
          · exact (combine_coordinates_of_mem w Y Y' (Finset.mem_insert_of_mem h_loc_1049)).trans
              (combine_coordinates_of_mem w Y Y' h_loc_1049).symm
          · exact (combine_coordinates_of_not_mem w Y Y' (by simp [hα, h_loc_1049])).trans
              (combine_coordinates_of_not_mem w Y Y' h_loc_1049).symm)
        (polynomial_family_relation a) (Z a) (h_le_7113 a) (by rw [selected_exponent_of_not_mem ha]; exact h_loc_20193 a) (dedekind_valuation S a ha) (double_le_scaled_pow _) m hm h_le_3312
        (by
          rw [conjugate_combine_of_mem w Y Y' (Finset.mem_insert_self a S), conjugate_combine_of_not_mem w Y Y' ha]
          exact hY a)
      calc _ ≤ _ := dist_triangle _ (w.map_105 p (K.U.small_range_observable (selected_exponent S N N') (K.small_range_sequence_of_bounds (hS S))
              (select_coordinate_families_on_finset w S Y Y'))) _
        _ ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) + S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := add_le_add exists_square_parameter_configuration ih
        _ = (insert a S).card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring
  have h := key Finset.univ
  rw [small_range_sequence_comparison K.U (K.small_range_sequence_of_bounds (hS _)) (K.small_range_sequence_of_bounds hN')
    (funext fun α => selected_exponent_of_mem (Finset.mem_univ α))
    (Function.hfunext rfl fun α α' h => by
      cases h
      exact combine_coordinates_of_mem w Y Y' (Finset.mem_univ α))] at h
  simpa [Finset.card_univ] using h

end com_125.Field.Quantitative_1.subspace_bound_condition.AdelicVolumes
