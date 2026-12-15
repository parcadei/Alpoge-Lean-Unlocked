module
public import P.ExistsCommonPairingCone_M07011
public import P.EncardRelationGeneratorSetLe_M05600

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {s : WeightedBasisData} {φ : Type} [Finite φ]
include hG

private theorem AdjoinedPolynomialFamily.UniformBasisBound.exists_branch_coordinate_data {κ : Type} {N : ℕ} {t : AdjoinedPolynomialFamily κ N S}
    (ht : t.UniformBasisBound (weighted_degree_filtration_3 S) (G^[i] b)) {R : Type} [CommRing R] {ν : WeightedRingFiltration R} {ρ : R →+* S}
    (h : ν.weighted_valuation_condition ρ t.exists_sum_mul_of_mem_gen) : ∃ t₀ : AdjoinedPolynomialFamily κ N R, t₀.map_abelian_variety_points ρ = t ∧ t₀.UniformBasisBound ν (G^[i + 5] b) := by
  choose χ hχ hχs using fun c => (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩)).exists_common_pairing_cone
    hG (ht.eqn c)
  choose τ hτ h_mem_2368 using fun γ => (h.mono fun x hx => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩)).polynomial_relation_of_independent_subfamily
    hG (ht.trace γ)
  refine ⟨⟨χ, τ⟩, ?_, ⟨hχs, h_mem_2368⟩⟩
  cases t
  simp only [AdjoinedPolynomialFamily.map_abelian_variety_points, hχ, hτ]

theorem WeightedCoefficientTable.UniformBasisBound.exists_branch_coordinate_data {t : WeightedCoefficientTable s φ S} (ht : t.UniformBasisBound (weighted_degree_filtration_3 S) (G^[i] b))
    (hs : s.UniformBasisBound (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : WeightedRingFiltration R) (ρ : R →+* S), ν.weighted_valuation_condition ρ Z →
        ∃ t₀ : WeightedCoefficientTable s φ R, t₀.map_abelian_variety_points ρ = t ∧ t₀.UniformBasisBound ν (G^[i + 5] b) := by
  refine ⟨(⋃ f, ⋃ η, (t.table f η).exists_sum_mul_of_mem_gen) ∪ ⋃ f, Set.range (t.scale f), ?_, fun R _ ν ρ h => ?_⟩
  · have hη : Nat.card s.polynomial_family_index_1 ≤ G^[i + 15] b := hG.up (hs.card_polynomial_index_le_2 hG) (by omega)
    have h1 : (⋃ f, ⋃ η, (t.table f η).exists_sum_mul_of_mem_gen).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.encard_union_le_iterate (hG.up hφ (by omega)) fun f =>
        hG.encard_union_le_iterate hη fun η => (ht.table f η).generated_set_encard_le hG hs
    have h2 : (⋃ f, Set.range (t.scale f)).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.encard_union_le_iterate (hG.up hφ (by omega)) fun f =>
        hG.encard_range_le_iterate (hG.up (card_polynomial_index_le hG hs.model.prime_matrix_condition_of_siegel_geometry) (by omega)) _
    exact hG.encard_le_iterate_of_le (hG.encard_union_le_iterate_succ h1 h2) (by omega)
  · choose sc aev_102 h_arg_9482 using fun f c =>
      h.exists_coordinate_representative hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, c, rfl⟩))
    choose tb denominator_mul_height_le_prod h_arg_2670 using fun f η => AdjoinedPolynomialFamily.UniformBasisBound.exists_branch_coordinate_data hG (ht.table f η)
      (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨f, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
    refine ⟨⟨sc, tb⟩, ?_, ⟨h_arg_9482, h_arg_2670⟩⟩
    cases t
    simp only [WeightedCoefficientTable.map_abelian_variety_points, aev_102, denominator_mul_height_le_prod]

theorem WeightedThetaTable.UniformBasisBound.exists_branch_coordinate_data {t : WeightedThetaTable s φ S} (ht : t.UniformBasisBound (weighted_degree_filtration_3 S) (G^[i] b))
    (hs : s.UniformBasisBound (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : WeightedRingFiltration R) (ρ : R →+* S), ν.weighted_valuation_condition ρ Z →
        ∃ t₀ : WeightedThetaTable s φ R, t₀.map_abelian_variety_points ρ = t ∧ t₀.UniformBasisBound ν (G^[i + 5] b) := by
  obtain ⟨AnalyticActionHypotheses, h_le_452, hb⟩ := BranchCoordinateData.UniformBasisBound.exists_branch_coordinate_data hG ht.base hs
  obtain ⟨hypersurface_coefficient_family, hZc, hc⟩ := WeightedCoefficientTable.UniformBasisBound.exists_branch_coordinate_data hG ht.classes hs hφ
  refine ⟨AnalyticActionHypotheses ∪ hypersurface_coefficient_family ∪ (⋃ f, Set.range (t.θ f)) ∪ ⋃ f, Set.range (t.M f), ?_, fun R _ ν ρ h => ?_⟩
  · have hd : Nat.card (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) ≤ G^[i + 31] b := hG.card_fin_le_iterate (hG.up
      (polynomial_index_le_iterate hG (i := i + 2) (hG.up hs.model.prime_matrix_condition_of_siegel_geometry (by omega)) (hG.exists_uniform_auxiliary_threshold (by norm_num))) (by omega))
    have hφ' : Nat.card φ ≤ G^[i + 31] b := hG.up hφ (by omega)
    have hθ : (⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 32] b : ℕ) :=
      hG.encard_union_le_iterate hφ' fun f => hG.encard_range_le_iterate hd _
    have hM : (⋃ f, Set.range (t.M f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.encard_le_iterate_of_le (hG.encard_union_le_iterate hφ' fun f => hG.encard_range_le_iterate hd _) (by omega)
    have hbc : (AnalyticActionHypotheses ∪ hypersurface_coefficient_family ∪ ⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.encard_union_le_iterate_succ (hG.encard_le_iterate_of_le (hG.encard_union_le_iterate_succ h_le_452 hZc) (by omega)) hθ
    exact hG.encard_le_iterate_of_le (hG.encard_union_le_iterate_succ hbc hM) (by omega)
  · obtain ⟨b₀, hb₀, h_arg_13670⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl hx)))
    obtain ⟨c₀, hc₀, h_arg_11045⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr hx)))
    choose θ hθ hθs using fun f a =>
      h.exists_coordinate_representative hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩)))
    choose M hM hMs using fun f a =>
      h.exists_coordinate_representative hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩))
    refine ⟨⟨b₀, c₀, θ, M⟩, ?_, ⟨h_arg_13670, h_arg_11045, hθs, hMs⟩⟩
    cases t
    simp only [WeightedThetaTable.map_abelian_variety_points, hb₀, hc₀, hθ, hM]

end w_arith.scalar_extension_condition_1
