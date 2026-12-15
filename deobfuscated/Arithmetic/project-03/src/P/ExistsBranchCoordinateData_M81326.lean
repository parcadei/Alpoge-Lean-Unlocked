module
public import P.ExistsBranchCoordinateData_M80485

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {s : WeightedBasisData} {ψ φ : Type} [Finite ψ] [Finite φ]
include hG

theorem PrimitiveElementDerivationData.UniformBasisBound.exists_branch_coordinate_data {t : PrimitiveElementDerivationData S} (ht : t.UniformBasisBound (weighted_degree_filtration_3 S) (G^[i] b)) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 20] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : WeightedRingFiltration R) (ρ : R →+* S), ν.weighted_valuation_condition ρ Z →
        ∃ t₀ : PrimitiveElementDerivationData R, t₀.map_abelian_variety_points ρ = t ∧ t₀.UniformBasisBound ν (G^[i + 5] b) := by
  refine ⟨specialization_set t.num ∪ specialization_set t.den ∪ specialization_set t.size_le_4 ∪ specialization_set t.size_le_1 ∪
    complex_coeff_set t.n ∪ complex_coeff_set t.solution_size_le ∪ complex_coeff_set t.a ∪ specialization_set t.χ ∪ {t.lcInv}, ?_, fun R _ ν ρ h => ?_⟩
  · have hu {j : ℕ} {Z W : Set S} (int_109 : Z.encard ≤ (G^[j] b : ℕ)) (hW : W.encard ≤ (G^[i + 5] b : ℕ))
        (hj : i + 5 ≤ j) : (Z ∪ W).encard ≤ (G^[j + 1] b : ℕ) :=
      hG.encard_union_le_iterate_succ int_109 (hG.encard_le_iterate_of_le hW hj)
    have h₂ {q : S[X][Y]} (hq : (weighted_degree_filtration_3 S).energy_gap_le_perturbed_norm_sq.size q ≤ G^[i] b) :
        (specialization_set q).encard ≤ (G^[i + 5] b : ℕ) := (weighted_degree_filtration_3 S).specialization_encard_le_iterate hG hq
    have h₁ {q : S[X]} (hq : (weighted_degree_filtration_3 S).map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) :
        (complex_coeff_set q).encard ≤ (G^[i + 5] b : ℕ) := hG.encard_le_iterate_of_le ((weighted_degree_filtration_3 S).encard_complex_coeff_set_le hG hq) (by omega)
    have hl : ({t.lcInv} : Set S).encard ≤ (G^[i + 5] b : ℕ) :=
      hG.encard_le_iterate_of_le (hG.encard_singleton_le_growth (i := i) t.lcInv) (by omega)
    exact hG.encard_le_iterate_of_le (hu (hu (hu (hu (hu (hu (hu (hu (h₂ ht.num) (h₂ ht.den) le_rfl) (h₂ ht.size_le_4)
      (by omega)) (h₂ ht.size_le_1) (by omega)) (h₁ ht.poly) (by omega)) (h₁ ht.solution_size_le) (by omega))
      (h₁ ht.inverse) (by omega)) (h₂ ht.eqn) (by omega)) hl (by omega)) (by omega)
  · obtain ⟨num, hnum, h_loc_17708⟩ := (h.mono fun x hx => by simp [hx]).exists_common_pairing_cone hG ht.num
    obtain ⟨den, hden, h_loc_23040⟩ := (h.mono fun x hx => by simp [hx]).exists_common_pairing_cone hG ht.den
    obtain ⟨pc, hpc, h_arg_10092⟩ := (h.mono fun x hx => by simp [hx]).exists_common_pairing_cone hG ht.size_le_4
    obtain ⟨exists_bounded_analytic_order, hwc, h_arg_8966⟩ := (h.mono fun x hx => by simp [hx]).exists_common_pairing_cone hG ht.size_le_1
    obtain ⟨n, hn, hns⟩ := (h.mono fun x hx => by simp [hx]).polynomial_relation_of_independent_subfamily hG ht.poly
    obtain ⟨w, hw, hws⟩ := (h.mono fun x hx => by simp [hx]).polynomial_relation_of_independent_subfamily hG ht.solution_size_le
    obtain ⟨a, ha, is_unit_of_invertible_change⟩ := (h.mono fun x hx => by simp [hx]).polynomial_relation_of_independent_subfamily hG ht.inverse
    obtain ⟨χ, hχ, hχs⟩ := (h.mono fun x hx => by simp [hx]).exists_common_pairing_cone hG ht.eqn
    obtain ⟨l, hl, hls⟩ := h.exists_coordinate_representative hG (i := i) (z := t.lcInv) (by simp)
    refine ⟨⟨num, den, pc, exists_bounded_analytic_order, n, w, t.index_le, a, χ, l⟩, ?_,
      ⟨h_loc_17708, h_loc_23040, h_arg_10092, h_arg_8966, hns, hws, hG.up ht.index_le (by omega), is_unit_of_invertible_change, hχs, hls⟩⟩
    cases t
    simp only [PrimitiveElementDerivationData.map_abelian_variety_points, hnum, hden, hpc, hwc, hn, hw, ha, hχ, hl]

theorem WeightedBranchData.UniformBasisBound.exists_branch_coordinate_data {t : WeightedBranchData s ψ φ S} (ht : t.UniformBasisBound (weighted_degree_filtration_3 S) (G^[i] b))
    (hs : s.UniformBasisBound (G^[i] b)) (hψ : Nat.card ψ ≤ G^[i] b) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : WeightedRingFiltration R) (ρ : R →+* S), ν.weighted_valuation_condition ρ Z →
        ∃ t₀ : WeightedBranchData s ψ φ R, t₀.map_abelian_variety_points ρ = t ∧ t₀.UniformBasisBound ν (G^[i + 5] b) := by
  obtain ⟨AnalyticActionHypotheses, h_le_452, hb⟩ := BranchCoordinateData.UniformBasisBound.exists_branch_coordinate_data hG ht.base hs
  obtain ⟨hypersurface_coefficient_family, hZc, hc⟩ := WeightedCoefficientTable.UniformBasisBound.exists_branch_coordinate_data hG ht.classes hs hφ
  choose SmallParameterValuation h_loc_8148 hP using fun f => PrimitiveElementDerivationData.UniformBasisBound.exists_branch_coordinate_data hG (ht.pair f)
  refine ⟨AnalyticActionHypotheses ∪ hypersurface_coefficient_family ∪ (⋃ f, SmallParameterValuation f) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.part x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.size_le_3 x.1 x.2.1 x.2.2), ?_, fun R _ ν ρ h => ?_⟩
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_fin_le_iterate hs.branch.values
    have hx : Nat.card (φ × Fin s.β.r × Fin s.β.r) ≤ G^[i + 32] b :=
      hG.up (hG.card_prod_finset_le (hG.up hφ (by omega)) (hG.card_prod_finset_le hr hr)) (by omega)
    have hU : (⋃ f, SmallParameterValuation f).encard ≤ (G^[i + 31] b : ℕ) :=
      hG.encard_le_iterate_of_le (hG.encard_union_le_iterate (hG.up hψ (by omega)) h_loc_8148) (by omega)
    have h₁ := hG.encard_union_le_iterate_succ (hG.encard_union_le_iterate_succ h_le_452 hZc) hU
    have h₂ := hG.encard_union_le_iterate_succ h₁ (hG.encard_range_le_iterate hx fun x => t.part x.1 x.2.1 x.2.2)
    exact hG.encard_le_iterate_of_le (hG.encard_union_le_iterate_succ h₂
      (hG.encard_range_le_iterate (hG.up hx (by omega)) fun x => t.size_le_3 x.1 x.2.1 x.2.2)) (by omega)
  · obtain ⟨b₀, hb₀, h_arg_13670⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx))))
    obtain ⟨c₀, hc₀, h_arg_11045⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx))))
    choose P₀ hP₀ h_arg_7349 using fun f =>
      hP f R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨f, hx⟩))))
    choose u hu hus using fun f k l =>
      h.exists_coordinate_representative hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ ⟨(f, k, l), rfl⟩))
    choose v wed_100 hvs using fun f k l => h.exists_coordinate_representative hG (i := i) (Set.mem_union_right _ ⟨(f, k, l), rfl⟩)
    refine ⟨⟨b₀, c₀, P₀, u, v⟩, ?_, ⟨h_arg_13670, h_arg_11045, h_arg_7349, hus, hvs⟩⟩
    cases t
    simp only [WeightedBranchData.map_abelian_variety_points, hb₀, hc₀, hP₀, hu, wed_100]

end w_arith.scalar_extension_condition_1
