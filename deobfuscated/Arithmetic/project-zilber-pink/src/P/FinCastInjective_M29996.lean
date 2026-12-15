module

public import P.MulEqMapInvOfInvEq_M53678

public import P.SumEqSingleOfEqNeutral_M16058

public import P.AdmissiblePolynomialFamilyEstimate_M49629

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
export _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData (normalized_action_pair_condition exists_pairing_cone_of_dual_family adj_100)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6 (quadruple_pair_condition character_sum_action exists_subquotient_order_hom measurable_bounded_model_comp)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (coordinate_functional_apply_basis coordinate_functional_condition eventually_exists_algebraic_model reindex_coordinate_functional reindex_basis)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6

open MetricCone

variable {p : ℕ} [Fact p.Prime]

private theorem rank_preserving_cone_map {M₀ N : Fin_101 (padic_matrix_set_transform p)} (φ : M₀.Hom N.toint_102)
    (hφ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (φ.app Unit S) = Fin_101.eta_100 S) {J : Type} {x x' : J → M₀.F}
    (h : Mri_100.Pai_100 (fun j => Fin_101.map_mem_cone_of_maps_generators φ hφ (x j)) fun j => Fin_101.map_mem_cone_of_maps_generators φ hφ (x' j)) :
    Mri_100.Pai_100 x x' := by
  refine ⟨fun j => (Fin_101.compatible_pair_map_iff_1 φ hφ).1 (h.adj_100 j), fun i j => ?_⟩
  have o := (Fin_101.compatible_pair_map_iff_1 φ hφ).1 (h.adj_100 i)
  obtain ⟨k, k'⟩ := h.the_104 i j
  rw [(h.adj_100 i).filtration_split_iff, Fin_101.map_preserves_bilinear_form_1, Fin_101.map_preserves_bilinear_form_1] at k k'
  exact ⟨(o.filtration_split_iff _).2 k, (o.filtration_split_iff _).2 k'⟩

private theorem frame_transform_eq_indicator_transform {W : prime_measure_space_2 p} (D : CommonMeasureFamily W) {γ : ℝ → NNReal} (hγ : measurable_bounded_on_fundamental_interval p γ)
    (n : ℕ) : (D.B PrimeMeasureBounds_6.all).F γ (e p n) = D.indicator_transform_at_six γ (exists_geometric_bound_of_generators p n) := by
  rw [D.link _ _ _ hγ (by simp [e])]
  congr 1
  funext ω
  simp [gram_form_eq_quadratic_of_sum, e, Finsupp.sum_single_index]

theorem normalized_action_comparison_1 {M M' : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) (B' : NormalizedActionData p M')
    {𝒦 : Set (M.F × M'.F)} (h_loc_5357 : ClosedPairedBoxCone 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦)
    (hH : ∀ φ, etale_chart_condition p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (indexed_coordinate_functional p 0), B'.H γ (indexed_coordinate_functional p 0)) ∈ 𝒦 := by
  have key := NormalizedActionData.normalized_action_pair_condition B B' h_loc_5357 1 0 (fun d hd => hF d fun h0 => hd (by simp [lattice_atlas_compatible, h0]))
    (fun φ hφ _ => by convert hH φ hφ using 3; rfl) hγ
  refine ⟨by simpa using key.1 (e p 0) (by simp [e]), ?_⟩
  convert key.2 (indexed_coordinate_functional p 0) (coordinate_functional_condition 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) using 3
  rfl

theorem normalized_family_subsequence_limit {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {σ : Type} [Fintype σ] [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) :
    Mri_100.Pai_100 (fun j : σ × {γ : ℝ → ℝ≥0 // measurable_bounded_on_fundamental_interval p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (indexed_coordinate_functional p (n j.1)) := by
  obtain ⟨C, -, hmem, h_le_267⟩ := NormalizedActionData.exists_pairing_cone_of_dual_family B (fun α => e p (n α)) (fun α => indexed_coordinate_functional p (n α))
    (fun α => coordinate_functional_condition _) (fun α β => by simp [coordinate_functional_apply_basis, hn.eq_iff])
  exact ⟨fun j => NormalizedActionData.adj_100 B j.2.2 (coordinate_functional_condition _) (by simp [coordinate_functional_apply_basis]), fun i j =>
    ⟨h_le_267 _ _ i.2.2 _ (hmem _ _ j.2.2).1, h_le_267 _ _ i.2.2 _ (hmem _ _ j.2.2).2⟩⟩

theorem exists_quadruple_pair_embeddings (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, quadruple_pair_condition t := by
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨fun l => ⟨fun m => Nat.pair (f l) m, fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩,
    fun a b hab => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', h⟩
  exact hab (f.injective (Fin.val_injective (Nat.pair_eq_pair.1 h).1.symm))

theorem quadruple_pair_condition.fin_cast_injective {L : Type} {t : L → ℕ ↪ ℕ} (h : quadruple_pair_condition t) :
    Function.Injective fun l => t l 0 := fun a b e =>
  by_contra fun hab => Set.disjoint_left.1 (h hab) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : prime_measure_space_2 p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : quadruple_pair_condition s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : quadruple_pair_condition t)

include hq hs ht

theorem exists_common_finite_rank_measure : ∃ (M₀ : Fin_101.{0} (padic_matrix_set_transform p)) (φ ψ : M₀.toint_102.Hom W.M.toint_102)
    (hφ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (φ.app Unit S) = Fin_101.eta_100 S)
    (hψ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (ψ.app Unit S) = Fin_101.eta_100 S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, PrefixEquivariantFamily i y) → ∃ x, Fin_101.map_mem_cone_of_maps_generators φ hφ x = y (s α) ∧
      Fin_101.map_mem_cone_of_maps_generators ψ hψ x = (NNReal.sqrt (q α))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => y (t ⟨α, l⟩) := by
  let R : Set (W.M.F × W.M.F) := {z | ∀ᶠ i in Filter.atTop, z = (0, 0) ∨
    ∃ (α : σ) (y : (ℕ ↪ ℕ) → W.M.F), PrimeMeasureBounds_6.PrefixEquivariantFamily i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => y (t ⟨α, l⟩))}
  obtain ⟨M₀, φ, ψ, hφ, hψ, hR⟩ := PrimeMeasureBounds_6.matrix_relation_of_linear_tests R
    (Filter.Eventually.of_forall fun _ => Or.inl rfl) fun {ρ κ} _ _ v z a hz => by
    obtain ⟨i, hi⟩ := (Filter.eventually_all.2 fun k => hz k).exists
    refine PrimeMeasureBounds_6.prime_index_refinement (I := fun α => prime_measure_indices p (s α) i)
      (fun α β h => PrimeMeasureBounds_6.disjoint_of_disjoint_embedding_ranges (hs h)) hq
      (g := fun α k => PrimeMeasureBounds_6.exists_polynomial_lift_with_support ((PrimeMeasureBounds_6.FinitePrefixPermutation.nonempty_blowup_comparison i (s α) (t ⟨α, k⟩)).some.admissible_polynomial_family_estimate p))
      (I' := fun α k => prime_measure_indices p (t ⟨α, k⟩) i) (fun α k => PrimeMeasureBounds_6.FinitePrefixPermutation.move _)
      (fun a b h => PrimeMeasureBounds_6.disjoint_of_disjoint_embedding_ranges (ht h))
      v z a fun k => ?_
    rcases hi k with h0 | ⟨α, y, hy, hk⟩
    · exact Or.inl h0
    obtain ⟨x, hx, hxy⟩ := PrimeMeasureBounds_6.PrefixEquivariantFamily.exists_filtration_preimage hy (s α)
    refine Or.inr ⟨α, x, hx, ?_⟩
    rw [hk, hxy]
    congr 2
    exact congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun l => (hy.carry _ _ _).symm)
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => hR _ (hy.mono fun i hi => Or.inr ⟨α, y, hi, rfl⟩)⟩

theorem common_measure_subobject_bound [DecidableEq σ] (D : CommonMeasureFamily W) :
    ∃ (M₀ : Fin_101.{0} (padic_matrix_set_transform p)) (φ ψ : M₀.toint_102.Hom W.M.toint_102)
    (hφ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (φ.app Unit S) = Fin_101.eta_100 S)
    (hψ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (ψ.app Unit S) = Fin_101.eta_100 S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // measurable_bounded_on_fundamental_interval p γ} → M₀.F), Mri_100.Pai_100 x x' ∧ ∀ α γ,
      Fin_101.map_mem_cone_of_maps_generators φ hφ (x (α, γ)) = D.indicator_transform_at_six γ.1 (exists_geometric_bound_of_generators p (s α 0)) ∧ Fin_101.map_mem_cone_of_maps_generators ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l =>
          D.indicator_transform_at_six (γ.1 ∘ eventually_exists_algebraic_model p √(q α)) (exists_geometric_bound_of_generators p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, ten_101⟩ := exists_common_finite_rank_measure (W := W) hq hs ht
  set B := D.B PrimeMeasureBounds_6.all
  have key : ∀ j : σ × {γ // measurable_bounded_on_fundamental_interval p γ}, ∃ z : M₀.F × M₀.F,
      Fin_101.map_mem_cone_of_maps_generators φ hφ z.1 = B.F j.2 (e p (s j.1 0)) ∧
      Fin_101.map_mem_cone_of_maps_generators ψ hψ z.1 = (NNReal.sqrt (q j.1))⁻¹ •
        prime_power_fiber_scaling_finset_sum Finset.univ (fun l => D.indicator_transform_at_six (j.2 ∘ eventually_exists_algebraic_model p √(q j.1)) (exists_geometric_bound_of_generators p (t ⟨j.1, l⟩ 0))) ∧
      Fin_101.map_mem_cone_of_maps_generators φ hφ z.2 = B.H j.2 (indexed_coordinate_functional p (s j.1 0)) := by
    rintro ⟨α, γ, hγ⟩
    obtain ⟨B₁, hB₁⟩ := PrimeMeasureBounds_6.exists_subquotient_order_hom B (s α)
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    obtain ⟨B₂, hB₂⟩ := PrimeMeasureBounds_6.character_sum_action B (t := fun l : Fin (q α) => t ⟨α, l⟩)
      (fun a b hab => ht (by simpa using hab)) (NNReal.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))
    have hcast : ((NNReal.sqrt (q α) : NNReal) : ℝ) = √(q α : ℝ) := by simp
    obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := normalized_action_comparison_1 B₁ B₂ (PrimeMeasureBounds_6.cone_map_pair φ ψ hφ hψ)
      (fun d hd => by
        rw [(hB₁ 1 (measurable_bounded_on_fundamental_interval.const 1)).1 d, (hB₂ 1 (measurable_bounded_on_fundamental_interval.const 1)).1 d hd]
        exact (ten_101 α _ (PrimeMeasureBounds_6.eventually_prefix_equivariant_vector D hd)).imp fun x h => Prod.ext h.1 h.2)
      (fun φ' hφ' => by
        rw [(hB₁ 1 (measurable_bounded_on_fundamental_interval.const 1)).2 φ', (hB₂ 1 (measurable_bounded_on_fundamental_interval.const 1)).2 φ' hφ']
        exact (ten_101 α _ (PrimeMeasureBounds_6.eventually_prefix_equivariant_covector D hφ')).imp fun x h => Prod.ext h.1 h.2) hγ
    simp only [Prod.mk.injEq] at hx hx'
    refine ⟨(x, x'), by rw [hx.1, (hB₁ γ hγ).1, reindex_basis], ?_, by rw [hx'.1, (hB₁ γ hγ).2, reindex_coordinate_functional]⟩
    rw [hx.2, (hB₂ γ hγ).1 _ (by simp [e])]
    congr 2
    funext l
    rw [reindex_basis, ← hcast, frame_transform_eq_indicator_transform D (hcast ▸ measurable_bounded_model_comp hγ (by simpa using hq α))]
  choose z hz using key
  refine ⟨M₀, φ, ψ, hφ, hψ, fun j => (z j).1, fun j => (z j).2, rank_preserving_cone_map φ hφ ?_,
    fun α γ => ⟨(hz (α, γ)).1.trans (frame_transform_eq_indicator_transform D γ.2 _), (hz (α, γ)).2.1⟩⟩
  rw [show (fun j => Fin_101.map_mem_cone_of_maps_generators φ hφ (z j).1) = _ from funext fun j => (hz j).1,
    show (fun j => Fin_101.map_mem_cone_of_maps_generators φ hφ (z j).2) = _ from funext fun j => (hz j).2.2]
  exact normalized_family_subsequence_limit B (n := fun α => s α 0) (PrimeMeasureBounds_6.quadruple_pair_condition.fin_cast_injective hs)

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
