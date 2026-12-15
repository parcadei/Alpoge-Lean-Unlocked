module

public import P.MulEqMapInvOfInvEq_M53678
public import P.SumEqSingleOfEqNeutral_M57083
public import P.AdmissiblePolynomialFamilyEstimate_M88062

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
open MetricCone
variable {p : ℕ} [Fact p.Prime]

theorem normalized_action_comparison_1 {M M' : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) (B' : NormalizedActionData p M') {𝒦 : Set (M.F × M'.F)}
    (h_loc_5357 : ClosedPairedBoxCone 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦) (hH : ∀ φ, etale_chart_condition p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦)
    {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (indexed_coordinate_functional p 0), B'.H γ (indexed_coordinate_functional p 0)) ∈ 𝒦 :=
  have h := B.normalized_action_pair_condition B' h_loc_5357 1 0 (fun d hd => hF d fun e => hd (by simp [e, lattice_atlas_compatible])) (fun φ hφ _ => hH φ hφ) hγ
  ⟨h.1 _ (exponent_ne_zero_1 0), h.2 _ (coordinate_functional_condition 0) (by simp [etale_chart_condition_1])⟩

theorem normalized_family_subsequence_limit {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {σ : Type} [Fintype σ] [DecidableEq σ] {n : σ → ℕ}
    (hn : Function.Injective n) : Mri_100.Pai_100 (fun j : σ × {γ : ℝ → ℝ≥0 // measurable_bounded_on_fundamental_interval p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (indexed_coordinate_functional p (n j.1)) := by
  obtain ⟨𝒦, -, mem, the_104⟩ := B.exists_pairing_cone_of_dual_family (fun α => e p (n α)) (fun α => indexed_coordinate_functional p (n α))
    (fun _ => coordinate_functional_condition _) (by simp [hn.eq_iff])
  exact ⟨fun j => B.adj_100 j.2.2 (coordinate_functional_condition _) (by simp),
    fun i j => ⟨the_104 _ _ i.2.2 _ (mem _ _ j.2.2).1, the_104 _ _ i.2.2 _ (mem _ _ j.2.2).2⟩⟩

theorem exists_quadruple_pair_embeddings (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, quadruple_pair_condition t := by
  obtain ⟨c, hc⟩ := exists_injective_nat L
  refine ⟨fun l => ⟨Nat.pair (c l), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩, fun a b ne => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', e⟩
  exact ne (hc (Nat.pair_eq_pair.1 e).1).symm
theorem quadruple_pair_condition.fin_cast_injective {L : Type} {t : L → ℕ ↪ ℕ} (h : quadruple_pair_condition t) : Function.Injective fun l => t l 0 :=
  fun _ _ e => by_contra fun ne => Set.disjoint_left.1 (h ne) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : prime_measure_space_2 p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : quadruple_pair_condition s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : quadruple_pair_condition t)
include hq hs ht

theorem exists_common_finite_rank_measure : ∃ (M₀ : Fin_101.{0} (padic_matrix_set_transform p)) (φ ψ : M₀.toint_102.Hom W.M.toint_102)
    (hφ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (φ.app Unit S) = Fin_101.eta_100 S)
    (hψ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (ψ.app Unit S) = Fin_101.eta_100 S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, PrefixEquivariantFamily i y) → ∃ x, Fin_101.map_mem_cone_of_maps_generators φ hφ x = y (s α) ∧
      Fin_101.map_mem_cone_of_maps_generators ψ hψ x = (NNReal.sqrt (q α))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := matrix_relation_of_linear_tests (M := W.M) (N := W.M)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, PrefixEquivariantFamily i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c : ∀ α l, FinitePrefixPermutation i (s α) (t ⟨α, l⟩) := fun α l => (FinitePrefixPermutation.nonempty_blowup_comparison ..).some
      refine prime_index_refinement (I := fun α => prime_measure_indices p (s α) i) (fun _ _ ne => disjoint_of_disjoint_embedding_ranges (hs ne)) hq
        (fun α l => (c α l).move) (fun _ _ ne => disjoint_of_disjoint_embedding_ranges (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := hy.exists_filtration_preimage (s α)
      exact ⟨α, x, on, by simp only [e, hx, hy.carry]⟩
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩

theorem common_measure_subobject_bound [DecidableEq σ] (D : CommonMeasureFamily W) : ∃ (M₀ : Fin_101.{0} (padic_matrix_set_transform p)) (φ ψ : M₀.toint_102.Hom W.M.toint_102)
    (hφ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (φ.app Unit S) = Fin_101.eta_100 S)
    (hψ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (ψ.app Unit S) = Fin_101.eta_100 S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // measurable_bounded_on_fundamental_interval p γ} → M₀.F), Mri_100.Pai_100 x x' ∧ ∀ α γ,
      Fin_101.map_mem_cone_of_maps_generators φ hφ (x (α, γ)) = D.indicator_transform_at_six γ.1 (exists_geometric_bound_of_generators p (s α 0)) ∧ Fin_101.map_mem_cone_of_maps_generators ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => D.indicator_transform_at_six (γ.1 ∘ eventually_exists_algebraic_model p √(q α)) (exists_geometric_bound_of_generators p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := exists_common_finite_rank_measure (W := W) hq hs ht
  have link : ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ n, (D.B all).F γ (e p n) = D.indicator_transform_at_six γ (exists_geometric_bound_of_generators p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (exponent_ne_zero_1 n), e, gram_single_eq]; rfl
  have key : ∀ j : σ × {γ : ℝ → ℝ≥0 // measurable_bounded_on_fundamental_interval p γ}, ∃ x x', Fin_101.map_mem_cone_of_maps_generators φ hφ x = (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      Fin_101.map_mem_cone_of_maps_generators φ hφ x' = (D.B all).H j.2.1 (indexed_coordinate_functional p (s j.1 0)) ∧ Fin_101.map_mem_cone_of_maps_generators ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        prime_power_fiber_scaling_finset_sum Finset.univ fun l => D.indicator_transform_at_six (j.2.1 ∘ eventually_exists_algebraic_model p √(q j.1)) (exists_geometric_bound_of_generators p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos : 0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := exists_subquotient_order_hom (D.B all) (s α)
    obtain ⟨B', hB'⟩ := character_sum_action (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one : measurable_bounded_on_fundamental_interval p 1 := measurable_bounded_on_fundamental_interval.const 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := normalized_action_comparison_1 B B' (cone_map_pair φ ψ hφ hψ)
      (fun d hd => (h α _ (eventually_prefix_equivariant_vector D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (eventually_prefix_equivariant_covector D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (exponent_ne_zero_1 0), reindex_basis, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, reindex_coordinate_functional, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    simp only [reindex_basis, link _ (measurable_bounded_model_comp hγ (NNReal.coe_pos.2 pos))]
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' h_loc_18357 using key
  have comm := normalized_family_subsequence_limit (D.B all) hs.fin_cast_injective
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (compatible_pair_map_iff φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), h_loc_18357 _⟩⟩
  · rw [hx, hx']; exact comm.adj_100 j
  · rw [← map_weighted_matrix_condition φ hφ, ← map_weighted_matrix_condition φ hφ, hx, hx', hx, hx']; exact comm.the_104 i j

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
