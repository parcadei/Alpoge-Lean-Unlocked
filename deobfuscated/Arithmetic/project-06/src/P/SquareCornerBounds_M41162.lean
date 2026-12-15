module

public import P.HalfSupportIntegralEqRange_M85615

@[expose] public section

open Finset Filter Topology TopologicalSpace
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteCounting_1

def SquareCornerBounds (δ : ℝ) (K K' : Set double_block_equiv) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

private theorem convex_of_mutual_approximation {K : Set double_block_equiv} (hK : IsClosed K)
    (h : ∀ δ > 0, ∃ K' : Set double_block_equiv, Convex ℝ K' ∧ SquareCornerBounds δ K K' ∧ SquareCornerBounds δ K' K) : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hc, h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', hlo_172⟩ := h1 q hq
  obtain ⟨r, hr, h_loc_5812⟩ := h2 _ (hc hp' hq' ha hb hab)
  refine ⟨r, hr, (dist_triangle _ (a • p' + b • q') _).trans_lt ?_⟩
  have h3 : dist (a • p + b • q) (a • p' + b • q') ≤ a * (ε / 3) + b * (ε / 3) := by
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    gcongr
  rw [← add_mul, hab] at h3
  linarith

theorem exists_compact_convex_limit {ι : Type} (𝒰 : Ultrafilter ι) {L : Set double_block_equiv} (hL : IsCompact L) (parity_subring : ι → Set double_block_equiv)
    (h : ∀ i, (parity_subring i).Nonempty ∧ IsCompact (parity_subring i) ∧ Convex ℝ (parity_subring i) ∧ parity_subring i ⊆ L) :
    ∃ K : Set double_block_equiv, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), SquareCornerBounds δ K (parity_subring i) ∧ SquareCornerBounds δ (parity_subring i) K := by
  let C : ι → NonemptyCompacts double_block_equiv := fun i => ⟨⟨parity_subring i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨K, hKL, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds (𝒰.map C)
    (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact Eventually.of_forall fun i => (h i).2.2.2)
  have h_loc_19040 : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), SquareCornerBounds δ K (parity_subring i) ∧ SquareCornerBounds δ (parity_subring i) K := fun δ hδ => by
    filter_upwards [Metric.tendsto_nhds.1 (show Tendsto C 𝒰 (𝓝 K) from hlim) δ hδ] with i hi
    rw [NonemptyCompacts.dist_eq] at hi
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C i).nonempty K.nonempty
      (C i).isCompact.isBounded K.isCompact.isBounded
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hp hi hfin
      exact ⟨q, hq, by rw [dist_comm]; exact hpq.le⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (s := (C i : Set double_block_equiv)) hp hi hfin
      exact ⟨q, hq, hpq.le⟩
  refine ⟨K, ⟨K.nonempty, K.isCompact, convex_of_mutual_approximation K.isCompact.isClosed fun δ hδ => ?_, hKL⟩, h_loc_19040⟩
  obtain ⟨i, hi⟩ := (h_loc_19040 δ hδ).exists
  exact ⟨parity_subring i, (h i).2.2.1, hi⟩

def exi_100 (c : double_block_equiv) (τ : ℝ) (p : double_block_equiv) : double_block_equiv := (1 - τ) • p + τ • c

open Pointwise in
theorem width_image_homothety {K : Set double_block_equiv} (hK : Bornology.IsBounded K) (eva_108 : K.Nonempty) (c : double_block_equiv) {τ : ℝ} (hτ : τ ≤ 1) :
    witt_lift_binary_variable_weight (exi_100 c τ '' K) = (1 - τ) * witt_lift_binary_variable_weight K := by
  have e : exi_100 c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]
    rfl
  rw [e, universal_witt_lift_add (hK.smul₀ _) Bornology.isBounded_singleton eva_108.smul_set (Set.singleton_nonempty _),
    bounded_set_functional_smul hK (sub_nonneg.2 hτ), singleton_content_eq_zero, add_zero]

private theorem exists_relative_interior_ball {K : Set double_block_equiv} (eva_108 : K.Nonempty) : ∃ (S : Set double_block_equiv) (c : double_block_equiv) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, hlo_136, hind⟩ := exists_affineIndependent ℝ double_block_equiv K
  have hfin : S.Finite := (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance
  have hS : S.Nonempty := by
    rw [← affineSpan_nonempty ℝ, hlo_136, affineSpan_nonempty]
    exact eva_108
  obtain ⟨_, c, hc, -⟩ := (hS.mono (subset_convexHull ℝ S)).intrinsicInterior (convex_convexHull ℝ S)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hK : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, hlo_136]
    exact subset_affineSpan ℝ K
  refine ⟨S, c, r, hfin, hSK, interior_subset (s := Subtype.val ⁻¹' _) hc, hr, fun p hp q hq t ht => ?_⟩
  refine @hball ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hK hp) (hK hq) c.2⟩ ?_
  simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]

theorem exists_finite_inner_approximation {K : Set double_block_equiv} (eva_108 : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset double_block_equiv, S.Nonempty ∧ (S : Set double_block_equiv) ⊆ K ∧
      exi_100 c τ '' K ⊆ convexHull ℝ (S : Set double_block_equiv) := by
  obtain ⟨S₀, c, r, h_arg_5917, h_loc_5334, hc₀, hr, hball⟩ := exists_relative_interior_ball eva_108
  refine ⟨c, convexHull_min h_loc_5334 hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, analytic_extension_condition_14, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  have h_exists_73 : ∀ p ∈ K, ∃ q ∈ N, dist p q < τ * r := fun p hp => by simpa using hcover hp
  refine ⟨(h_arg_5917.union hfin).toFinset, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, -⟩ := h_exists_73 _ eva_108.choose_spec
    exact ⟨q, by simp [hq]⟩
  · simpa using ⟨h_loc_5334, analytic_extension_condition_14⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := h_exists_73 p hp
    rw [Set.Finite.coe_toFinset]
    have h_loc_18716 : ‖((1 - τ) / τ) • (p - q)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hτ1) hτ.le), ← dist_eq_norm,
        div_mul_eq_mul_div, div_lt_iff₀ hτ]
      nlinarith [dist_nonneg (x := p) (y := q)]
    have hmem := convex_convexHull ℝ (S₀ ∪ N) (subset_convexHull ℝ _ (Or.inr hq))
      (convexHull_mono Set.subset_union_left (hball p hp q (analytic_extension_condition_14 hq) _ h_loc_18716)) (sub_nonneg.2 hτ1) hτ.le
      (sub_add_cancel 1 τ)
    convert hmem using 1
    rw [exi_100, smul_add, smul_smul, mul_div_cancel₀ _ hτ.ne']
    module

end Ari_102.FiniteConfigurations.FiniteCounting_1
