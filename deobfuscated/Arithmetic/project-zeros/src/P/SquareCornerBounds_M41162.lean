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
  obtain ⟨K', hK', h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', hlo_172⟩ := h1 q hq
  obtain ⟨z, hz, h_diff_64⟩ := h2 _ (hK' hp' hq' ha hb hab)
  have hd := dist_add_add_le (a • p) (b • q) (a • p') (b • q')
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hd
  have hT := dist_triangle (a • p + b • q) (a • p' + b • q') z
  obtain rfl : b = 1 - a := by linarith
  exact ⟨z, hz, by nlinarith [mul_le_mul_of_nonneg_left hpp ha, mul_le_mul_of_nonneg_left hlo_172 hb]⟩

theorem exists_compact_convex_limit {ι : Type} (𝒰 : Ultrafilter ι) {L : Set double_block_equiv} (hL : IsCompact L)
    (parity_subring : ι → Set double_block_equiv)
    (h : ∀ i, (parity_subring i).Nonempty ∧ IsCompact (parity_subring i) ∧ Convex ℝ (parity_subring i) ∧ parity_subring i ⊆ L) :
    ∃ K : Set double_block_equiv, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), SquareCornerBounds δ K (parity_subring i) ∧ SquareCornerBounds δ (parity_subring i) K := by
  let f : ι → NonemptyCompacts double_block_equiv := fun i => ⟨⟨parity_subring i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨C, intermediate_field_matrix_2, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds
    (𝒰.map f) (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => (h i).2.2.2)))
  have key : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), SquareCornerBounds δ C (parity_subring i) ∧ SquareCornerBounds δ (parity_subring i) C := by
    intro δ hδ
    filter_upwards [hlim (Metric.ball_mem_nhds C hδ)] with i hi
    have hd : Metric.hausdorffDist (parity_subring i) C < δ := hi
    have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (h i).1 C.nonempty
      (h i).2.1.isBounded C.isCompact.isBounded
    exact ⟨fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt' hp hd fin).imp
      fun q h => ⟨h.1, (dist_comm p q).trans_le h.2.le⟩,
      fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt hp hd fin).imp
        fun q h => ⟨h.1, h.2.le⟩⟩
  exact ⟨C, ⟨C.nonempty, C.isCompact, convex_of_mutual_approximation C.isCompact.isClosed fun δ hδ =>
    let ⟨i, hi⟩ := (key δ hδ).exists; ⟨parity_subring i, (h i).2.2.1, hi⟩, intermediate_field_matrix_2⟩, key⟩

def exi_100 (c : double_block_equiv) (τ : ℝ) (p : double_block_equiv) : double_block_equiv := (1 - τ) • p + τ • c

open Pointwise in
theorem width_image_homothety {K : Set double_block_equiv} (hK : Bornology.IsBounded K) (eva_108 : K.Nonempty) (c : double_block_equiv)
    {τ : ℝ} (hτ : τ ≤ 1) :
    witt_lift_binary_variable_weight (exi_100 c τ '' K) = (1 - τ) * witt_lift_binary_variable_weight K := by
  have h_loc_2541 : exi_100 c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]; rfl
  rw [h_loc_2541, universal_witt_lift_add (hK.smul₀ _) Bornology.isBounded_singleton eva_108.smul_set
    (Set.singleton_nonempty _), bounded_set_functional_smul hK (by linarith), singleton_content_eq_zero, add_zero]

private theorem exists_relative_interior_ball {K : Set double_block_equiv} (eva_108 : K.Nonempty) : ∃ (S : Set double_block_equiv) (c : double_block_equiv) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, hlo_136, hind⟩ := exists_affineIndependent ℝ double_block_equiv K
  have h_loc_22759 : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by
    obtain ⟨p, hp⟩ := eva_108
    simpa [← hlo_136, h] using subset_affineSpan ℝ K hp
  obtain ⟨c, hc⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ S)).2 h_loc_22759.convexHull
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hKA : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, hlo_136]; exact subset_affineSpan ℝ K
  refine ⟨S, y, r, (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance, hSK,
    by have := interior_subset hy; exact this, hr, fun p hp q hq t ht => ?_⟩
  exact hball (a := ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hKA hp) (hKA hq) y.2⟩)
    (by simpa [Subtype.dist_eq, dist_eq_norm] using ht)

theorem exists_finite_inner_approximation {K : Set double_block_equiv} (eva_108 : K.Nonempty) (hK : IsCompact K)
    (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset double_block_equiv, S.Nonempty ∧ (S : Set double_block_equiv) ⊆ K ∧
      exi_100 c τ '' K ⊆ convexHull ℝ (S : Set double_block_equiv) := by
  obtain ⟨S₀, c, r, h_loc_5334, h_arg_9209, hc₀, hr, hS⟩ := exists_relative_interior_ball eva_108
  refine ⟨c, convexHull_min h_arg_9209 hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, analytic_extension_condition_14, hN, hcov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  refine ⟨hN.toFinset ∪ h_loc_5334.toFinset, by simpa using Or.inr (convexHull_nonempty_iff.1 ⟨c, hc₀⟩),
    by simpa using Set.union_subset analytic_extension_condition_14 h_arg_9209, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
  rw [Metric.mem_ball] at hpq
  have ht : 0 ≤ (1 - τ) / τ := div_nonneg (by linarith) hτ.le
  have h_loc_24378 : τ * ((1 - τ) / τ) = 1 - τ := by field_simp
  have hw := hS p hp q (analytic_extension_condition_14 hq) ((1 - τ) / τ) (by
    rw [norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]
    nlinarith [mul_le_mul_of_nonneg_left hpq.le ht, mul_pos hτ hr,
      (by field_simp : (1 - τ) / τ * (τ * r) = (1 - τ) * r)])
  have heq : exi_100 c τ p = (1 - τ) • q + τ • (((1 - τ) / τ) • (p - q) + c) := by
    rw [exi_100, smul_add, smul_smul, h_loc_24378, smul_sub]; abel
  rw [heq]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [hq]))
    (convexHull_mono (by simp) hw) (by linarith) hτ.le
    (by ring)

end Ari_102.FiniteConfigurations.FiniteCounting_1
