import Mathlib
import P.ArithmeticFunctionFamily_M02216
import P.ArithmeticActionMulAndMem_M21842
import P.MatrixActionMemOfMapsLe_M71460
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelGeometry.DifferentialMatrices

variable {g : ℕ}

private theorem germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := by
  simpa [exists_derivation_over_algebraic_extension] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem arithmetic_action_one_eq_id (hL2 : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  rw [(hL2 g).1, show exists_derivation_over_algebraic_extension ((1 : GermExpressionBound g) : upper_half_plane_relation g ℤ) = 1 by simp [exists_derivation_over_algebraic_extension]]
  exact ((hL2 g).2.2.1 τ).1

private theorem matrix_action_mem_of_maps_le (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).1

private theorem arithmetic_action_mul_1 (hL2 : nondegenerate_matrix_conditions) (δ γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (δ * γ).1 τ = arithmeticAction_1 δ.1 (arithmeticAction_1 γ.1 τ) := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, germ_value_mul]
  exact ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).2.2 _ (commuting_matrix_polynomial_relation δ).1

private theorem arithmetic_action_neg (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (-γ.1) τ = arithmeticAction_1 γ.1 τ := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, h1, hα⟩ := hL2 g
  have hm : (-1 : upper_half_plane_relation g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : exists_derivation_over_algebraic_extension (-γ.1) = -1 * exists_derivation_over_algebraic_extension γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem iterate_relation_of_nondegenerate (hL2 : nondegenerate_matrix_conditions) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hl : Sig_100 g M 𝒯)
    {Γ : Subgroup (GermExpressionBound g)} (hΓ : trace_span_of_paired_scalars g M ≤ Γ) {D : Set (WittCoordinateLift g)} (hD : D ⊆ exi_130 g) :
    mem_of_iterate_smul_relation Γ (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) D) = mem_of_iterate_smul_relation Γ D := by
  ext
  constructor
  · rintro ⟨γ, hγ, _, ⟨δ, hδ, τ, hτ, rfl⟩, rfl⟩
    exact ⟨γ * δ, mul_mem hγ (hΓ hδ), τ, hτ, (arithmetic_action_mul_1 hL2 γ δ (hD hτ)).symm⟩
  · rintro ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨γ, hγ, τ, ⟨1, one_mem _, τ, hτ, (arithmetic_action_one_eq_id hL2 τ).symm⟩, rfl⟩

private theorem orbit_of_closed_set (hL2 : nondegenerate_matrix_conditions) {M : ℕ} (hst : (trace_span_of_paired_scalars g M).FiniteIndex)
    (hinv : ∀ W, Closed_1 (level_function_space M) W → mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) W = W) (Γ : Subgroup (GermExpressionBound g))
    {W : Set (WittCoordinateLift g)} (hW : Closed_1 (level_function_space M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => arithmeticAction_1 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ exi_130 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ trace_span_of_paired_scalars g M, (fun τ => arithmeticAction_1 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ trace_span_of_paired_scalars g M, (fun τ => arithmeticAction_1 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨arithmeticAction_1 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show arithmeticAction_1 s.1 (arithmeticAction_1 (s⁻¹).1 τ) = τ
    rw [← arithmetic_action_mul_1 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, arithmetic_action_one_eq_id hL2]
  have := hst
  refine (Set.finite_range fun q : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M => (fun τ => arithmeticAction_1 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (trace_span_of_paired_scalars g M) γ
  refine ⟨(γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => arithmetic_action_mul_1 hL2 γ s (hWs hτ)

private theorem exists_trace_span_transform (hL2 : nondegenerate_matrix_conditions) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hl : Sig_100 g M 𝒯) {Γ : Subgroup (GermExpressionBound g)} (hΓ : trace_span_of_paired_scalars g M ≤ Γ) (S' : Set (WittCoordinateLift g)) :
    dyadic_derivation_condition Γ S' ↔ ∃ S, dyadic_derivation_condition (trace_span_of_paired_scalars g M) S ∧ S' = F.exists_nsmul_mem_lattice_span (fun (γ : GermExpressionBound g) τ => arithmeticAction_1 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, exists_uniform_specialization_bounds 𝔥 ⊆ exi_130 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, eva_108, rfl⟩
    exact ⟨mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥), ⟨𝔥, eva_108, rfl⟩, (iterate_relation_of_nondegenerate hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, eva_108, rfl⟩, rfl⟩
    exact ⟨𝔥, eva_108, iterate_relation_of_nondegenerate hL2 hl hΓ (hdom 𝔥)⟩

open PolynomialMatrix_4 PolynomialMatrix_4.U in
theorem theta_subspace_change_of_level (x : PolynomialMatrix_4.ThetaLevelHypotheses) (inv_seven_mem_valuation_subring : LieComparisonWitness) (exists_rational_intertwiner_of_weight_vanishing : extension_polynomial_relation_hypothesis) (differential_mem_sup : extension_multivariate_degree_condition) (nm : uniform_polynomial_bound_2) (int : intermediate_field_valuation_bound_6) {M M' : ℕ} (l : Ari_100 g M)
    (l' : Ari_100 g M') (d : M ∣ M') {W V' : Set (WittCoordinateLift g)} (hW : Sub M W) (hV : Closed_1 (level_function_space M') V' ∨ V' = W)
    (h : W ⊆ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) V') : ∃ W', Sub M' W' ∧ W' ⊆ V' ∧ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) W' = W ∧ mollify_support_and_fderiv M' W' = mollify_support_and_fderiv M W ∧
      transfer_definable_iff_from_distinguished_model M' W' = transfer_definable_iff_from_distinguished_model M W := by
  obtain ⟨a1, -, -, -, -, a2, -⟩ := x.binary_map_property_1 g M _ l.1
  obtain ⟨evr_100, -, blm_100, -, def_100, par_102, -⟩ := x.binary_map_property_1 g M' _ l'.1
  choose ι hι using (int g M M' l'.1.1 (dvd_trans (by norm_num) l.1.2.1) d).1
  have le : trace_span_of_paired_scalars g M' ≤ trace_span_of_paired_scalars g M := fun γ hγ => (a1 γ).2 fun τ hτ => ((evr_100 γ).1 hγ τ hτ).imp fun s hs =>
    ⟨hs.1, funext fun c => by rw [hι, hs.2, Pi.smul_apply, Pi.smul_apply, hι]⟩
  have st := SiegelGeometry.DifferentialMatrices.closed_set_reduction_of_signed_level x.matrix_nondegenerate x.binary_map_property_1 x.level_subgroup_1 inv_seven_mem_valuation_subring exists_rational_intertwiner_of_weight_vanishing differential_mem_sup nm g
  have m := x.siegel_finite_family g M' _ l'.1
  exact F.noetherian_reduction_of_finite_orbits (a := fun (γ : GermExpressionBound g) τ => arithmeticAction_1 γ.1 τ) x.symplectic_shift (x.siegel_finiteness _ _ _ _ _ m).1
    (fun τ hτ => ⟨arithmetic_action_one_eq_id x.matrix_nondegenerate τ, fun γ _ => ⟨matrix_action_mem_of_maps_le x.matrix_nondegenerate γ hτ, fun δ _ => arithmetic_action_mul_1 x.matrix_nondegenerate δ γ hτ⟩⟩)
    (fun W hW => ⟨orbit_of_closed_set x.matrix_nondegenerate blm_100 par_102 _ hW, fun γ _ => def_100 γ W hW⟩)
    (fun W => ((and_iff_left_of_imp (a2 W)).symm.trans (st M _ l.1 _ le_rfl W).symm).trans (st M' _ l'.1 _ le W))
    (fun S hS γ _ => (x.siegel_polynomial_condition_8 g M' _ l'.1).2.1 S hS γ) (exists_trace_span_transform x.matrix_nondegenerate l'.1 le)
    (x.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ m (x.siegel_polynomial_condition g M' _ l'.1 l'.2)).1 hW hV h

open PolynomialMatrix_4 PolynomialMatrix_4.U in
theorem _root_.PolynomialMatrix_4.U.multivariate_polynomial_condition_14.reindex_bounded_family (x : PolynomialMatrix_4.ThetaLevelHypotheses) (inv_seven_mem_valuation_subring : LieComparisonWitness) (exists_rational_intertwiner_of_weight_vanishing : extension_polynomial_relation_hypothesis) (differential_mem_sup : extension_multivariate_degree_condition) (nm : uniform_polynomial_bound_2) : polynomial_condition_of_valuation :=
  fun int g M _ V l l' d hV => (theta_subspace_change_of_level x inv_seven_mem_valuation_subring exists_rational_intertwiner_of_weight_vanishing differential_mem_sup nm int l l' d hV (.inr rfl)
    ((x.binary_map_property_1 g M _ l.1).2.2.2.2.2.1 V hV.1).ge).imp fun _ h => ⟨h.1, h.2.2⟩

end SiegelGeometry.DifferentialMatrices
