module
public import P.BasisCardPos_M08997
public import P.DomainMul_M02695
public import P.LatticeProductComparison_M66684
public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.ImageTopEqPower_M50779
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.MatrixMulActionEqCompApply_M68111
public import P.PermutationMatrixAction_M72056
public import P.ExtensionSumIndexSubmodule_M48186

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

section Cut
variable {R O : Type} [CommRing R] [CommRing O] [Module R O] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D R O) (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem projection_matrix_sum_prod_reindex : derivation_frame_base_change b ((left_projection_matrix κ κ').map (Int.castRingHom O)) =
    ((left_projection_matrix (κ × D) (κ' × D)).map (Int.castRingHom R)).submatrix id (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · by_cases hk : j = k <;> by_cases hc : c = a <;> simp [derivation_frame_base_change, left_projection_matrix, hk, hc, Finsupp.single_apply]
  · simp [derivation_frame_base_change, left_projection_matrix]

theorem base_change_left_projection : derivation_frame_base_change b ((left_projection_matrix κ κ').map (Int.castRingHom O)) =
    (left_projection_matrix (κ × D) (κ' × D)).map (Int.castRingHom R) * reindexing_matrix R (Equiv.sumProdDistrib κ κ' D) := by
  rw [projection_matrix_sum_prod_reindex]
  ext x y
  simp [Matrix.mul_apply, reindexing_matrix]

theorem base_change_right_inclusion : derivation_frame_base_change b ((inr_matrix κ κ').map (Int.castRingHom O)) =
    reindexing_matrix R (Equiv.sumProdDistrib κ κ' D).symm * (inr_matrix (κ × D) (κ' × D)).map (Int.castRingHom R) := by
  ext ⟨j, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, c))]
  · rcases j with j | j
    · simp [derivation_frame_base_change, inr_matrix, reindexing_matrix]
    · by_cases hk : j = k <;> by_cases hc : c = a <;>
        simp [derivation_frame_base_change, inr_matrix, reindexing_matrix, hk, hc, Finsupp.single_apply, @eq_comm _ k]
  · intro m _ hm
    simp [inr_matrix, hm]
  · simp

end Cut

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem card_domain_pos : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem card_mul_log_identity (n : ℕ) :
    scaled_observable_preserves_invariant_tensors (n * Fintype.card h.D) = Fintype.card h.D * (scaled_observable_preserves_invariant_tensors n + n * Real.log (Fintype.card h.D)) := by
  have hd := h.card_domain_pos
  unfold scaled_observable_preserves_invariant_tensors
  push_cast
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (2 : ℝ) * (n * Fintype.card h.D) = (2 * n) * Fintype.card h.D by ring,
      Real.log_mul (by positivity) hd.ne']
    ring

theorem frame_base_change_eq_cast {m n : Type} (t : Matrix m n (𝓞 L)) : derivation_frame_base_change h.b (toF t) = cast_int_matrix ℚ (derivation_frame_base_change h.ω t) :=
  derivation_frame_map_cast h.ω h.b h.b_eq t

theorem finite_statistic_ext (U : h.A.M.Sub κ) (hU : h.A.GeneratedSublattice U) : h.finite_model_statistic (h.ext κ U) = h.deg.deg U := by
  have hd := h.card_domain_pos
  unfold finite_model_statistic
  rw [h.ext_of_sum_coordinates, h.deg.degree_product_eq_sum (fun _ => hU), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem sublattice_weight_top : h.finite_model_statistic (⊤ : h.W.M.Sub κ) = 0 := by
  unfold finite_model_statistic
  rw [map_top, h.deg.degree_top_1, zero_div]

theorem submodule_measure_bot : h.finite_model_statistic (⊥ : h.W.M.Sub κ) = 0 := by
  unfold finite_model_statistic
  rw [map_bot, h.deg.degree_bound_of_coordinates_mem, zero_div]

theorem statistic_weighted_sum (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.GeneratedSublattice (U j)) :
    h.finite_model_statistic (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, h.finite_model_statistic (U j) :=
  GaloisInvariants_1.statistic_weighted_sum h U hU

theorem corrected_statistic_le_inr_statistic_add_error (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.GeneratedSublattice S) :
    h.finite_model_statistic S + h.A.local_component_lifting (derivation_frame_base_change h.ω (toPol_101 (left_projection_matrix κ κ'))) (h.e (κ ⊕ κ') S) / Fintype.card h.D -
        Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.finite_model_statistic (S.exi_108 ((inr_matrix κ κ').map (Int.castRingHom L))) +
        h.finite_model_statistic (S.map ((left_projection_matrix κ κ').map (Int.castRingHom L))) := by
  have hd := h.card_domain_pos
  have hw := h.generated_sublattice_restrict_scalars S hS
  have hpq : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β),
      reindexing_matrix ℚ f * reindexing_matrix ℚ f.symm = 1 := by
    intro α β _ _ _ _ f
    ext k k'
    simp only [Matrix.mul_apply, reindexing_matrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (f.symm k')]
    · simp [eq_comm]
    · intro i _ hi
      have : f.symm k' ≠ i := fun e => hi e.symm
      simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
    · simp
  set σ := Equiv.sumProdDistrib κ κ' h.D
  set T : h.A.M.Sub (κ × h.D ⊕ κ' × h.D) := DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes σ (h.e (κ ⊕ κ') S) with h_arg_14208
  have hT : h.A.GeneratedSublattice T := DenseRationalPlaceSystem.generated_sublattice_map_2 _ hw
  have key := h.deg.cut T hT
  have e1 : h.deg.deg T = h.deg.deg (h.e (κ ⊕ κ') S) := h.deg.reindex σ _ hw
  have hme_102 : T = (h.e (κ ⊕ κ') S).exi_108 (reindexing_matrix ℚ σ.symm) :=
    int_102.Sub.map_eq_comap_of_inverse_2 (hpq σ) (by simpa using hpq σ.symm) _
  have e2 : h.A.local_component_lifting (left_projection_matrix (κ × h.D) (κ' × h.D)) T = h.A.local_component_lifting (derivation_frame_base_change h.ω (toPol_101 (left_projection_matrix κ κ'))) (h.e (κ ⊕ κ') S) := by
    rw [projection_matrix_sum_prod_reindex h.ω κ κ', ← FiniteMatrixWeights.local_lift_reindex σ (Equiv.refl _)]
    congr 1
    ext x y
    simp [Matrix.submatrix_apply, σ]
  have spe_100 : h.e κ' (S.exi_108 ((inr_matrix κ κ').map (Int.castRingHom L))) = DenseRationalPlaceSystem.flat T := by
    rw [h.matrix_subspace_compatibility, base_change_right_inclusion h.b κ κ', hme_102]
    show _ = int_102.Sub.exi_108 (cast_int_matrix ℚ (inr_matrix (κ × h.D) (κ' × h.D))) (int_102.Sub.exi_108 (reindexing_matrix ℚ σ.symm) _)
    rw [int_102.Sub.matrix_pullback_comp]
    rfl
  have finite_prime_condition_of_max_valuation_diff : h.e κ (S.map ((left_projection_matrix κ κ').map (Int.castRingHom L))) = DenseRationalPlaceSystem.height_bound_of_log_estimate T := by
    rw [h.e_map, base_change_left_projection h.b κ κ', h_arg_14208]
    show _ = int_102.Sub.map (cast_int_matrix ℚ (left_projection_matrix (κ × h.D) (κ' × h.D))) (int_102.Sub.map (reindexing_matrix ℚ σ) _)
    rw [int_102.Sub.ring_map_comp_compatible]
    rfl
  rw [e1, e2] at key
  simp only [Fintype.card_sum, Fintype.card_prod] at key ⊢
  unfold finite_model_statistic
  rw [spe_100, finite_prime_condition_of_max_valuation_diff]
  rw [show ((Fintype.card κ + Fintype.card κ' : ℕ) : ℝ) * Real.log 2 =
    ((Fintype.card κ * Fintype.card h.D + Fintype.card κ' * Fintype.card h.D : ℕ) : ℝ) * Real.log 2 /
      Fintype.card h.D by push_cast; field_simp]
  rw [← add_div, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hd]
  exact key

theorem finite_model_map_estimate (S : h.W.M.Sub κ) (hS : h.W.GeneratedSublattice S) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 0 < N)
    (ht : rational_matrix_height_bound (derivation_frame_base_change h.b (toF t)) N) :
    h.finite_model_statistic S - h.finite_model_statistic (S ⊓ (⊥ : h.W.M.Sub κ').exi_108 (toF t)) - h.finite_model_statistic (S.map (toF t)) +
        h.A.local_component_lifting (derivation_frame_base_change h.ω t) (h.e κ S) / Fintype.card h.D ≤
      Fin_101.eta_100 (S.map (toF t)) * Real.log N + 2 * scaled_observable_preserves_invariant_tensors (Fintype.card κ + Fintype.card κ') +
        2 * (Fintype.card κ + Fintype.card κ') * Real.log (Fintype.card h.D) := by
  have hd := h.card_domain_pos
  have hw := h.generated_sublattice_restrict_scalars S hS
  have e1 : h.e κ (S ⊓ (⊥ : h.W.M.Sub κ').exi_108 (toF t)) =
      h.e κ S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ (derivation_frame_base_change h.ω t)) ⊥ := by
    rw [map_inf, h.matrix_subspace_compatibility, map_bot, h.frame_base_change_eq_cast]
  have e2 : h.e κ' (S.map (toF t)) = int_102.Sub.map (cast_int_matrix ℚ (derivation_frame_base_change h.ω t)) (h.e κ S) := by
    rw [h.e_map, h.frame_base_change_eq_cast]
  have key := h.deg.matrix_weight_le_rank_bound hw hN ht
  rw [h.frame_base_change_eq_cast t, h.deg.density_cast_int_matrix hw] at key
  unfold SubspaceDegree.compact_chart_density_gluing at key
  simp only [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, DenseRationalPlaceSystem.local_bound_matrix_image] at key
  rw [← e1, ← e2, h.rank_map_eq_card_mul, Fintype.card_prod, Fintype.card_prod, ← add_mul, h.card_mul_log_identity] at key
  unfold finite_model_statistic
  rw [div_sub_div_same, div_sub_div_same, ← add_div, div_le_iff₀ hd]
  refine key.trans (le_of_eq (by push_cast; ring))

theorem model_statistic_local_sum_bound (S S' : h.W.M.Sub κ) (hS : h.W.GeneratedSublattice S) (hS' : h.W.GeneratedSublattice S') :
    h.finite_model_statistic S + h.finite_model_statistic S' +
        (∑' ℓ : Nat.Primes, Real.log ℓ * h.A.prime_local_discrepancy ℓ (h.e κ S) (h.e κ S')) / Fintype.card h.D -
        4 * Fintype.card κ ≤
      h.finite_model_statistic (S ⊔ S') + h.finite_model_statistic (S ⊓ S') := by
  have hd := h.card_domain_pos
  have key := h.deg.generated_sup_and_bound (h.generated_sublattice_restrict_scalars S hS) (h.generated_sublattice_restrict_scalars S' hS')
  rw [← map_sup, ← map_inf, Fintype.card_prod] at key
  push_cast at key
  unfold finite_model_statistic
  have commutator_of_weight_vector := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) + h.deg.deg (h.e κ S') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * h.A.prime_local_discrepancy ℓ (h.e κ S) (h.e κ S') -
          4 * (Fintype.card κ * Fintype.card h.D)) / Fintype.card h.D := by
        rw [eq_div_iff hd.ne']
        simp only [sub_mul, add_mul, div_mul_cancel₀ _ hd.ne']
        ring
    _ ≤ _ := commutator_of_weight_vector
    _ = _ := by rw [add_div]

theorem log_card_error_lower_bound (NondegenerateAdjointRepresentation : h.W.M.Sub κ') (h_le_3234 : h.W.GeneratedSublattice NondegenerateAdjointRepresentation) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 1 ≤ N)
    (ht : rational_matrix_height_bound (derivation_frame_base_change h.b (toF t)) N) :
    h.finite_model_statistic NondegenerateAdjointRepresentation - (Fintype.card κ' * Real.log N + 3 * scaled_observable_preserves_invariant_tensors (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) ≤
      h.finite_model_statistic (NondegenerateAdjointRepresentation.exi_108 (toF t)) := by
  have hd := h.card_domain_pos
  have hw := h.generated_sublattice_restrict_scalars NondegenerateAdjointRepresentation h_le_3234
  have ht' : rational_matrix_height_bound (cast_int_matrix ℚ (derivation_frame_base_change h.ω t)) N := by rw [← h.frame_base_change_eq_cast]; exact ht
  have hc : h.e κ (NondegenerateAdjointRepresentation.exi_108 (toF t)) = (h.e κ' NondegenerateAdjointRepresentation).exi_108 (cast_int_matrix ℚ (derivation_frame_base_change h.ω t)) := by
    rw [h.matrix_subspace_compatibility, h.frame_base_change_eq_cast]
  have h_loc_2541 := h.deg.nonpos _ (DenseRationalPlaceSystem.generated_sublattice_map_2 (cast_int_matrix ℚ (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (derivation_frame_base_change h.ω t)))
    (DenseRationalPlaceSystem.generated_sublattice_combine (DenseRationalPlaceSystem.generated_sublattice_top_1 (A := h.A) (ι := κ × h.D)) hw))
  have hm : scaled_observable_preserves_invariant_tensors (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (scaled_observable_preserves_invariant_tensors (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.card_mul_log_identity]
  have key := PrimeMatrixMethods.sublattice_prime_weight_bound (t := derivation_frame_base_change h.ω t) (d := h.deg) (ν := DenseRationalPlaceSystem.LocalDivisorSpaces.triv h.A) hw hN ht' ∅
    (Finset.disjoint_empty_left _)
  simp only [h.deg.trivial_divisor_degree, PrimeMatrixMethods.height_margin_inequality, Finset.sum_empty, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, DenseRationalPlaceSystem.is_big_o_finset_sum,
    Fintype.card_prod] at key h_loc_2541
  rw [hm] at key
  push_cast at key
  unfold finite_model_statistic
  rw [hc, le_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, h_loc_2541]

theorem model_statistic_matrix_height_bound (NondegenerateAdjointRepresentation : h.W.M.Sub κ') (h_le_3234 : h.W.GeneratedSublattice NondegenerateAdjointRepresentation) (t : Matrix κ' κ (𝓞 L)) {N : ℝ}
    (hN : 1 ≤ N) (ht : rational_matrix_height_bound (derivation_frame_base_change h.b (toF t)) N) (s : Finset Nat.Primes) :
    (∑ ℓ ∈ s, Real.log ℓ * h.A.prime_subspace_weight ℓ (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (derivation_frame_base_change h.ω t)) (int_102.Sub.sum_index_submodule ⊤ (h.e κ' NondegenerateAdjointRepresentation))) /
        Fintype.card h.D ≤
      -h.finite_model_statistic NondegenerateAdjointRepresentation + (Fintype.card κ' * Real.log N + 3 * scaled_observable_preserves_invariant_tensors (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
  have hd := h.card_domain_pos
  have hw := h.generated_sublattice_restrict_scalars NondegenerateAdjointRepresentation h_le_3234
  have ht' : rational_matrix_height_bound (cast_int_matrix ℚ (derivation_frame_base_change h.ω t)) N := by rw [← h.frame_base_change_eq_cast]; exact ht
  have hc : h.e κ (NondegenerateAdjointRepresentation.exi_108 (toF t)) = (h.e κ' NondegenerateAdjointRepresentation).exi_108 (cast_int_matrix ℚ (derivation_frame_base_change h.ω t)) := by
    rw [h.matrix_subspace_compatibility, h.frame_base_change_eq_cast]
  have h_loc_2541 := h.deg.nonpos _ (DenseRationalPlaceSystem.generated_sublattice_map_2 (cast_int_matrix ℚ (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (derivation_frame_base_change h.ω t)))
    (DenseRationalPlaceSystem.generated_sublattice_combine (DenseRationalPlaceSystem.generated_sublattice_top_1 (A := h.A) (ι := κ × h.D)) hw))
  have hm : scaled_observable_preserves_invariant_tensors (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (scaled_observable_preserves_invariant_tensors (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.card_mul_log_identity]
  have h_loc_8932 := h.deg.nonpos _ (DenseRationalPlaceSystem.generated_sublattice_comap (cast_int_matrix ℚ (derivation_frame_base_change h.ω t)) hw)
  have key := PrimeMatrixMethods.sublattice_prime_weight_bound (t := derivation_frame_base_change h.ω t) (d := h.deg) (ν := DenseRationalPlaceSystem.LocalDivisorSpaces.triv h.A) hw hN ht' s
    (Finset.disjoint_empty_right _)
  simp only [h.deg.trivial_divisor_degree, PrimeMatrixMethods.height_margin_inequality, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, DenseRationalPlaceSystem.is_big_o_finset_sum, Fintype.card_prod] at key h_loc_2541
  rw [hm] at key
  push_cast at key
  unfold finite_model_statistic
  rw [div_le_iff₀ hd, add_mul, neg_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, h_loc_2541, h_loc_8932]

end Ext

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem discrepancy_sub_card_le_statistic (S S' : h.W.M.Sub κ) (hS : h.W.GeneratedSublattice S) (hS' : h.W.GeneratedSublattice S') (s : Finset (PadicComplexValuation L)) :
    h.finite_model_statistic S + h.finite_model_statistic S' + ∑ p ∈ s, h.log_place_weight p * ((h.eval_sum_elim_eq_algebra_map_mul p).prime_local_discrepancy S S').toReal - 4 * Fintype.card κ ≤
      h.finite_model_statistic (S ⊔ S') + h.finite_model_statistic (S ⊓ S') := by
  have shifted_commutator_sandwich_eq_zero := h.toExt.model_statistic_local_sum_bound S S' hS hS'
  have mul_106 := GaloisTower_1.sum_prime_discrepancy h S S' hS hS' s
  linarith

end MaskedCoefficientBounds

end com_125.Field
