import P.AffineRatioCoverBounds_M31453
import P.AgreeOnAdjoin_M18424

noncomputable section
namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IntermediateField Module

open Classical in
theorem analytic_bound_of_moment_tests (_h : MomentTestBounds) : analytic_regularity_condition_8 := by
  intro K L _ _ _ _ _ _ x tr
  have := finite_dimensional_adjoin_transcendental tr
  have : CharZero K⟮x⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨d, exists_normalized_moment_derivative⟩ := weighted_submodule_valuation_condition (k := K) tr
  have hd : d ≠ 0 := fun e => by simp [e] at exists_normalized_moment_derivative
  obtain ⟨C, hC⟩ := exists_frame_of_nonzero_derivation hd
  have deg := (hC.iff_exists_bounded_block_data hd).finrank_adjoin_le_card_of_galois_labels.1
  refine ⟨(C.support.filter fun P => P.1 x ≤ 1).image fun P => P.ev x, fun T A hA => ?_⟩
  have coordinate_row_pairing := RamificationIndex.sum_over_zeros_and_poles tr hd exists_normalized_moment_derivative hC T A hA
  have split : C.degree = ∑ P ∈ A, C P + ∑ P ∈ C.support \ A, C P := by
    rw [Finsupp.degree_apply, ← Finset.sum_inter_add_sum_sdiff C.support A]
    congr 1
    exact Finset.sum_subset Finset.inter_subset_right fun P hA hP =>
      Finsupp.notMem_support_iff.1 fun h => hP (Finset.mem_inter.2 ⟨h, hA⟩)
  have fin : ∀ P ∉ A, P.1 x ≤ 1 := fun P hP => not_lt.1 fun c => hP ((hA P).2 (.inl c))
  have nn : ∀ P ∈ C.support \ A, 0 ≤ C P := fun P hP => by
    rw [RamificationIndex.frame_valuation_eq_index_sub_one hd exists_normalized_moment_derivative tr hC]
    have := RamificationIndex.local_index_pos_of_transcendental tr (fin P (Finset.mem_sdiff.1 hP).2)
    omega
  refine ⟨by linarith [Finset.sum_nonneg nn], fun h0 => ?_⟩
  have z : ∑ P ∈ C.support \ A, C P = 0 := Finset.sum_eq_zero fun P hP => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hP
    exact absurd ((hA P).2 (.inr (h0 (Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨h1, fin P h2⟩, rfl⟩)))) h2
  linarith

end w_arith.UniformTestBounds
