module

public import P.SqLeSumNormPowSq_M04517

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
  {Q : GradedOperatorExpansion a}
def norm_sum_le_homogeneous_card (Q : GradedOperatorExpansion a) (B : GermExpressionBound p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (IndependentSum Q B)

variable {B B' C : GermExpressionBound p} {ξ : M.F} {d : finite_coordinate_space p}
theorem independent_homogeneous_sum (Q : GradedOperatorExpansion a) (B : GermExpressionBound p) [FiniteDimensional (ZMod p) B] : IndependentSum Q B (norm_sum_le_homogeneous_card Q B) :=
  Classical.epsilon_spec (exists_bounded_span_polynomial Q B)

variable (hQ : Q.uniform_number_field_property_2)
include hQ
theorem subspace_weight_bot : norm_sum_le_homogeneous_card Q ⊥ = 0 := (independent_homogeneous_sum Q ⊥).plane_interpolation_bound hQ .bot
theorem filtration_sup_decomposition [FiniteDimensional (ZMod p) B] (hd : d ∉ B) :
    norm_sum_le_homogeneous_card Q (exists_branched_fibers_and_pullback d ⊔ B) = Q.F d ⊞₂ norm_sum_le_homogeneous_card Q B := by
  exact (independent_homogeneous_sum Q _).plane_interpolation_bound hQ ((independent_homogeneous_sum Q B).step hd)
theorem norm_sum_pullback_eq (hd : d ≠ 0) : norm_sum_le_homogeneous_card Q (exists_branched_fibers_and_pullback d) = Q.F d := by
  simpa [subspace_weight_bot hQ] using filtration_sup_decomposition hQ (B := ⊥) (by simpa using hd)
theorem subspace_weight_map (g : residue_linear_subgroup p) (B : GermExpressionBound p) [FiniteDimensional (ZMod p) B] :
    a.adjoint_sub_eq_smul_imaginary_unit g (norm_sum_le_homogeneous_card Q B) = norm_sum_le_homogeneous_card Q (B.map g.1.toLinearMap) := by
  exact ((independent_homogeneous_sum Q B).map g).plane_interpolation_bound hQ (independent_homogeneous_sum Q _)
theorem quadratic_rank_identity (B : GermExpressionBound p) [FiniteDimensional (ZMod p) B] :
    isi_100 (norm_sum_le_homogeneous_card Q B) ^ 2 = sq_le_sum_norm_pow_sq Q * finrank (ZMod p) B := (independent_homogeneous_sum Q B).norm_sq_eq_step_sum hQ
theorem pairing_sub_rank_le [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ}
    (ht : ∀ u ∈ B, u ≠ 0 → t ≤ matrix_family_bilinear_form ξ (Q.F u)) :
    matrix_family_bilinear_form ξ (norm_sum_le_homogeneous_card Q C) - t * finrank (ZMod p) C ≤ matrix_family_bilinear_form ξ (norm_sum_le_homogeneous_card Q B) - t * finrank (ZMod p) B := by
  refine subspace_induction (P := fun D => matrix_family_bilinear_form ξ (norm_sum_le_homogeneous_card Q C) - t * finrank (ZMod p) C ≤
    matrix_family_bilinear_form ξ (norm_sum_le_homogeneous_card Q D) - t * finrank (ZMod p) D) le le_rfl fun D d int_104 h_le_1636 cartan_type_d_apply ih => ?_
  have := Submodule.finiteDimensional_of_le int_104
  rw [filtration_sup_decomposition hQ cartan_type_d_apply, finrank_sup_span_singleton_2 cartan_type_d_apply]
  linarith [pairing_box_add_of_opposite ξ (Q.F d) (norm_sum_le_homogeneous_card Q D), ht d h_le_1636 (coe_ne_zero_of_not_mem_prime_2 cartan_type_d_apply)]
theorem homogeneous_card_eq_rank_mul [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    matrix_family_bilinear_form (norm_sum_le_homogeneous_card Q C) (norm_sum_le_homogeneous_card Q B) = sq_le_sum_norm_pow_sq Q * finrank (ZMod p) C := by
  have := Submodule.finiteDimensional_of_le le
  have lines := (independent_homogeneous_sum Q B).sq_norm_le_bilinear_form hQ
  have up := pairing_sub_rank_le hQ le lines
  rw [pairing_self_eq_norm_sq, quadratic_rank_identity hQ, sub_self] at up
  linarith [(independent_homogeneous_sum Q C).distance_square_lower_bound fun u hu u0 => lines u (le hu) u0, matrix_family_pairing_comm (norm_sum_le_homogeneous_card Q C) (norm_sum_le_homogeneous_card Q B)]
theorem bilinear_form_norm_sums [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B)
    (le' : C ≤ B') : sq_le_sum_norm_pow_sq Q * finrank (ZMod p) C ≤ matrix_family_bilinear_form (norm_sum_le_homogeneous_card Q B) (norm_sum_le_homogeneous_card Q B') := by
  have h := pairing_sub_rank_le hQ le' (ξ := norm_sum_le_homogeneous_card Q B) (t := 0) fun u _ u0 =>
    (matrix_family_pairing_comm _ _).trans_ge ((independent_homogeneous_sum Q B).bilinear_form_nonneg_1 u0)
  linarith [homogeneous_card_eq_rank_mul hQ le, matrix_family_pairing_comm (norm_sum_le_homogeneous_card Q C) (norm_sum_le_homogeneous_card Q B)]
theorem generated_subspace_matrix_condition {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ i, Mri_100.weighted_witt_matrix_condition n n' (Q.F (e p i)))
    (s : Finset ℕ) : Mri_100.weighted_witt_matrix_condition n n' (norm_sum_le_homogeneous_card Q (exists_geometric_bound_of_generators p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [generator_span_empty, subspace_weight_bot hQ]; exact (h.filtration_split_iff _).2 (vanishes_iff_of_homogeneous_elimination _ _)
  | insert i s hi ih =>
    rw [generator_span_insert, filtration_sup_decomposition hQ (generator_mem_iff.not.2 hi)]
    exact (h.filtration_split_iff _).2 (HomogeneousEliminationData.box h ((h.filtration_split_iff _).1 (hk i)) ((h.filtration_split_iff _).1 ih))
omit hQ in
theorem local_height_of_equivariant_expansion {G : EquivariantVectorCovectorFamily a} (h : Q.equivariant_expansion_condition G) (i : ℕ) : G.local_height_condition_on_valuation_subring 0 (Q.F (e p i)) := by
  obtain hi | hi := lt_or_ge i 2
  · interval_cases i; exacts [h.1, h.2]
  let g := residue_elementary_transform p 1 i
  have ⟨e0, s0⟩ : g.1 (e p 0) = e p 0 ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = indexed_coordinate_functional p 0 := by
    simp [g, residue_elementary_transform, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega : 0 ≠ i)]
  rw [chart_action_reindex] at s0
  have e1 : g.1 (e p 1) = e p i := by simp [g, residue_elementary_transform]
  change Mri_100.weighted_witt_matrix_condition (G.F (e p 0)) (G.H (indexed_coordinate_functional p 0)) _
  rw [← e0, ← s0, ← e1, ← G.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), ← G.dual_equivariant g _ (coordinate_functional_condition 0),
    ← Q.equivariant_on_nonzero g _ (exponent_ne_zero_1 1)]
  exact (map_weighted_matrix_condition _ _).2 h.2

end Ari_102.PrimeLocalAnalysis.Top
