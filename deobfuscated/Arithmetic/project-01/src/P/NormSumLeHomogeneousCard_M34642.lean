module

public import P.SqLeSumNormPowSq_M04517

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {Q : GradedOperatorExpansion a}

def norm_sum_le_homogeneous_card (Q : GradedOperatorExpansion a) (B : GermExpressionBound p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (IndependentSum Q B)

variable {B B' C : GermExpressionBound p} {ξ : M.F} {d : finite_coordinate_space p}
theorem independent_homogeneous_sum (Q : GradedOperatorExpansion a) (B : GermExpressionBound p) [FiniteDimensional (ZMod p) B] : IndependentSum Q B (norm_sum_le_homogeneous_card Q B) :=
  Classical.epsilon_spec (exists_bounded_span_polynomial Q B)

variable (hQ : Q.uniform_number_field_property_2)
include hQ
theorem subspace_weight_bot : norm_sum_le_homogeneous_card Q ⊥ = 0 := (independent_homogeneous_sum Q ⊥).plane_interpolation_bound hQ .bot
theorem filtration_sup_decomposition [FiniteDimensional (ZMod p) B] (hd : d ∉ B) : norm_sum_le_homogeneous_card Q (exists_branched_fibers_and_pullback d ⊔ B) = Q.F d ⊞₂ norm_sum_le_homogeneous_card Q B :=
  (independent_homogeneous_sum Q _).plane_interpolation_bound hQ ((independent_homogeneous_sum Q B).step hd)
theorem norm_sum_pullback_eq (hd : d ≠ 0) : norm_sum_le_homogeneous_card Q (exists_branched_fibers_and_pullback d) = Q.F d := by
  simpa [subspace_weight_bot hQ] using filtration_sup_decomposition hQ (B := ⊥) (d := d) (by simpa using hd)
theorem subspace_weight_map (g : residue_linear_subgroup p) (B : GermExpressionBound p) [FiniteDimensional (ZMod p) B] :
    a.adjoint_sub_eq_smul_imaginary_unit g (norm_sum_le_homogeneous_card Q B) = norm_sum_le_homogeneous_card Q (B.map g.1.toLinearMap) := ((independent_homogeneous_sum Q B).map g).plane_interpolation_bound hQ (independent_homogeneous_sum Q _)
theorem quadratic_rank_identity (B : GermExpressionBound p) [FiniteDimensional (ZMod p) B] : isi_100 (norm_sum_le_homogeneous_card Q B) ^ 2 = sq_le_sum_norm_pow_sq Q * finrank (ZMod p) B :=
  (independent_homogeneous_sum Q B).norm_sq_eq_step_sum hQ
theorem pairing_sub_rank_le [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ matrix_family_bilinear_form ξ (Q.F u)) :
    matrix_family_bilinear_form ξ (norm_sum_le_homogeneous_card Q C) - t * finrank (ZMod p) C ≤ matrix_family_bilinear_form ξ (norm_sum_le_homogeneous_card Q B) - t * finrank (ZMod p) B := by
  refine subspace_induction (P := fun D => _ ≤ matrix_family_bilinear_form ξ (norm_sum_le_homogeneous_card Q D) - t * finrank (ZMod p) D) le le_rfl
    fun D d hD hd hd' ih => ?_
  have := finiteDimensional_of_le hD
  rw [filtration_sup_decomposition hQ hd', finrank_sup_span_singleton_2 hd']
  linarith [pairing_box_add_of_opposite ξ (Q.F d) (norm_sum_le_homogeneous_card Q D), ht d hd (coe_ne_zero_of_not_mem_prime_2 hd')]
theorem homogeneous_card_eq_rank_mul [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    matrix_family_bilinear_form (norm_sum_le_homogeneous_card Q C) (norm_sum_le_homogeneous_card Q B) = sq_le_sum_norm_pow_sq Q * finrank (ZMod p) C := by
  have := finiteDimensional_of_le le
  have lines := (independent_homogeneous_sum Q B).sq_norm_le_bilinear_form hQ
  have up := pairing_sub_rank_le hQ le lines
  rw [pairing_self_eq_norm_sq, quadratic_rank_identity hQ] at up
  rw [matrix_family_pairing_comm]
  exact le_antisymm (by linarith) ((independent_homogeneous_sum Q C).distance_square_lower_bound fun u hu => lines u (le hu))
theorem bilinear_form_norm_sums [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B) (le' : C ≤ B') :
    sq_le_sum_norm_pow_sq Q * finrank (ZMod p) C ≤ matrix_family_bilinear_form (norm_sum_le_homogeneous_card Q B) (norm_sum_le_homogeneous_card Q B') := by
  have up := pairing_sub_rank_le hQ le' (t := 0) fun u _ hu => matrix_family_pairing_comm (Q.F u) _ ▸ (independent_homogeneous_sum Q B).bilinear_form_nonneg_1 hu
  rw [matrix_family_pairing_comm, homogeneous_card_eq_rank_mul hQ le] at up
  linarith
theorem generated_subspace_matrix_condition {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ i, Mri_100.weighted_witt_matrix_condition n n' (Q.F (e p i))) (s : Finset ℕ) :
    Mri_100.weighted_witt_matrix_condition n n' (norm_sum_le_homogeneous_card Q (exists_geometric_bound_of_generators p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [generator_span_empty, subspace_weight_bot hQ]; exact h.weighted_condition_iff_elimination.2 (vanishes_iff_of_homogeneous_elimination _ _)
  | insert i s hi ih =>
    rw [generator_span_insert, filtration_sup_decomposition hQ (mt generator_mem_iff.1 hi)]
    exact h.weighted_matrix_condition_add_2 (hk i) ih

omit hQ in
theorem local_height_of_equivariant_expansion {G : EquivariantVectorCovectorFamily a} (h : Q.equivariant_expansion_condition G) (i : ℕ) : G.local_height_condition_on_valuation_subring 0 (Q.F (e p i)) := by
  obtain rfl | hi := eq_or_ne i 0
  · exact h.1
  have fix : Equiv.swap 1 i 0 = 0 := Equiv.swap_apply_of_ne_of_ne zero_ne_one hi.symm
  have exists_full_root_presentation := (map_weighted_matrix_condition (a.hom (residue_elementary_transform p 1 i)) (a.eta_100 _ Unit)).2 h.2
  rw [← AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, ← AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, ← AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, G.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), G.dual_equivariant _ _ (coordinate_functional_condition 0),
    Q.equivariant_on_nonzero _ _ (exponent_ne_zero_1 1)] at exists_full_root_presentation
  have form : chart_action_reindex (residue_elementary_transform p 1 i) (indexed_coordinate_functional p 0) = indexed_coordinate_functional p 0 := by rw [residue_elementary_transform, chart_action_perm, fix]
  rw [chart_action_reindex] at form
  rwa [form, residue_elementary_transform, measure_relation_eq, measure_relation_eq, fix, Equiv.swap_apply_left] at exists_full_root_presentation

end Ari_102.PrimeLocalAnalysis.Top
