module
public import P.AdjoinEqTopOfConsecutiveOrders_M84330

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation.IntermediateNumberFields_2
open NumberField MvPolynomial HomogeneousCoefficientSystem Pointwise
variable (S : SmoothHomogeneousPresentation) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem const_self_1 (c : S.G.FieldValuedPoint S.E) : S.const S.E c = c := by
  have := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (FieldValuedPoint.base_change_compatible_rep c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact FieldValuedPoint.BaseChangeCompatibility.ext this (FieldValuedPoint.base_change_compatible_rep c)

private theorem witt_hom_map_const (f : K →ₐ[S.E] L) (c : S.G.FieldValuedPoint S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K c) = S.const L c := by
  unfold SmoothHomogeneousPresentation.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.ring_map_comp_compatible, e]

private theorem witt_lift_map_id (P : S.G.FieldValuedPoint K) : S.G.map S.homogeneous ((AlgHom.id S.E K).restrictScalars S.k) P = P :=
  FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ (FieldValuedPoint.base_change_compatible_rep P)) (FieldValuedPoint.base_change_compatible_rep P)

theorem witt_polynomials_add_const (P : S.G.FieldValuedPoint K) (b : S.G.FieldValuedPoint S.E) : S.binary_witt_polynomials (P + S.const K b) = b +ᵥ S.binary_witt_polynomials P := by
  ext p
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · intro hp
    have := IntermediateNumberFields.specialises_add_const S hp (-b)
    have e1 : P + S.const K b + S.const K (-b) = P := by rw [map_neg, add_neg_cancel_right]
    have e2 : p + S.const S.E (-b) = -b + p := by rw [const_self_1, add_comm]
    rw [e1, e2] at this
    exact this
  · intro hp
    have := IntermediateNumberFields.specialises_add_const S hp b
    have e : -b + p + S.const S.E b = p := by rw [const_self_1]; abel
    rw [e] at this
    exact this

private theorem aeval_mem_of_range_subset (F : IntermediateField S.E K) {n : Type} (v : n → K) (wed_100 : ∀ s, v s ∈ F)
    (p : MvPolynomial n S.k) : aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (wed_100 i)

private theorem adjoin_coordinates_le {Q : S.G.FieldValuedPoint K} {x ξ : Fin (S.r + 1) → K} (hx : Q.BaseChangeCompatibility x)
    (c : S.G.FieldValuedPoint S.E) {b : Fin (S.r + 1)} (hξ : (Q - S.const K c).BaseChangeCompatibility ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) ≤ IntermediateField.adjoin S.E (Set.range x) := by
  let F := IntermediateField.adjoin S.E (Set.range x)
  have hc := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (FieldValuedPoint.base_change_compatible_rep c)
  obtain ⟨j, l, hjl⟩ := S.G.complete K Q (S.const K c) _ _ hx hc
  let w := fun m => aeval (Sum.elim x fun l => (IsScalarTower.toAlgHom S.k S.E K) (c.1.rep l)) (S.G.law j m)
  have hw : (Q - S.const K c).BaseChangeCompatibility w := S.G.sound K Q (S.const K c) _ _ hx hc j l hjl
  have h_loc_15996 : ∀ m, w m ∈ F := fun m => aeval_mem_of_range_subset S F _ (by
    rintro (s | s)
    · exact IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
    · simpa using F.algebraMap_mem (c.1.rep s)) _
  obtain ⟨u, -, h_loc_24173⟩ := hw.exists_nonzero_smul_of_common_image hξ
  have hu : u = (w b)⁻¹ := by
    have := congrFun h_loc_24173 b
    simp only [hb, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨m, rfl⟩
  rw [h_loc_24173, Pi.smul_apply, smul_eq_mul, hu]
  exact mul_mem (inv_mem (h_loc_15996 b)) (h_loc_15996 m)

theorem mem_point_subgroup_iff (P : S.G.FieldValuedPoint K) (b : S.G.FieldValuedPoint S.E) :
    b ∈ S.point_subgroup P ↔ ∀ p ∈ S.binary_witt_polynomials P, p + b ∈ S.binary_witt_polynomials P := by
  change b +ᵥ S.binary_witt_polynomials P = S.binary_witt_polynomials P ↔ _
  constructor
  · intro hb p hp
    rw [← hb, add_comm]
    exact Set.vadd_mem_vadd_set hp
  · intro h
    have hsub : b +ᵥ S.binary_witt_polynomials P ⊆ S.binary_witt_polynomials P := by
      rintro _ ⟨p, hp, rfl⟩
      change b + p ∈ S.binary_witt_polynomials P
      rw [add_comm]
      exact h p hp
    have h1 : P.Specialises_1 S.E (P + S.const K b) := by
      rw [← IntermediateNumberFields.point_condition_iff_specialises]
      intro q e hq h_mem_816
      refine (IntermediateNumberFields.point_condition_iff_specialises S (P + S.const K b) (P + S.const K b)).2 (fun q e hq h0 => h0) q e hq
        fun p hp => h_mem_816 p (hsub ?_)
      rwa [← witt_polynomials_add_const]
    obtain ⟨exi_122, ξ, x, h_loc_17812, hpx, h_loc_14106, hxc, -⟩ := h1.exists_siegel_combination_matrix S.homogeneous
    have hle := adjoin_coordinates_le S hpx b (by rw [add_sub_cancel_right]; exact h_loc_17812) h_loc_14106.2.1
    have h2 : (P + S.const K b).Specialises_1 S.E P := h1.normalized_coordinate_transcendence_bound h_loc_17812 hpx h_loc_14106.2.1 hxc.2.1
      (trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle))
    refine Set.Subset.antisymm hsub fun p hp => ?_
    rw [← witt_polynomials_add_const]
    exact h2.trans hp

theorem projective_polynomial_condition.exists_translation_action {P : S.G.FieldValuedPoint K} (h : S.projective_polynomial_condition P) :
    ∃ τ : Multiplicative (S.point_subgroup P) →* (K ≃ₐ[S.E] K), ∀ b : S.point_subgroup P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  have commuting_matrix_polynomial_relation : ∀ b : S.point_subgroup P, P.Specialises_1 S.E (P + S.const K b) ∧ (P + S.const K b).Specialises_1 S.E P := by
    intro b
    have hl : S.binary_witt_polynomials (P + S.const K b) = S.binary_witt_polynomials P := by
      rw [witt_polynomials_add_const]
      exact AddAction.mem_stabilizer_iff.1 b.2
    refine ⟨?_, ?_⟩
    · rw [← IntermediateNumberFields.point_condition_iff_specialises, ← hl, IntermediateNumberFields.point_condition_iff_specialises]
      exact fun q e hq h0 => h0
    · rw [← IntermediateNumberFields.point_condition_iff_specialises, hl, IntermediateNumberFields.point_condition_iff_specialises]
      exact fun q e hq h0 => h0
  choose F hF using fun b => IntermediateNumberFields.projective_polynomial_condition.exists_algebra_hom_on_generated_subalgebra S h (commuting_matrix_polynomial_relation b).1 (commuting_matrix_polynomial_relation b).2
  have hcomp : ∀ b c, (F b).comp (F c) = F (b + c) := fun b c => IntermediateNumberFields.projective_polynomial_condition.homogeneous_point_map_ext S h (by
    have e : ((F b).comp (F c)).restrictScalars S.k = ((F b).restrictScalars S.k).comp ((F c).restrictScalars S.k) :=
      rfl
    rw [e, ← S.G.ring_map_comp_compatible, hF c, map_add, hF b, witt_hom_map_const, hF (b + c), AddSubgroup.coe_add, map_add, add_assoc])
  have house_zero_2 : F 0 = AlgHom.id S.E K := IntermediateNumberFields.projective_polynomial_condition.homogeneous_point_map_ext S h (by
    rw [hF 0, witt_lift_map_id, AddSubgroup.coe_zero, map_zero, add_zero])
  let e : S.point_subgroup P → (K ≃ₐ[S.E] K) := fun b => AlgEquiv.ofAlgHom (F b) (F (-b))
    (by rw [hcomp, add_neg_cancel, house_zero_2]) (by rw [hcomp, neg_add_cancel, house_zero_2])
  refine ⟨{ toFun := fun b => e b.toAdd, map_one' := ?_, map_mul' := ?_ }, fun b => hF b⟩
  · ext x
    show F 0 x = x
    rw [house_zero_2]
    rfl
  · intro b c
    ext x
    show F (b.toAdd + c.toAdd) x = F b.toAdd (F c.toAdd x)
    rw [← hcomp]
    rfl

end Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation.IntermediateNumberFields_2
