import P.CMFieldProperties_M94889

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

section
variable {d : ℕ} {V : Type}

private theorem gen_mul_self (i : Fin d) : gen i * gen i = (1 : Order.DirectionalValuationData d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem generator_inv (i : Fin d) : (gen i)⁻¹ = (gen i : Order.DirectionalValuationData d) :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

private theorem transpose_apply_of_diag [DecidableEq V] {e : Sym2 V} (he : e.IsDiag) (w : V) : flat_condition_transpose e w = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    simp [FiniteGroupBounds.flat_condition_transpose]

private theorem eq_of_mem_diag {e : Sym2 V} (he : e.IsDiag) {u w : V} (hu : u ∈ e) (hw : w ∈ e) :
    u = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    rw [Sym2.mem_iff, or_self] at hu hw
    rw [hu, hw]

private theorem derivative_bound_mem_adjoin (S : Finset (Fin d)) : card_le_of_derivative_lower_bound S ∈ fg_adjoin_and_is_transcendence_basis S := by
  unfold card_le_of_derivative_lower_bound exists_eventual_affine_exponent
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

variable [DecidableEq V] [Fintype V] (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem paired_branch_step_mul (v : V) (g h : Order.DirectionalValuationData (d + 2)) : paired_branch_step ε v (g * h) = paired_branch_step ε (paired_branch_step ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem intertwiner_cocycle (v : V) (g h : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε v (g * h) = exists_real_invertible_intertwiner ε v g * exists_real_invertible_intertwiner ε (paired_branch_step ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem paired_branch_step_one_2 (v : V) : paired_branch_step ε v 1 = v := (hW d V ε v).2.1

private theorem intertwiner_one_1 (v : V) : exists_real_invertible_intertwiner ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem branch_step_gen (v : V) (i : Fin (d + 2)) : paired_branch_step ε v (gen i) = FiniteGroupBounds.flat_condition_transpose (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem vertex_projection_gen (v : V) (i : Fin (d + 2)) :
    exists_real_invertible_intertwiner ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private theorem branch_step_return (v : V) (g : Order.DirectionalValuationData (d + 2)) : paired_branch_step ε v (exists_real_invertible_intertwiner ε v g) = paired_branch_step ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem branch_step_eq_of_stabilizer (hS : finite_filter_condition_3) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, Closed_1 ε T v) (w : V) {g g' : Order.DirectionalValuationData (d + 2)} (hg : g ∈ fg_adjoin_and_is_transcendence_basis T) (hg' : g' ∈ fg_adjoin_and_is_transcendence_basis T)
    (h : paired_branch_step ε w g = paired_branch_step ε w g') : exists_real_invertible_intertwiner ε w g = exists_real_invertible_intertwiner ε w g' := by
  have height_bound_prod : g' = g * (g⁻¹ * g') := by group
  have product_index_transfer : paired_branch_step ε (paired_branch_step ε w g) (g⁻¹ * g') = paired_branch_step ε w g := by
    rw [← paired_branch_step_mul hW, ← height_bound_prod, h]
  have bounded_field_representation_one := hS d V ε T (paired_branch_step ε w g) hε (hT _) (g⁻¹ * g') (mul_mem (inv_mem hg) hg') product_index_transfer
  rw [height_bound_prod, intertwiner_cocycle hW, bounded_field_representation_one, mul_one]

private theorem finite_intertwiner_image (hS : finite_filter_condition_3) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, Closed_1 ε T v) (w : V) : ((fun g => exists_real_invertible_intertwiner ε w g) '' (fg_adjoin_and_is_transcendence_basis T : Set (Order.DirectionalValuationData (d + 2)))).Finite := by
  apply Set.Finite.of_finite_image (f := paired_branch_step ε w) (Set.toFinite _)
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ h
  simp only [branch_step_return hW] at h
  exact branch_step_eq_of_stabilizer hW ε hS hε hT w hg hg' h

end

theorem finite_family_estimate : uniform_bound_hypothesis := by
  intro differential_membership_iff erase finite_family_bound_14
  unfold finite_filter_condition_2 edge_embedding_condition
  intro d D V _ _ j ε ε' ring_hom_ext_of_surjective_mod S hclosed h_loc_3526 v
  have hW := differential_membership_iff.compatibility_condition_15
  set T : Finset (Fin (d + 2)) := {i | j i ∈ S} with h_arg_14208
  have hε : ∀ i, ¬(ε i).IsDiag := fun i => (ring_hom_ext_of_surjective_mod.1 i).2
  obtain ⟨π, σ, hgen, -, -, h_loc_8561⟩ := erase d D V j ε ε' ring_hom_ext_of_surjective_mod
  have h_loc_10511 : ∀ g ∈ fg_adjoin_and_is_transcendence_basis T, σ g ∈ fg_adjoin_and_is_transcendence_basis S := by
    intro g hg
    refine (Subgroup.closure_le ((fg_adjoin_and_is_transcendence_basis S).comap σ)).2 ?_ hg
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, h_arg_14208] at hi
    simp only [SetLike.mem_coe, Subgroup.mem_comap, (hgen i).2]
    exact Subgroup.subset_closure ⟨j i, hi, rfl⟩
  let Inv : Order.DirectionalValuationData (D + 2) → Prop := fun h =>
    (∃ g ∈ fg_adjoin_and_is_transcendence_basis T, paired_branch_step ε v g = paired_branch_step ε' v h ∧ exists_real_invertible_intertwiner ε' v h = σ (exists_real_invertible_intertwiner ε v g)) ∨
    ∃ p ∈ S, p ∉ Set.range j ∧ ∃ u ∈ ε' p, ∃ g ∈ fg_adjoin_and_is_transcendence_basis T, paired_branch_step ε v g = u ∧ ∃ g' ∈ fg_adjoin_and_is_transcendence_basis T,
      paired_branch_step ε u g' = paired_branch_step ε' v h ∧ exists_real_invertible_intertwiner ε' v h = σ (exists_real_invertible_intertwiner ε v g) * gen p * σ (exists_real_invertible_intertwiner ε u g')
  have step : ∀ h, Inv h → ∀ i ∈ S, Inv (h * gen i) := by
    intro h hh i hi
    have hdm := paired_branch_step_mul hW ε' v h (gen i)
    have hlm := intertwiner_cocycle hW ε' v h (gen i)
    by_cases hr : i ∈ Set.range j
    · obtain ⟨k, rfl⟩ := hr
      have hk : gen k ∈ fg_adjoin_and_is_transcendence_basis T := Subgroup.subset_closure ⟨k, by simpa [h_arg_14208] using hi, rfl⟩
      have exists_normalized_moment_derivative : paired_branch_step ε' (paired_branch_step ε' v h) (gen (j k)) = paired_branch_step ε (paired_branch_step ε' v h) (gen k) := by
        rw [← (hgen k).2]; exact ((h_loc_8561 _).2 _).1
      have level_ne_one : exists_real_invertible_intertwiner ε' (paired_branch_step ε' v h) (gen (j k)) = σ (exists_real_invertible_intertwiner ε (paired_branch_step ε' v h) (gen k)) := by
        rw [← (hgen k).2]; exact ((h_loc_8561 _).2 _).2
      rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g, hg, hgu, g', hg', hd, hx⟩
      · refine Or.inl ⟨g * gen k, mul_mem hg hk, ?_, ?_⟩
        · rw [paired_branch_step_mul hW, hdm, exists_normalized_moment_derivative, hd]
        · rw [hlm, level_ne_one, intertwiner_cocycle hW, map_mul, hx, hd]
      · refine Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g' * gen k, mul_mem hg' hk, ?_, ?_⟩
        · rw [paired_branch_step_mul hW, hdm, exists_normalized_moment_derivative, hd]
        · rw [hlm, level_ne_one, intertwiner_cocycle hW, map_mul, hx, hd]
          simp only [mul_assoc]
    · have hdiag := ring_hom_ext_of_surjective_mod.2 i hr
      have exists_normalized_moment_derivative : paired_branch_step ε' (paired_branch_step ε' v h) (gen i) = paired_branch_step ε' v h := by
        rw [branch_step_gen hW, transpose_apply_of_diag hdiag]
      by_cases hm : paired_branch_step ε' v h ∈ ε' i
      · have level_ne_one : exists_real_invertible_intertwiner ε' (paired_branch_step ε' v h) (gen i) = gen i := by simp [vertex_projection_gen hW, hm]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g,           hg, hgu, g', hg', hd, hx⟩
        · refine Or.inr ⟨i, hi, hr, paired_branch_step ε' v h, hm, g, hg, hd,        1, one_mem _, ?_, ?_⟩
          · rw [paired_branch_step_one_2 hW, hdm, exists_normalized_moment_derivative]
          · rw [hlm, level_ne_one, hx, intertwiner_one_1 hW, map_one, mul_one]
        · have hpi : p = i := h_loc_3526 p hp i hi hpr hr u hu (σ g')        (h_loc_10511 g' hg')
            (by rw [((h_loc_8561 u).2 g').1, hd]; exact hm)
          subst hpi
          have hud : u = paired_branch_step ε' v h := eq_of_mem_diag hdiag                  hu hm
          have bounded_field_representation_one : exists_real_invertible_intertwiner ε u g' = 1 := finite_family_bound_14 d V ε T u hε (hclosed u) g' hg' (by rw [hd, hud])
          refine Or.inl ⟨g, hg, ?_, ?_⟩
          · rw [hgu, hdm, exists_normalized_moment_derivative, hud]
          · rw [hlm, level_ne_one, hx, bounded_field_representation_one, map_one, mul_one, mul_assoc,   gen_mul_self, mul_one]
      · have level_ne_one : exists_real_invertible_intertwiner ε' (paired_branch_step ε' v h) (gen i) = 1 := by simp [vertex_projection_gen hW, hm]
        have he : exists_real_invertible_intertwiner ε' v (h * gen i) = exists_real_invertible_intertwiner ε' v h := by rw  [hlm, level_ne_one, mul_one]
        have hd' : paired_branch_step ε' v (h * gen i) = paired_branch_step ε' v h := by    rw [hdm, exists_normalized_moment_derivative]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu,          g, hg, hgu, g', hg', hd, hx⟩
        · exact Or.inl ⟨g, hg, by rw [hd', hd], by rw [he,            hx]⟩
        · exact Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g',            hg', by rw [hd', hd], by rw [he, hx]⟩
  have hinv : ∀ h ∈ fg_adjoin_and_is_transcendence_basis S, Inv h := by
    intro h hh
    refine Subgroup.closure_induction_right (p := fun h _ => Inv h) ?_ ?_ ?_ hh
    · exact Or.inl ⟨1, one_mem _, by rw [paired_branch_step_one_2 hW, paired_branch_step_one_2 hW],
        by rw [intertwiner_one_1 hW, intertwiner_one_1 hW, map_one]⟩
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      exact step x hx i hi
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      rw [generator_inv]
      exact step x hx i hi
  have hF : (σ '' ((fun g => exists_real_invertible_intertwiner ε v g) '' (fg_adjoin_and_is_transcendence_basis T : Set (Order.DirectionalValuationData (d + 2)))) ∪
      ⋃ p : Fin (D + 2), ⋃ u : V, Set.image2 (fun a b => σ a * gen p * σ b)
        ((fun g => exists_real_invertible_intertwiner ε v g) '' (fg_adjoin_and_is_transcendence_basis T : Set (Order.DirectionalValuationData (d + 2))))
        ((fun g => exists_real_invertible_intertwiner ε u g) '' (fg_adjoin_and_is_transcendence_basis T : Set (Order.DirectionalValuationData (d + 2))))).Finite :=
    ((finite_intertwiner_image hW ε finite_family_bound_14 hε hclosed v).image σ).union
      (Set.finite_iUnion fun _ => Set.finite_iUnion fun u =>
        (finite_intertwiner_image hW ε finite_family_bound_14 hε hclosed v).image2 _ (finite_intertwiner_image hW ε finite_family_bound_14 hε hclosed u))
  by_contra hnc
  refine Set.infinite_range_of_injective ((differential_membership_iff.chain D V ε' S v).1 hnc).1 (hF.subset ?_)
  rintro _ ⟨n, rfl⟩
  rcases hinv _ (zpow_mem (derivative_bound_mem_adjoin S) n) with
    ⟨g, hg, -, hx⟩ | ⟨p, -, -, u, -, g, hg, rfl, g', hg', -, hx⟩
  · exact Or.inl ⟨_, ⟨g, hg, rfl⟩, hx.symm⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨paired_branch_step ε v g,
      ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, hx.symm⟩⟩⟩)

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
