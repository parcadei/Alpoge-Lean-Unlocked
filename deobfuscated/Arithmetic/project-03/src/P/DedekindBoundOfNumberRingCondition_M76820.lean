module
public import P.ExistsBoundedPrescribedNorms_M26877
public import P.CoeffBivariateEquiv_M36390

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField IsDedekindDomain AbcStatement_1 Module

private lemma bounded_extension_condition_2.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : bounded_extension_condition_2 F K n B) (hB : B ≤ B') : bounded_extension_condition_2 F K n B' := by
  obtain ⟨z, G, hz, hG, h_loc_9730, exists_weighted_homogeneous_monic_relation, h_loc_19600⟩ := h
  exact ⟨z, G, hz, hG, h_loc_9730, exists_weighted_homogeneous_monic_relation, h_loc_19600.trans hB⟩

theorem dedekind_bound_of_number_ring_condition (h : number_ring_condition) : effective_shafarevich_condition := by
  intro g d hg
  obtain ⟨c, C, -, hadm⟩ := h.exists_bounded_prescribed_norms (d := d) hg
  obtain ⟨C', hC', projection_intertwines_matrix⟩ := section_bound_of_generators hg d
  refine ⟨C' * max 1 C * (1 + Real.log c.factorial), ?_⟩
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', h_loc_12597, h_ne_165, hsize⟩ := exists_prime_superset_weight_le c S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    algebraic_closure_tower_bound hg F hd K L hgen S' fun l hl => hS l fun h => hl (h_loc_12597 h)
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := hadm (ApproximateRootTranslations.mk F K L hd hgen x hx S' r) h_ne_165 ⟨J, e, he⟩
  refine (projection_intertwines_matrix _ _ e' lie_bracket_eq_zero_of_ne.toBoundedSectionGenerators).mono ?_
  have h1 := one_le_prime_set_weight S'
  have hmax : max 1 (C * prime_set_weight F S') ≤ max 1 C * prime_set_weight F S' :=
    max_le (by nlinarith [le_max_left 1 C]) (by nlinarith [le_max_right 1 C])
  calc C' * max 1 (C * prime_set_weight F S') ≤ C' * (max 1 C * prime_set_weight F S') :=
        mul_le_mul_of_nonneg_left hmax hC'
    _ ≤ C' * (max 1 C * ((1 + Real.log c.factorial) * prime_set_weight F S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize (by positivity)) hC'
    _ = C' * max 1 C * (1 + Real.log c.factorial) * prime_set_weight F S := by ring

end w_arith.scalar_extension_condition_1
