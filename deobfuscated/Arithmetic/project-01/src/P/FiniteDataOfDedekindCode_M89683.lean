import P.InseparableResidueComparison_M45289
import P.ExistsCoeffEnumeration_M62016
set_option autoImplicit false

namespace ProjectiveVarieties_1.E
open MvPolynomial SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1

theorem MonomialCoordinates.small {s N d : ℕ} {K : Type} [Field K] {F : matrix_coordinate_polynomial s N K} (m : matrix_polynomial_degree_bound d F) {α : RelationTerm s N →₀ ℕ} (n : F.coeff α ≠ 0)
    (q : RelationTerm s N) : α q ≤ d :=
  (Finset.single_le_sum (f := fun i => α (q.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2)).trans_eq
    ((Finset.mem_filter.1 (m (mem_support_iff.2 n))).2 q.1)

attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials

theorem finite_data_of_dedekind_code : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → has_primitive_code modular_divisibility_condition_1 → finite_ball_dedekind_extension_condition := by
  intro o e f
  obtain ⟨c1, h1, H1⟩ := f (fun _ _ => 0) (Computable.const 0)
  obtain ⟨c2, h2, H2⟩ := e.number_field_condition_9
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have ist_101 : Computable fun σ : ℕ => σ + 1 := Computable.succ
  have ite_101 : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * σ) := ((e.primitive_recursive _ _).2 ist_101 ((e.primitive_recursive _ _).2 ist_101 i0).2.1).2.2.1
  have ite_102 : Computable fun σ : ℕ => σ + 2 * (σ + 1) ^ ((σ + 1) * σ) :=
    ((e.primitive_recursive _ _).2 i0 ((e.primitive_recursive _ _).2 (Computable.const 2) ite_101).2.1).1
  obtain ⟨u, eventually_one_le_weighted_norm_sq, hu⟩ : ∃ u : ℕ → ℕ, Computable u ∧ ∀ σ, σ + 2 * (σ + 1) ^ ((σ + 1) * σ) ≤ u σ := ⟨_, ite_102, fun _ => le_rfl⟩
  have fou_104 : Computable fun σ : ℕ => c1 (u σ) + u σ := ((e.primitive_recursive _ _).2 (h1.comp eventually_one_le_weighted_norm_sq) eventually_one_le_weighted_norm_sq).1
  refine ⟨fun σ => c2 (c1 (u σ) + u σ), h2.comp fou_104, ?_⟩
  intro σ s N n d a b K _ _ F l _ exists_iterate_stable_prime_subset g H H0 sz i j
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have h_loc_14582 := ((o.finite_field_condition_2 s N n d a b K F).2 ℂ φ).2 exists_iterate_stable_prime_subset
  obtain ⟨G, h_loc_16674, hG⟩ := o.polynomial_continuity_7 s N n d a b ℂ _ h_loc_14582
  obtain ⟨T, y, h_le_7708, mixed_anticommutator_eq_scaled_delta, y2⟩ := MonomialCoordinates.exists_coeff_enumeration d (fun b α => cond b (F.coeff α) ((matrix_action_on_polynomial g.val F).coeff α)) (by
    rintro (_ | _) α m
    · exact MonomialCoordinates.small (((o.matrix_action_on_polynomial s N K F).2.2.2.1 d exists_iterate_stable_prime_subset.multiadditive_extension).1 g.val) m
    · exact MonomialCoordinates.small exists_iterate_stable_prime_subset.multiadditive_extension m)
  have h_loc_20830 := h_le_7708.trans (MonomialCoordinates.size (σ := σ) (by omega) (by omega) (by omega))
  have hσ := hu σ
  have en : ∀ t : K, (t = 0 ∨ ∃ i, y i = t) → φ t ∈ exists_uniform_residue_bound (φ ∘ y) := fun t h =>
    h.imp (fun z => (congrArg φ z).trans (map_zero φ)) fun ⟨i, z⟩ => ⟨i, congrArg φ z⟩
  obtain ⟨k, transcendence_basis_specialization_step, dependent_pair_germ_bound⟩ := H1 (u σ) ⟨s, N, n, d, a, b, 0, T, G, φ ∘ y, g.val.map φ⟩
    ⟨show s + N + n + d + a + b + 0 + T ≤ u σ by omega,
      fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2.totalDegree_le.trans (by omega)⟩
  have p1 : (g.val.map φ).det ≠ 0 := fun z => g.det_ne_zero ((map_eq_zero φ).1 ((φ.map_det g.val).trans z))
  have p2 : ∀ Y, transform_matrix_polynomial Y (analytic_germ_comparison_1 G) = 0 → Y = 0 := fun Y z => by
    obtain ⟨I, t⟩ := h_loc_14582.trans
    rw [← h_loc_16674] at z
    have w := Matrix.eq_zero_of_mulVec_eq_zero t (v := fun r => Y r.1 r.2) (_root_.funext fun q =>
      ((o.matrix_action_on_polynomial s N ℂ (map φ F)).2.2.2.2.2.2.1 Y I q).symm.trans (by rw [z]; rfl))
    exact Matrix.ext fun p q => congrFun w (p, q)
  have projection_eq_of_bracket_eq_zero : ∀ α, (analytic_germ_comparison_1 G).coeff α ∈ exists_uniform_residue_bound (φ ∘ y) := fun α => by
    rw [← h_loc_16674, coeff_map]
    exact en _ (mixed_anticommutator_eq_scaled_delta true α)
  have transpose_mul_form_eq_form_mul : ∀ α, (matrix_action_on_polynomial (g.val.map φ) (analytic_germ_comparison_1 G)).coeff α ∈ exists_uniform_residue_bound (φ ∘ y) := fun α => by
    rw [← h_loc_16674, ← ((o.matrix_action_on_polynomial s N K F).2.2.2.2.2.1 ℂ φ).1, coeff_map]
    exact en _ (mixed_anticommutator_eq_scaled_delta false α)
  refine H2 _ k (by omega) T (by omega) K y _ H H0 (fun t => ?_)
    (((e.transfer _ K ℂ φ 0 k 0 y).1 (g.val i j)).1 (dependent_pair_germ_bound p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul i j))
  obtain ⟨_ | _, α, z⟩ := y2 t
  · exact z ▸ (sz α).2
  · exact z ▸ (sz α).1

end ProjectiveVarieties_1.E
