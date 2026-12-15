import P.NormSqMulPowLeSumOfSquares_M29378
import P.MatrixActionMemOfMapsLe_M10249

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.U.LieBlockProjection
open SiegelGeometry Matrix PolynomialMatrix_4.U.mv_polynomial_degree_bound_1 PolynomialMatrix_4.ConePolynomialRelations Module Function
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def slice_intersection_dimension_bound (𝔥 : Lie (j * g)) (i : Fin j) : Lie g where
  carrier := {A | φ ℚ (Pi.single i A) ∈ 𝔥}
  add_mem' a b := by rw [Set.mem_setOf_eq, Pi.single_add, map_add]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, Pi.single_zero, map_zero]; exact zero_mem _
  smul_mem' c A a := by rw [Set.mem_setOf_eq, Pi.single_smul, map_smul]; exact 𝔥.smul_mem c a
  lie_mem' {A B} a b := by
    show φ ℚ (Pi.single i (A * B - B * A)) ∈ 𝔥
    rw [Pi.single_sub, Pi.single_mul, Pi.single_mul, map_sub, map_mul, map_mul]
    exact 𝔥.lie_mem a b
variable {𝔥 : Lie (j * g)} {i : Fin j}
theorem map_single_matrix_family {R R' : Type} [CommRing R] [CommRing R'] (f : R → R') (h : f 0 = 0) (A : upper_half_plane_relation g R) :
    (φ R (Pi.single i A)).map f = φ R' (Pi.single i (A.map f)) := (normalized_inverse_map _ _ h _).trans (congrArg _ (funext fun k =>
  Pi.apply_single (fun _ (A : upper_half_plane_relation g R) => A.map f) (fun _ => Matrix.map_zero _ h) i A k))
theorem mem_slice_iff_single_mem (Y : upper_half_plane_relation g ℝ) : Y ∈ derivation_residue_set (slice_intersection_dimension_bound 𝔥 i) ↔ φ ℝ (Pi.single i Y) ∈ derivation_residue_set 𝔥 := by
  simp only [mem_real_span_of_rational_duals]
  exact forall_congr' fun l => by rw [map_single_matrix_family _ (map_zero l)]; rfl
theorem slice_lie_compatible {q : Fin j → WittCoordinateLift g} (hq : ∀ k, q k ∈ exi_130 g) (h : lie_subspace_compatible 𝔥 (block_diagonal_adjoint q)) : lie_subspace_compatible (slice_intersection_dimension_bound 𝔥 i) (q i) := by
  refine ⟨hq i, fun A hA => by simpa using (block_specialization_iff _).1 (h.2.1 _ hA) i, fun A hA => (mem_slice_iff_single_mem _).2 ?_⟩
  have := h.2.2 _ hA
  rw [local_components_realize_algebra hq, toR, map_single_matrix_family _ Rat.cast_zero, ← map_mul, ← map_mul, ← map_sub, ← Pi.single_mul_right,
    ← Pi.single_mul_left, ← Pi.single_sub] at this
  exact this
theorem valuation_of_transcendence_basis {p : Fin j → WittCoordinateLift g} (hp : ∀ k, p k ∈ exi_130 g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (k) : update p i τ k ∈ exi_130 g := by
  rw [update_apply]; split_ifs; exacts [h, hp k]
theorem analytic_block_update {p : Fin j → WittCoordinateLift g} (hp : ∀ k, p k ∈ exi_130 g) {τ τ' : WittCoordinateLift g} (h : τ ∈ exi_130 g) (h' : τ' ∈ exi_130 g) :
    τ' ∈ analytic_sequence_of_auxiliary_hypotheses (slice_intersection_dimension_bound 𝔥 i) τ ↔ block_diagonal_adjoint (update p i τ') ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 (block_diagonal_adjoint (update p i τ)) := by
  have e : complex_of_rooted_direction_system (block_diagonal_adjoint (update p i τ')) - complex_of_rooted_direction_system (block_diagonal_adjoint (update p i τ)) = φ ℝ (Pi.single i (complex_of_rooted_direction_system τ' - complex_of_rooted_direction_system τ)) := by
    rw [local_components_realize_algebra (valuation_of_transcendence_basis hp h), local_components_realize_algebra (valuation_of_transcendence_basis hp h'), ← map_sub]
    refine congrArg _ (funext fun k => ?_)
    by_cases hk : k = i
    · simp [hk]
    · simp [hk]
  exact ⟨fun a => ⟨block_matrix_pos_def (valuation_of_transcendence_basis hp h'), e ▸ (mem_slice_iff_single_mem _).1 a.2⟩, fun a => ⟨h', (mem_slice_iff_single_mem _).2 (e ▸ a.2)⟩⟩
theorem slice_transformation_of_germs (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (δ : Fin j → GermExpressionBound g) {h_arg_9587 : Lie (j * g)} (h : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (combine_germ_bounds δ).1) 𝔥 h_arg_9587) :
    RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (δ i).1) (slice_intersection_dimension_bound 𝔥 i) (slice_intersection_dimension_bound h_arg_9587 i) := fun A => (h _).trans (by
  rw [show exists_derivation_over_algebraic_extension (combine_germ_bounds δ).1 = φ ℚ fun k => exists_derivation_over_algebraic_extension (δ k).1 from normalized_inverse_map _ _ Int.cast_zero _,
    arithmetic_action_invariant _ fun k => SymplecticGroup.symplectic_det ((exists_square_decomposition_of_quartic g).2.1 (δ k)).1, ← map_mul, ← map_mul, ← Pi.single_mul_right,
    ← Pi.single_mul_left]
  rfl)
theorem exists_ring_model_of_galois_rat_func (f : ThetaLevelHypotheses) {M : ℕ} {𝒯} (hl : Sig_100 g M 𝒯) {V : Set (WittCoordinateLift g)} (hV : Sub M V) {ι : Type} [Countable ι]
    (Z : ι → Set (WittCoordinateLift g)) (int_109 : ∀ a, Closed_1 (level_function_space M) (Z a)) (h : ∀ τ ∈ V, ∃ a, τ ∈ Z a) : ∃ a, V ⊆ Z a := by
  by_contra! n
  have : ∀ a, ∃ (k : ℕ) (P : MvPolynomial (FiniteRelationWitnesses g M) ℂ), P.IsHomogeneous k ∧ (∀ τ ∈ Z a, MvPolynomial.eval (number_field_evaluation_estimate M τ) P = 0) ∧
      ∃ τ ∈ V, MvPolynomial.eval (number_field_evaluation_estimate M τ) P ≠ 0 := fun a => by
    obtain ⟨T, t, e⟩ := int_109 a
    obtain ⟨τ, a1, a2⟩ := Set.not_subset.1 (n a)
    obtain ⟨T', -, e'⟩ := hV.1
    by_contra! H
    refine a2 (e ▸ ⟨(e'.subset a1).1, fun F hF => ?_⟩)
    obtain ⟨k, P, p1, -, rfl⟩ := t hF
    exact H k P p1 (fun x hx => (e.subset hx).2 _ hF) τ a1
  choose k P p1 p2 projection_eq_of_bracket_eq_zero using this
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (f.binary_polynomial_1 _ _ _ _ _ (f.siegel_finite_family g M 𝒯 hl)).1 V _ hV
    (Set.countable_range fun x : ι × (FiniteRelationWitnesses g M →₀ ℕ) => (P x.1).coeff x.2)
  obtain ⟨a, ha⟩ := h q bracket_quadratic_form_le
  obtain ⟨τ, t1, t2⟩ := projection_eq_of_bracket_eq_zero a
  exact t2 ((definable_formula_exists_arrays t1).2 _ ⟨k a, P a, p1 a, fun m => ⟨(a, m), rfl⟩, rfl⟩ (p2 a q ha))

theorem low (f : ThetaLevelHypotheses) (exists_affine_fourth_power_repr : exponential_coordinate_list) (alg : multivariate_polynomial_system_condition) : polynomial_identity_condition_5 := by
  intro g j M V p k hl hV hp hk h
  have sum_mul_map_sub_sum : V ⊆ exi_130 g := fun τ hτ => let ⟨_, _, e⟩ := hV.1; (e.subset hτ).1
  have hs : ∀ i, p i ∈ exi_130 g := fun i => sum_mul_map_sub_sum (hp i)
  have exists_square_decomposition_of_quartic := f.matrix_nondegenerate
  have ad : ∀ {G : ℕ} {x : WittCoordinateLift G}, x ∈ exi_130 G → SmallRangeSequence (subobject_of_weighted_submodule x) x := fun hx => ((exists_affine_fourth_power_repr _).2.2.2.2 _ hx).1
  have exists_spanning_field_generators : ∀ {G : ℕ} {x : WittCoordinateLift G} {𝔪}, SmallRangeSequence 𝔪 x → lie_subspace_compatible 𝔪 x := fun hx => ((f.siegel_matrix_data _ _).2.1 _ hx).1
  have h_le_8265 : ∀ i, k ≤ dyadic_quadratic_valuation_bound (slice_intersection_dimension_bound (subobject_of_weighted_submodule (block_diagonal_adjoint p)) i) (p i) := fun i => by
    choose 𝔪 h_ne_224 using fun γ : GermExpressionBound (j * g) => (f.siegel_group_condition _ _ ((exists_square_decomposition_of_quartic _).2.1 γ).1).1 (subobject_of_weighted_submodule (block_diagonal_adjoint p))
    let Y : GermExpressionBound (j * g) → WittCoordinateLift g → Prop := fun γ τ => τ ∈ exi_130 g ∧ SmallRangeSequence (𝔪 γ) (block_diagonal_adjoint (update p i τ)) ∧
      dyadic_quadratic_valuation_bound (𝔪 γ) (block_diagonal_adjoint (update p i τ)) = sd (block_diagonal_adjoint p)
    have log_growth_bound_1 : ∀ γ τ, Y γ τ → lie_subspace_compatible (slice_intersection_dimension_bound (𝔪 γ) i) τ := fun γ τ y => by
      simpa using slice_lie_compatible (i := i) (valuation_of_transcendence_basis hs y.1) (exists_spanning_field_generators y.2.1)
    haveI : Countable (upper_half_plane_relation (j * g) ℤ) := inferInstanceAs (Countable (power_series_order_ideal (j * g) → power_series_order_ideal (j * g) → ℤ))
    obtain ⟨⟨γ, hγ⟩, c⟩ := exists_ring_model_of_galois_rat_func f hl.1 hV (fun a : {γ // ∃ τ, Y γ τ} => mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses (slice_intersection_dimension_bound (𝔪 a.1) i) a.2.choose))
      (fun a => ((alg g M _ hl.1).1 _ _ (log_growth_bound_1 _ _ a.2.choose_spec)).1.1) fun τ hτ => by
        obtain ⟨γ, -, x, hx, e⟩ := h (update p i τ) fun l => by rw [update_apply]; split_ifs; exacts [hτ, hp l]
        obtain ⟨n0, d, -, a, -⟩ := (f.siegel_matrix_data _ _).2.1 _ (ad (block_matrix_pos_def hs))
        obtain ⟨-, -, evr_100, -, blm_100⟩ := ((f.siegel_group_condition _ _ ((exists_square_decomposition_of_quartic _).2.1 γ).1).2.2 _ _ (h_ne_224 γ)).2.2 x hx.1
        rw [← (exists_square_decomposition_of_quartic _).1, ← e] at evr_100 blm_100
        have y : Y γ τ := ⟨sum_mul_map_sub_sum hτ, evr_100 ((a x).1 hx), blm_100.trans ((f.siegel_polynomial_continuity _ _ _ n0).2.1 x (d ▸ hx)).2.2⟩
        have y' := (⟨τ, y⟩ : ∃ τ, Y γ τ).choose_spec
        exact ⟨⟨γ, τ, y⟩, 1, one_mem _, τ, (analytic_block_update hs y'.1 y.1).2 ⟨y.2.1.1, sub_mem y.2.1.2.2 y'.2.1.2.2⟩,
          (arithmetic_action_one_eq_id exists_square_decomposition_of_quartic τ).symm⟩
    have y := hγ.choose_spec
    dsimp only at c
    generalize hγ.choose = τ₁ at c y
    obtain ⟨δ, -, τ₂, t, e⟩ := c (hp i)
    have k₁ := (hk _ _ (log_growth_bound_1 γ τ₁ y) c).trans_eq ((f.siegel_polynomial_continuity _ _ _ (log_growth_bound_1 γ τ₁ y)).2.1 τ₂ t).2.2.symm
    have w := (analytic_block_update hs y.1 t.1).1 t
    obtain ⟨n₂, -, m₂⟩ := (f.siegel_polynomial_continuity _ _ _ (exists_spanning_field_generators y.2.1)).2.1 _ w
    have complex_auxiliary_function_1 : upper_half_plane_action (exists_derivation_over_algebraic_extension (combine_germ_bounds (update 1 i δ)).1) (block_diagonal_adjoint (update p i τ₂)) = block_diagonal_adjoint p := by
      rw [← (exists_square_decomposition_of_quartic _).1, arithmetic_action_block_diagonal exists_square_decomposition_of_quartic _ (valuation_of_transcendence_basis hs t.1)]
      refine congrArg _ (funext fun l => ?_)
      by_cases hl : l = i
      · rw [hl, update_self, update_self, e]
      · rw [update_of_ne hl, update_of_ne hl]; exact arithmetic_action_one_eq_id exists_square_decomposition_of_quartic _
    obtain ⟨c₁, c₂, -⟩ := (f.siegel_group_condition _ _ ((exists_square_decomposition_of_quartic _).2.1 (combine_germ_bounds (update 1 i δ))).1).2.1 _ w.1
    rw [complex_auxiliary_function_1] at c₁ c₂
    have le : subobject_of_weighted_submodule (block_diagonal_adjoint (update p i τ₂)) ≤ 𝔪 γ := sInf_le (by simpa using add_mem w.2 y.2.1.2.2)
    have r := ((f.siegel_polynomial_continuity _ _ _ n₂).2.2.2.1 _ (exists_spanning_field_generators (ad w.1))).1.1 ((((f.siegel_polynomial_continuity _ _ _ (exists_spanning_field_generators (ad w.1))).2.2.2.1 _ n₂).2
      fun x hx => ⟨hx.1, derivation_residue_set_mono_1 le hx.2⟩).2 (m₂.trans (y.2.2.trans c₂)).le).ge
    have c₃ := slice_transformation_of_germs (i := i) exists_square_decomposition_of_quartic _ c₁
    rw [update_self] at c₃
    have m₃ := (((f.siegel_group_condition _ _ ((exists_square_decomposition_of_quartic _).2.1 δ).1).2.2 _ _ c₃).2.2 τ₂ t.1).2.2.2.2
    rw [← (exists_square_decomposition_of_quartic _).1, ← e] at m₃
    rw [m₃]
    refine k₁.trans (Nat.div_le_div_right (Submodule.finrank_mono fun X hX => ⟨(mem_slice_iff_single_mem _).2 (r ⟨(mem_slice_iff_single_mem _).1 hX.1,
      (mem_block_diagonal_iff (valuation_of_transcendence_basis hs t.1) _).2 fun l => ?_⟩), hX.2⟩))
    by_cases hl : l = i
    · rw [hl, update_self, Pi.single_eq_same]; exact hX.2
    · rw [Pi.single_eq_of_ne hl]; exact zero_mem _
  have h₁ : ∑ i, finrank ℝ ↥(derivation_residue_set (slice_intersection_dimension_bound (subobject_of_weighted_submodule (block_diagonal_adjoint p)) i) ⊓ dist_le_of_approximates_linear (p i)) ≤ finrank ℝ ↥(derivation_residue_set (subobject_of_weighted_submodule (block_diagonal_adjoint p)) ⊓ dist_le_of_approximates_linear (block_diagonal_adjoint p)) := by
    rw [← finrank_pi_fintype]
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _ ((φ ℝ).toLinearMap.comp
      (LinearMap.pi fun i => (Submodule.subtype _).comp (LinearMap.proj i))) fun X => ⟨?_, (mem_block_diagonal_iff hs _).2 fun i => (X i).2.2⟩)
      fun X Z e => funext fun i => Subtype.ext (congrFun (extension_map_injective _ (congrArg Subtype.val e)) i)
    show φ ℝ (fun i => (X i).1) ∈ derivation_residue_set (subobject_of_weighted_submodule (block_diagonal_adjoint p))
    rw [← Finset.univ_sum_single fun i => (X i).1, map_sum]
    exact sum_mem fun i _ => (mem_slice_iff_single_mem _).1 (X i).2.1
  have h₂ := Finset.card_nsmul_le_sum Finset.univ _ (k * 2) fun i _ => (Nat.le_div_iff_mul_le two_pos).1 (h_le_8265 i)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc] at h₂
  exact (Nat.le_div_iff_mul_le two_pos).2 (h₂.trans h₁)
theorem directional_quadratic_estimate_1 (f : ThetaLevelHypotheses) (exists_affine_fourth_power_repr : exponential_coordinate_list) (alg : multivariate_polynomial_system_condition) : polynomial_identity_of_degree_bound := fun _ => low f exists_affine_fourth_power_repr alg

end PolynomialMatrix_4.U.LieBlockProjection
