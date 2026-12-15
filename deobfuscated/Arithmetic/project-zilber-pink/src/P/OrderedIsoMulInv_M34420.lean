import P.NormKroneckerEqMul_M18682
import P.EvalSumElimEqAlgebraMapMul_M24192
import P.ExistsDualCoordinateExpansion_M56106

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.small_range_lie_subspace_laws
open Matrix Complex SiegelGeometry is_admissible_matrix.LT.ComplexMatrices
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem exists_block_lie_description (h4 : upper_half_plane_action_laws) (𝔮 𝔟 h_arg_4013 : Lie (g + r)) (hP : ∀ A ∈ 𝔮, rational_block_condition A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : h_arg_4013 ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)),
      (∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ h_arg_4013, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = sum_root_multiplicity_eq_degree A A') ∧
      ∀ X, SmallRangeSequence 𝔥 X ↔ ∃ T T', X = polynomial_sum_bound T T' ∧ SmallRangeSequence 𝔮 T ∧ SmallRangeSequence h_arg_4013 T' ∧ T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ h_arg_4013, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = sum_root_multiplicity_eq_degree A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, block_sum_zero.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, le_one_sub_inv_mul, rfl⟩ ⟨B, evr_100, B', blm_100, def_100, par_102, rfl⟩
        exact ⟨_, add_mem a1 evr_100, _, add_mem a2 blm_100, add_sub_add_comm A' B' A B ▸ add_mem a3 def_100,
          fun j => by rw [add_mulVec, add_mulVec, le_one_sub_inv_mul, par_102], pair_map_add ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, le_one_sub_inv_mul, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, h_arg_4013.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, le_one_sub_inv_mul], smul_block_matrix ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, le_one_sub_inv_mul, rfl⟩ ⟨B, evr_100, B', blm_100, def_100, par_102, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 evr_100, _, h_arg_4013.lie_mem a2 blm_100, ?_,
          fun j => (z _ (hq a2) _ (hq blm_100) j).trans (z _ a1 _ evr_100 j).symm, by
            rw [Ring.lie_def, block_sum_mul, block_sum_mul, block_matrix_sub]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ def_100) ((𝔟.mem_normalizer_iff _).1 (hn (hq blm_100)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun _ => Iff.rfl, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, le_one_sub_inv_mul⟩ : ∃ Y ∈ exists_uniform_bound_of_small_sq_integral 𝔮, ∃ Y' ∈ exists_uniform_bound_of_small_sq_integral h_arg_4013, Y' - Y ∈ exists_uniform_bound_of_small_sq_integral 𝔟 ∧ transfer_invariant_valuation_predicate X = sum_root_multiplicity_eq_degree Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ exists_uniform_bound_of_small_sq_integral 𝔮, ∃ Y' ∈ exists_uniform_bound_of_small_sq_integral h_arg_4013, Y' - Y ∈ exists_uniform_bound_of_small_sq_integral 𝔟 ∧ M = sum_root_multiplicity_eq_degree Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, block_sum_zero.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, complexify_matrix_pair A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, evr_100, B', blm_100, def_100, rfl⟩
        exact ⟨_, add_mem a1 evr_100, _, add_mem a2 blm_100, add_sub_add_comm A' B' A B ▸ add_mem a3 def_100, pair_map_add ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (exists_uniform_bound_of_small_sq_integral 𝔮).smul_mem c a1, _, (exists_uniform_bound_of_small_sq_integral h_arg_4013).smul_mem c a2, smul_sub c A' A ▸ (exists_uniform_bound_of_small_sq_integral 𝔟).smul_mem c a3, smul_block_matrix ..⟩
    obtain ⟨T, T', rfl⟩ := eval_sum_elim_eq_algebra_map_mul h4 h.1 le_one_sub_inv_mul
    obtain ⟨rfl, rfl⟩ := paired_data_injective ((transform_bound_of_continuation h4 T T' h.1).symm.trans le_one_sub_inv_mul)
    obtain ⟨evr_100, blm_100⟩ := (block_sum_mem_iff T T').1 h.1
    exact ⟨T, T', rfl, ⟨evr_100, hP, a1⟩, ⟨blm_100, fun A hA => hP A (hq hA), a2⟩, blm_100, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (block_sum_mem_iff T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, mem_cell_iff_scaled_bounds.2 fun f => ⟨_, mem_cell_iff_scaled_bounds.1 a1.2.2 f, _, mem_cell_iff_scaled_bounds.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (transfer_invariant_valuation_predicate T') (transfer_invariant_valuation_predicate T) ▸ mem_cell_iff_scaled_bounds.1 a3.2 f, fun j => ?_, by
        rw [transform_bound_of_continuation h4 T T' hm, map_block_matrix _ f.map_zero]⟩⟩
    · rintro _ ⟨A, evr_100, A', blm_100, -, par_102, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A evr_100
      exact ⟨place_specialization_sum_iff.2 ⟨c1, (hP A' (hq blm_100)).1⟩, c, (block_eigenvector_condition_iff c).2 ⟨c2, fun j => (par_102 j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (transfer_invariant_valuation_predicate T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (transform_eq_iff_restriction_eq _ _ j).2 fun y => by
          rw [Matrix.map_apply, (transform_eq_iff_restriction_eq _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem mem_of_span_of_ker {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {U : Submodule ℚ V} (φ : V →ₗ[ℚ] ℚ) {B₀ B : V}
    (h0 : φ B₀ ≠ 0) (h : ∀ A ∈ S, φ B₀ • A - φ A • B₀ ∈ U) (hB : B ∈ Submodule.span ℚ S) (e : φ B = 0) : B ∈ U := by
  have : φ B₀ • B - φ B • B₀ ∈ U := by
    clear e
    induction hB using Submodule.span_induction with
    | mem A a => exact h A a
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, smul_add, add_smul, add_sub_add_comm]; exact add_mem a b
    | smul t _ _ a => rw [map_smul, smul_comm, smul_assoc, ← smul_sub]; exact U.smul_mem t a
  rwa [e, zero_smul, sub_zero, U.smul_mem_iff h0] at this

def germ_level_condition (γ : GermExpressionBound G) (N : ℕ) (A : upper_half_plane_relation G ℚ) : Prop :=
  ∃ B : upper_half_plane_relation G ℤ, (∀ i j, |B i j| ≤ N) ∧ exists_derivation_over_algebraic_extension B = exists_derivation_over_algebraic_extension γ.1 * A * exists_derivation_over_algebraic_extension γ⁻¹.1
theorem ordered_iso_mul_inv (γ : GermExpressionBound G) : exists_derivation_over_algebraic_extension γ⁻¹.1 * exists_derivation_over_algebraic_extension γ.1 = 1 := by
  rw [← is_admissible_matrix.germ_value_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem representation_mul_inverse_eq_one (γ : GermExpressionBound G) : exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension γ⁻¹.1 = 1 := by
  rw [← is_admissible_matrix.germ_value_mul, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem differential_system_matrix_bound {γ : GermExpressionBound G} {𝔩 h_arg_6425 : Lie G} {N : ℕ} (c : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) (h : finite_index_span_condition h_arg_6425.toSubmodule N) (A : upper_half_plane_relation G ℚ)
    (a : A ∈ 𝔩) : A ∈ Submodule.span ℚ {A ∈ 𝔩 | germ_level_condition γ N A} := by
  have e : ∀ X, exists_derivation_over_algebraic_extension γ.1 * (exists_derivation_over_algebraic_extension γ⁻¹.1 * X * exists_derivation_over_algebraic_extension γ.1) * exists_derivation_over_algebraic_extension γ⁻¹.1 = X := fun X => by
    rw [mul_assoc, mul_assoc, representation_mul_inverse_eq_one, mul_one, ← mul_assoc, representation_mul_inverse_eq_one, one_mul]
  have k : ∀ X ∈ Submodule.span ℚ
      {A ∈ h_arg_6425.toSubmodule | ∃ B : upper_half_plane_relation G ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A},
      exists_derivation_over_algebraic_extension γ⁻¹.1 * X * exists_derivation_over_algebraic_extension γ.1 ∈ Submodule.span ℚ {A ∈ 𝔩 | germ_level_condition γ N A} := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem X x =>
      obtain ⟨x, B, evr_100, blm_100⟩ := x
      exact Submodule.subset_span ⟨(c _).2 (by rw [← is_admissible_matrix.inverse_matrix_mul_self, e]; exact x), B, evr_100, blm_100.trans (e X).symm⟩
    | zero => rw [mul_zero, zero_mul]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
    | smul t _ _ a => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ t a
  have := k _ (h ((c A).1 a))
  rwa [← is_admissible_matrix.inverse_matrix_mul_self, mul_assoc, mul_assoc, ordered_iso_mul_inv, mul_one, ← mul_assoc, ordered_iso_mul_inv, one_mul] at this

theorem block_lie_subspace_of_description (l : ComplexMatrixIdentities) {𝔮 𝔟 h_arg_4013 : Lie (g + r)} {𝔥 : Lie ((g + g) + (r + r))} {γ : GermExpressionBound (g + r)} (hγ : laurent_series_compatible γ)
    (hP : ∀ A ∈ 𝔮, rational_block_condition A) (hb : 𝔟 ≤ 𝔮) (hq : h_arg_4013 ≤ 𝔮)
    (h_mem_1809 : ∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ h_arg_4013, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = sum_root_multiplicity_eq_degree A A')
    {R N : ℕ} (h1 : R ≤ N) (h2 : R * R + R * R ≤ N) (exists_subst_hom_preserving_constant : ∀ A ∈ 𝔟, A ∈ Submodule.span ℚ {A ∈ 𝔟 | germ_level_condition γ R A})
    (sq : ∀ A ∈ h_arg_4013, A ∈ Submodule.span ℚ {A ∈ h_arg_4013 | germ_level_condition γ R A}) : PolynomialExpressionBound 𝔥 N := by
  obtain ⟨δ, hδ, e1, -⟩ := (l.analytic_continuity_1 g r g r).2.1 γ γ hγ hγ
  have hα := ((l.group_field_condition g r).2.2.1 γ hγ).1.2
  have hβ := ((l.group_field_condition g r).2.2.1 _ (is_admissible_matrix.admissible_inv l hγ)).1.2
  have e2 : exists_derivation_over_algebraic_extension δ.1 = sum_root_multiplicity_eq_degree (exists_derivation_over_algebraic_extension γ.1) (exists_derivation_over_algebraic_extension γ.1) := by rw [e1]; exact map_block_matrix _ Int.cast_zero _ _
  have spe_100 : exists_derivation_over_algebraic_extension δ⁻¹.1 = sum_root_multiplicity_eq_degree (exists_derivation_over_algebraic_extension γ⁻¹.1) (exists_derivation_over_algebraic_extension γ⁻¹.1) := by
    rw [is_admissible_matrix.inverse_matrix_mul_self δ, e2]; exact Matrix.inv_eq_left_inv (by rw [block_sum_mul, ordered_iso_mul_inv, block_embedding_one])
  have gen : ∀ A A', germ_level_condition γ N A → germ_level_condition γ N A' → germ_level_condition δ N (sum_root_multiplicity_eq_degree A A') := by
    rintro A A' ⟨B, evr_100, blm_100⟩ ⟨B', def_100, par_102⟩
    refine ⟨sum_root_multiplicity_eq_degree B B', fun x y => ?_, by
      rw [e2, spe_100, block_sum_mul, block_sum_mul, ← blm_100, ← par_102]; exact map_block_matrix _ Int.cast_zero _ _⟩
    obtain ⟨u, rfl⟩ := (sum_order_index_equiv g r g r).surjective x
    obtain ⟨v, rfl⟩ := (sum_order_index_equiv g r g r).surjective y
    rw [reindex_block_diagonal_apply_1]
    rcases u with u | u <;> rcases v with v | v
    exacts [evr_100 u v, by simp, by simp, def_100 u v]
  have up : ∀ A, germ_level_condition γ R A → germ_level_condition γ N A := fun A ⟨B, evr_100, blm_100⟩ => ⟨B, fun i j => (evr_100 i j).trans (by exact_mod_cast h1), blm_100⟩
  let U := Submodule.span ℚ {X ∈ 𝔥 | germ_level_condition δ N X}
  let d1 : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] upper_half_plane_relation ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => sum_root_multiplicity_eq_degree A A, fun _ _ => (pair_map_add ..).symm⟩, fun _ _ => (smul_block_matrix ..).symm⟩
  let d2 : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] upper_half_plane_relation ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => sum_root_multiplicity_eq_degree A 0, fun _ _ => by rw [pair_map_add, add_zero]⟩, fun _ _ => by simp only [RingHom.id_apply, smul_block_matrix, smul_zero]⟩
  have shifted_commutator_sandwich_eq_zero : ∀ A ∈ h_arg_4013, A ∈ U.comap d1 := fun A a => (Submodule.span_le (p := U.comap d1)).2 (fun B b =>
    show sum_root_multiplicity_eq_degree B B ∈ U from Submodule.subset_span ⟨(h_mem_1809 _).2 ⟨B, hq b.1, B, b.1, by rw [sub_self]; exact zero_mem _,
      fun _ => rfl, rfl⟩, gen _ _ (up _ b.2) (up _ b.2)⟩) (sq A a)
  have com_109 : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → germ_level_condition γ N A → A ∈ U.comap d2 := fun A a z s =>
    show sum_root_multiplicity_eq_degree A 0 ∈ U from Submodule.subset_span ⟨(h_mem_1809 _).2 ⟨A, hb a, 0, zero_mem _, sub_mem (zero_mem _) a,
      fun j => by rw [z, zero_mulVec], rfl⟩, gen _ _ s ⟨0, by simp, by simp [exists_derivation_over_algebraic_extension]⟩⟩
  have mul_106 : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → A ∈ U.comap d2 := fun A a z => by
    by_cases H : ∃ B ∈ 𝔟, germ_level_condition γ R B ∧ ∃ j, B *ᵥ low ℚ g j ≠ 0
    swap
    · exact (Submodule.span_le (p := U.comap d2)).2
        (fun B b => com_109 B b.1 (fun j => by_contra fun n => H ⟨B, b.1, b.2, j, n⟩) (up _ b.2)) (exists_subst_hom_preserving_constant A a)
    obtain ⟨B₀, exi_122, ⟨C₀, c1, c2⟩, j, n0⟩ := H
    let k : power_series_order_ideal (g + r) := .inl (Fin.natAdd g j)
    let φ : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] ℚ := ⟨⟨fun A => (exists_derivation_over_algebraic_extension γ.1 * A * exists_derivation_over_algebraic_extension γ⁻¹.1) k k, fun _ _ => by rw [mul_add, add_mul]; rfl⟩,
      fun _ _ => by simp only [mul_smul_comm, smul_mul_assoc]; rfl⟩
    have hφ : ∀ A c, A *ᵥ low ℚ g j = c • low ℚ g j → φ A = c := fun A c h =>
      ((transform_eq_iff_restriction_eq (exists_derivation_over_algebraic_extension γ.1 * A * exists_derivation_over_algebraic_extension γ⁻¹.1) c j).1
        (by rw [← mulVec_mulVec, ← mulVec_mulVec, hβ, h, mulVec_smul, hα]) k).trans (if_pos rfl)
    have hφ' : ∀ A ∈ 𝔟, ∀ i, A *ᵥ low ℚ g i = φ A • low ℚ g i := fun A a i => by
      obtain ⟨-, c, h⟩ := hP A (hb a)
      rw [hφ A c (h j), h]
    have t : ∀ a b : ℤ, |a| ≤ R → |b| ≤ R → |a * b| ≤ R * R := fun a b h h' => by
      rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _)
    refine mem_of_span_of_ker φ (B₀ := B₀) (fun e => n0 (by rw [hφ' B₀ exi_122, e, zero_smul])) ?_ (exists_subst_hom_preserving_constant A a) (hφ A 0 (by rw [z, zero_smul]))
    rintro B ⟨b, C, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩
    refine com_109 _ (sub_mem (𝔟.smul_mem _ b) (𝔟.smul_mem _ exi_122))
      (fun i => by rw [sub_mulVec, smul_mulVec, smul_mulVec, hφ' B b, hφ' B₀ exi_122, smul_comm, sub_self])
      ⟨of fun x y => C₀ k k * C x y - C k k * C₀ x y, fun x y => (abs_sub _ _).trans
        ((add_le_add (t _ _ (c1 _ _) (curve_point_vanishing_of_fiber_hypotheses _ _)) (t _ _ (curve_point_vanishing_of_fiber_hypotheses _ _) (c1 _ _))).trans (by exact_mod_cast h2)), ?_⟩
    rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      show φ B₀ = C₀ k k from (congrFun₂ c2 k k).symm, show φ B = C k k from (congrFun₂ integer_ring_criterion_of_saturation k k).symm, ← c2, ← integer_ring_criterion_of_saturation]
    ext x y
    simp [exists_derivation_over_algebraic_extension]
  refine ⟨δ, hδ, fun X x => ?_⟩
  obtain ⟨A, a, A', a', b, z, rfl⟩ := (h_mem_1809 X).1 x
  rw [show sum_root_multiplicity_eq_degree A A' = sum_root_multiplicity_eq_degree A' A' - sum_root_multiplicity_eq_degree (A' - A) 0 by rw [block_matrix_sub, sub_sub_cancel, sub_zero]]
  exact U.sub_mem (shifted_commutator_sandwich_eq_zero A' a') (mul_106 _ b fun j => by rw [sub_mulVec, z, sub_self])

end is_admissible_matrix.small_range_lie_subspace_laws

namespace differentiable_function_integral_estimate.S
open SiegelGeometry is_admissible_matrix Matrix MvPolynomial
open is_admissible_matrix.C (polarization_symm)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le)
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images

theorem weighted_homogeneous_rename_4 {σ τ : Type} {w : τ → ℕ} {f : σ → τ} {P : MvPolynomial σ ℤ} {k : ℕ} (h : P.IsWeightedHomogeneous (w ∘ f) k) :
    (rename f P).IsWeightedHomogeneous w k := fun d hd => by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← h hu, Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) fun _ _ _ => add_smul ..

theorem exists_matrix_entry_bound_of_trace_le (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) (combine_algebra_blocks : admissible_weight) (exists_congruent_lift_of_small_coordinates : square_corner_number_field_polynomial_condition) (polynomial_criterion_of_level_bounds : bounded_equivariant_filtration_presentation) : polynomial_height_hypothesis_1 := by
  intro g M lv r R exists_common_period_mod_ideal 𝔮 𝔟 h_arg_4013 admissible_subobject γ a sl ha hγ hs
  have hR : ContainsSpecialLinear_1 R := (lv.indexed_integral_expression.E 95).mono exists_common_period_mod_ideal.1
  have b := combine_algebra_blocks g r M _ _ (exists_congruent_lift_of_small_coordinates g M (lv.mono (by norm_num) le_rfl)).good
  have b₂ := combine_algebra_blocks (g + g) (r + r) M _ _ (exists_congruent_lift_of_small_coordinates (g + g) M (lv.exists_auxiliary_constant.mono (by norm_num) le_rfl)).good
  obtain ⟨a', hw, ha', -⟩ := sl.ex a ha
  obtain ⟨𝔥, h_arg_11129, h_mem_1809⟩ := is_admissible_matrix.small_range_lie_subspace_laws.exists_block_lie_description l.analytic_matrix_condition_20 𝔮 𝔟 h_arg_4013 ha.2.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (h_mem_1809 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, exists_injective_matrix_extension⟩ := (evr_100 g r).2 g r M
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs h_arg_4013 (.inr (.inr rfl))
  have n0 : Le 98 R (R * R) := Le.mul (.measure_singleton_eq_zero le_rfl) (.measure_singleton_eq_zero le_rfl)
  have power_growth_estimate_of_le_pow : g + r + (g + r) ≤ E 10 R := PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations hR (Le.add (.measure_singleton_eq_zero exists_common_period_mod_ideal.2) (.measure_singleton_eq_zero exists_common_period_mod_ideal.2)))
  obtain ⟨μ, hμ, ρ, 𝒢, p1, p2, projection_eq_of_bracket_eq_zero⟩ := polynomial_criterion_of_level_bounds (g + g) M lv.exists_auxiliary_constant (r + r) (E 10 R) ⟨PolynomialMatrix_4.exists_alg_hom_of_relations 10 exists_common_period_mod_ideal.1, by omega⟩ 𝔥 _ a₂
    (is_admissible_matrix.small_range_lie_subspace_laws.block_lie_subspace_of_description l hγ ha.2.1 sl.le.1 sl.le.2.2.1 h_arg_11129 (PolynomialMatrix_4.le_expansion 10 R) (PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations hR (n0.add n0)))
      (is_admissible_matrix.small_range_lie_subspace_laws.differential_system_matrix_bound c1 s1) (is_admissible_matrix.small_range_lie_subspace_laws.differential_system_matrix_bound c2 s2))
  clear n0
  rw [PolynomialMatrix_4.exp_iterate_add] at hμ p1 p2
  have homogeneous_relation_matrix := fun p p' => ((l.analytic_continuity_1 g r g r).1 p p').1.2
  refine ⟨μ, hμ, ρ, rename (Sum.map id fun k => (π₁ k, π₂ k)) '' 𝒢, ?_, p2, fun p hp p' hp' =>
    Iff.trans (b := polynomial_sum_bound p p' ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion (g + g) (r + r) M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (polynomial_sum_bound a a'))) ?_ ⟨?_, ?_⟩⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨bracket_quadratic_form_le, k, definable_formula_exists_arrays⟩ := p1 F hF
    refine ⟨fun t x h1 h2 => ?_, k, weighted_homogeneous_rename_4 (by rw [Sum.elim_comp_map]; exact definable_formula_exists_arrays)⟩
    rw [aeval_rename]
    exact bracket_quadratic_form_le _ x h1 fun i => h2 _
  · rw [projection_eq_of_bracket_eq_zero, Set.forall_mem_image, EquivariantFiltrationFamily, Set.mem_sep_iff, funext (hπ p hp p' hp')]
    simp only [aeval_rename, Sum.elim_comp_map]
    exact ⟨fun h => ⟨homogeneous_relation_matrix p p' ⟨hp, hp'⟩, h⟩, fun h => h.2⟩
  · rintro ⟨δ, hδ, z, hz, e'⟩
    obtain ⟨s, s0, e⟩ := ((b₂.mem δ).1 hδ).2 z hz.1
    rw [← e'] at e
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (h_mem_1809 z).1 (a₂.mem_auxiliary_sequence_of_small_range.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → is_admissible_matrix.co M p k * is_admissible_matrix.co M p' k' = s * (is_admissible_matrix.co M x k * is_admissible_matrix.co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := exists_injective_matrix_extension k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (polarization_symm ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', spe_100⟩ := b.sep p' hp' y a2.1 (polarization_symm ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, spe_100 ▸ a2, e2 ▸ spe_100 ▸ a3⟩
  · rintro ⟨δ, hδ, δ', prime_measure_eq_3, a1, a2, a3⟩
    obtain ⟨s, s0, e⟩ := ((b.mem δ).1 hδ).2 p hp
    obtain ⟨t, t0, e'⟩ := ((b.mem δ').1 prime_measure_eq_3).2 p' hp'
    obtain ⟨ε, hε, e2⟩ := b₂.sep _ (homogeneous_relation_matrix _ _ ⟨a1.1, a2.1⟩) _ (homogeneous_relation_matrix p p' ⟨hp, hp'⟩) (polarization_symm ⟨s * t, mul_ne_zero s0 t0,
      funext fun k => by
        rw [Pi.smul_apply, hπ _ a1.1 _ a2.1, hπ p hp p' hp', e, e']
        exact mul_mul_mul_comm _ _ _ _⟩)
    exact ⟨ε, hε, _, a₂.mem_auxiliary_sequence_of_small_range.2 ((h_mem_1809 _).2 ⟨_, _, rfl, a1, a2, a3⟩), e2⟩

end differentiable_function_integral_estimate.S
