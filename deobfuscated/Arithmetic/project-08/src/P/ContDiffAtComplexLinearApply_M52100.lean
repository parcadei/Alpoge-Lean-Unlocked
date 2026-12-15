module

public import P.Core_M91773
public import P.IsAlgebraicOfMemAdjoin_M64478

@[expose] public section

open Filter Topology
open scoped ENNReal Ari_102.ContinuousMatrixMaps_1
noncomputable section
namespace Ari_102.FiniteMatrixCorrespondence
open Closed_1 MatrixExpression

variable {T : Closed_1} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

theorem transform_mem_of_mem_1 (φ : ℝ) (hS : S ∈ T.C ι) : T.exists_group_factorization φ S ∈ T.L ι := T.matrix_mem φ S hS

theorem group_factorization_absorb {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.exists_group_factorization φ (T.exists_group_factorization φ' S) = T.exists_group_factorization φ S := by
  rw [exists_group_factorization, exists_group_factorization, exists_group_factorization, sup_assoc, sup_eq_right.2 (span_power_bound_antitone_1 h origin_mem_unit_cone_1)]

theorem factorization_sup (φ : ℝ) (S X : T.Sub ι) : T.exists_group_factorization φ (S ⊔ X) = T.exists_group_factorization φ S ⊔ T.exists_group_factorization φ X := sup_sup_distrib_right _ _ _

theorem factorization_map_sup (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.exists_group_factorization φ (S.map t) = (T.exists_group_factorization φ S).map t ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow κ) := by
  have le : (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)).map t ≤ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow κ) := by
    rw [← map_end_pow_apply φ t origin_mem_unit_cone_1]
    exact (transform_le_transform_iff φ (T.matrix_mem_1 t _ origin_mem_unit_cone_1) origin_mem_unit_cone_1).2 (int_102.Sub.map_pow_le_pow_1 t _)
  rw [exists_group_factorization, exists_group_factorization, int_102.Sub.subspace_correspondence_map_sup, sup_assoc, sup_eq_right.2 le]

theorem map_sum_index_submodule_1 (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.exists_group_factorization φ (S.sum_index_submodule B) = (T.exists_group_factorization φ S).sum_index_submodule (T.exists_group_factorization φ B) := by
  rw [exists_group_factorization, exists_group_factorization, exists_group_factorization, int_102.Sub.sum_index_submodule_sup, int_102.Sub.pow_sum_index, scale_sum_index φ origin_mem_unit_cone_1 origin_mem_unit_cone_1]

theorem translate_phase_shift (φ t : ℝ) (hS : S ∈ T.C ι) : T.exists_group_factorization φ (T.exists_uniform_valuation_bound_of_is_algebraic t S) = T.exists_uniform_valuation_bound_of_is_algebraic t (T.exists_group_factorization (φ - t) S) := T.shift_sup_initial t φ S hS

theorem limit_eval_mem_l (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → MatrixExpression ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
  T.closed _ S (fun n => T.toCommensurableSublatticeFamily.eval_mem_of_sup_inf_closed hU (e n)) (ContinuousMatrixMaps_1.tendsto_iff_rel_sum_tendsto_zero.1 h)

theorem mem_intertwining_lift (gen : T.toCommensurableSublatticeFamily.GeneralPosition_1 U) (hS : S ∈ T.L ι) : S ∈ is_algebraic_of_mem_adjoin_1 (M := T.toCompleteStrictRank) U ι := by
  choose e he using fun n : ℕ => gen.2 ι S hS (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine mem_closure_iff_algebraic.2 ⟨e, ContinuousMatrixMaps_1.tendsto_iff_rel_sum_tendsto_zero.2 ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => (add_comm _ _).trans_le (he n).le

theorem map_eval_eq_eval_map (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : MatrixExpression ℤ A ι) :
    (e.eval fun a => T.exists_uniform_valuation_bound_of_is_algebraic t (U a)) = T.exists_uniform_valuation_bound_of_is_algebraic t (e.eval U) := by
  have mem : ∀ {ι : Type} [Fintype ι] (e : MatrixExpression ℤ A ι), e.eval U ∈ T.C ι := fun e =>
    T.matrix_card_le _ (T.toCommensurableSublatticeFamily.eval_mem_of_sup_inf_closed hU e)
  induction e with
  | gen a => rfl
  | sum_index_submodule e e' ih ih' => rw [eval, eval, ih, ih', scale_sum_index t (mem e) (mem e')]
  | map p _ e ih => rw [eval, eval, ih, map_end_pow_apply t p (mem e)]
  | presentation_condition_combine p e e' ih ih' => rw [eval, eval, ih, ih', scale_inf_comap t p (mem e) (mem e')]

theorem tendsto_eval_scaled (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → MatrixExpression ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.exists_uniform_valuation_bound_of_is_algebraic t (U a)) atTop (𝓝 (T.exists_uniform_valuation_bound_of_is_algebraic t S)) := by
  have hS := T.matrix_card_le _ (limit_eval_mem_l hU h)
  refine ContinuousMatrixMaps_1.tendsto_iff_rel_sum_tendsto_zero.2 ((ContinuousMatrixMaps_1.tendsto_iff_rel_sum_tendsto_zero.1 h).congr fun n => ?_)
  have he := T.matrix_card_le _ (T.toCommensurableSublatticeFamily.eval_mem_of_sup_inf_closed hU (e n))
  rw [map_eval_eq_eval_map hU, rel_transform_eq t he hS, rel_transform_eq t hS he]

variable (U V) in
structure IntegralSymplecticAffineMap : Prop where
  gen : T.toCommensurableSublatticeFamily.GeneralPosition_1 U
  mem : ∀ a, V a ∈ T.L Unit
  isom : subobject_family_relation (M := T.toCompleteStrictRank) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.exists_uniform_valuation_bound_of_is_algebraic t (U a) ∧ V a' = T.exists_uniform_valuation_bound_of_is_algebraic t (V a)

namespace IntegralSymplecticAffineMap
variable (c : IntegralSymplecticAffineMap U V)
include c

theorem exists_lattice_product_partner (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι := by
  obtain ⟨S', h⟩ := c.isom.exists_lattice_product_partner (mem_intertwining_lift c.gen hS)
  obtain ⟨e, -, he⟩ := mem_joint_closure_iff.1 h
  exact ⟨S', limit_eval_mem_l c.mem he, h⟩

theorem power_pair_mem_lattice_comparison : (T.o.pow ι, T.o.pow ι) ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι := by
  obtain ⟨a, h, h'⟩ := c.base
  simpa only [h, h'] using pow_pair_mem_comparison (M := T.toCompleteStrictRank) (ι := ι) (U := U) (V := V) a

theorem lattice_comparison_translate (t : ℝ) (h : (S, S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι) :
    (T.exists_uniform_valuation_bound_of_is_algebraic t S, T.exists_uniform_valuation_bound_of_is_algebraic t S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι := by
  choose σ hU hV using c.shift t
  obtain ⟨e, h₁, h₂⟩ := mem_joint_closure_iff.1 h
  refine mem_joint_closure_iff.2 ⟨fun n => (e n).matrix_expression_transport σ, ?_, ?_⟩
  · simpa only [eval_reindexed_expression, Function.comp_def, hU] using tendsto_eval_scaled c.gen.1 t h₁
  · simpa only [eval_reindexed_expression, Function.comp_def, hV] using tendsto_eval_scaled c.mem t h₂

theorem lattice_comparison_scale (φ : ℝ) (h : (S, S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι) :
    (T.exists_group_factorization φ S, T.exists_group_factorization φ S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι := lattice_product_sup_mem h (c.lattice_comparison_translate φ c.power_pair_mem_lattice_comparison)
end IntegralSymplecticAffineMap

variable (U V) in
structure SubspaceCorrespondence (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  exists_group_factorization : ∀ φ, (T.exists_group_factorization φ S, T.exists_group_factorization φ S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι

namespace SubspaceCorrespondence

theorem exists_root_reflection_matrix (gen : T.toCommensurableSublatticeFamily.GeneralPosition_1 U) (hS : S ∈ T.C ι) : SubspaceCorrespondence U U S S :=
  ⟨hS, hS, fun φ => mem_intertwining_lift gen (transform_mem_of_mem_1 φ hS)⟩

theorem ana_100 (h : SubspaceCorrespondence U V S S') (h' : SubspaceCorrespondence U V X X') : SubspaceCorrespondence U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
    rw [factorization_sup, factorization_sup]
    exact lattice_product_sup_mem (h.exists_group_factorization φ) (h'.exists_group_factorization φ)⟩

theorem sum_index_submodule (h : SubspaceCorrespondence U V S S') (h' : SubspaceCorrespondence U V B B') : SubspaceCorrespondence U V (S.sum_index_submodule B) (S'.sum_index_submodule B') :=
  ⟨T.matrix_mem_closed _ h.left _ h'.left, T.matrix_mem_closed _ h.right _ h'.right, fun φ => by
    rw [map_sum_index_submodule_1, map_sum_index_submodule_1]
    exact lattice_comparison_direct_sum (h.exists_group_factorization φ) (h'.exists_group_factorization φ)⟩
end SubspaceCorrespondence

namespace IntegralSymplecticAffineMap
variable (c : IntegralSymplecticAffineMap U V)
include c

theorem pair_mem_lattice_comparison (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : (S, S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι) :
    SubspaceCorrespondence U V S S' := ⟨hS, hS', fun φ => c.lattice_comparison_scale φ h⟩

theorem subspace_correspondence_apply (a : A) : SubspaceCorrespondence U V (U a) (V a) :=
  c.pair_mem_lattice_comparison (T.matrix_card_le _ (c.gen.1 a)) (T.matrix_card_le _ (c.mem a)) (eval_pair_mem_lattice_comparison (.gen a))

theorem subspace_correspondence_pow : SubspaceCorrespondence U V (T.o.pow ι) (T.o.pow ι) := c.pair_mem_lattice_comparison origin_mem_unit_cone_1 origin_mem_unit_cone_1 c.power_pair_mem_lattice_comparison

theorem exists_subspace_correspondence (hS : S ∈ T.C ι) : ∃ S', SubspaceCorrespondence U V S S' := by
  choose W mem hW using fun n : ℕ => c.exists_lattice_product_partner (transform_mem_of_mem_1 n hS)
  obtain ⟨S', hS', e⟩ := T.limit W mem fun n => by
    have h := c.lattice_comparison_scale n (hW (n + 1))
    rw [group_factorization_absorb (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.plane_interpolation_bound (hW n) h
  refine ⟨S', hS, hS', fun φ => ?_⟩
  have h := c.lattice_comparison_scale φ (hW ⌈φ⌉₊)
  rwa [← e, ← exists_group_factorization, group_factorization_absorb (Nat.le_ceil φ), group_factorization_absorb (Nat.le_ceil φ)] at h

theorem subspace_comparison_of_norm_scaling (h : SubspaceCorrespondence U V S S') (h' : SubspaceCorrespondence U V X X') : T.rel S' X' = T.rel S X :=
  tendsto_nhds_unique (tendsto_relation_of_factorizations h.right h'.right)
    ((tendsto_relation_of_factorizations h.left h'.left).congr fun φ => (c.isom.subspace_comparison_of_norm_scaling (h.exists_group_factorization φ) (h'.exists_group_factorization φ)).symm)

theorem valuation_le_iff_inv_mul_mem_comap (h : SubspaceCorrespondence U V S S') (h' : SubspaceCorrespondence U V X X') : S' ≤ X' ↔ S ≤ X :=
  ⟨fun le => T.strict (c.subspace_comparison_of_norm_scaling h h' ▸ T.ree_100 le), fun le => T.strict (c.subspace_comparison_of_norm_scaling h h' ▸ T.ree_100 le)⟩

theorem plane_interpolation_bound (h : SubspaceCorrespondence U V S S') (h' : SubspaceCorrespondence U V S X') : S' = X' :=
  le_antisymm ((c.valuation_le_iff_inv_mul_mem_comap h h').2 le_rfl) ((c.valuation_le_iff_inv_mul_mem_comap h' h).2 le_rfl)

theorem subspace_correspondence_map (t : Matrix κ ι ℤ) (h : SubspaceCorrespondence U V S S') : SubspaceCorrespondence U V (S.map t) (S'.map t) :=
  ⟨T.matrix_mem_1 t _ h.left, T.matrix_mem_1 t _ h.right, fun φ => by
    rw [factorization_map_sup, factorization_map_sup]
    exact lattice_comparison_map_sup t (h.exists_group_factorization φ) (c.lattice_comparison_translate φ c.power_pair_mem_lattice_comparison)⟩

theorem subspace_correspondence_transform (t : ℝ) (h : SubspaceCorrespondence U V S S') : SubspaceCorrespondence U V (T.exists_uniform_valuation_bound_of_is_algebraic t S) (T.exists_uniform_valuation_bound_of_is_algebraic t S') :=
  ⟨T.iterate_mem_ratio_closure t _ h.left, T.iterate_mem_ratio_closure t _ h.right, fun φ => by
    rw [translate_phase_shift φ t h.left, translate_phase_shift φ t h.right]
    exact c.lattice_comparison_translate t (h.exists_group_factorization _)⟩

theorem subspace_correspondence_comp {f : A → A} {S'' : T.Sub ι} (h : SubspaceCorrespondence U (U ∘ f) S S') (h' : SubspaceCorrespondence U V S' S'') :
    SubspaceCorrespondence U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.lattice_product_comparison_comp (h.exists_group_factorization φ) (h'.exists_group_factorization φ)⟩

theorem subspace_correspondence_inf_step (exists_theta_mem_mul_with_smul_identity : ∀ Y' ∈ T.C ι, ∃ Y, SubspaceCorrespondence U V Y Y') (t : Matrix κ ι ℤ) (h : SubspaceCorrespondence U V S S')
    (h' : SubspaceCorrespondence U V B B') : SubspaceCorrespondence U V (S ⊓ B.exi_108 t) (S' ⊓ B'.exi_108 t) := by
  have key : ∀ {Y Y' : T.Sub ι}, SubspaceCorrespondence U V Y Y' → (Y' ≤ S' ⊓ B'.exi_108 t ↔ Y ≤ S ⊓ B.exi_108 t) := fun hY => by
    rw [le_inf_iff, le_inf_iff, ← int_102.Sub.map_le_iff_le_comap_2, ← int_102.Sub.map_le_iff_le_comap_2, c.valuation_le_iff_inv_mul_mem_comap hY h,
      c.valuation_le_iff_inv_mul_mem_comap (c.subspace_correspondence_map t hY) h']
  obtain ⟨Y, hY⟩ := exists_theta_mem_mul_with_smul_identity _ (T.subspace_correspondence_inf_matrix t _ h.right _ h'.right)
  obtain ⟨Z', int_109⟩ := c.exists_subspace_correspondence (T.subspace_correspondence_inf_matrix t _ h.left _ h'.left)
  rwa [← le_antisymm ((key hY).1 le_rfl) ((c.valuation_le_iff_inv_mul_mem_comap int_109 hY).1 ((key int_109).2 le_rfl))]

open Classical in
def cont_diff_at_complex_linear_apply (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.exists_subspace_correspondence h).choose else S

theorem image_subspace_correspondence (hS : S ∈ T.C ι) : SubspaceCorrespondence U V S (c.cont_diff_at_complex_linear_apply S) := by
  rw [cont_diff_at_complex_linear_apply, dite_eq_left hS]
  exact (c.exists_subspace_correspondence hS).choose_spec

theorem subspace_map_eq (h : SubspaceCorrespondence U V S S') : c.cont_diff_at_complex_linear_apply S = S' := c.plane_interpolation_bound (c.image_subspace_correspondence h.left) h
end IntegralSymplecticAffineMap

end Ari_102.FiniteMatrixCorrespondence
