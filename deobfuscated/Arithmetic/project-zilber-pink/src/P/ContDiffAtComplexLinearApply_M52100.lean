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

private theorem origin_mem_cone : T.o ∈ T.C Unit := by
  simpa only [Closed_1.pow_unit_1] using (origin_mem_unit_cone_1 : T.o.pow Unit ∈ T.C Unit)

private theorem matrix_expression_eval_mem (hU : ∀ a, U a ∈ T.L Unit) (e : MatrixExpression ℤ A ι) : e.eval U ∈ T.C ι :=
  T.matrix_card_le ι (T.toCommensurableSublatticeFamily.eval_mem_of_sup_inf_closed hU e)

theorem transform_mem_of_mem_1 (φ : ℝ) (hS : S ∈ T.C ι) : T.exists_group_factorization φ S ∈ T.L ι := T.matrix_mem φ S hS

theorem group_factorization_absorb {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.exists_group_factorization φ (T.exists_group_factorization φ' S) = T.exists_group_factorization φ S := by
  unfold Closed_1.exists_group_factorization; rw [sup_assoc, sup_eq_right.2 (span_power_bound_antitone_1 h origin_mem_unit_cone_1)]

theorem factorization_sup (φ : ℝ) (S X : T.Sub ι) : T.exists_group_factorization φ (S ⊔ X) = T.exists_group_factorization φ S ⊔ T.exists_group_factorization φ X := by
  unfold Closed_1.exists_group_factorization; exact sup_sup_distrib_right _ _ _

theorem factorization_map_sup (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.exists_group_factorization φ (S.map t) = (T.exists_group_factorization φ S).map t ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow κ) := by
  have hle : (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)).map t ≤ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow κ) := by
    rw [transform_pow φ origin_mem_cone, transform_pow φ origin_mem_cone]; exact int_102.Sub.map_pow_le_pow_1 t _
  unfold Closed_1.exists_group_factorization; rw [int_102.Sub.subspace_correspondence_map_sup, sup_assoc, sup_eq_right.2 hle]

theorem map_sum_index_submodule_1 (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.exists_group_factorization φ (S.sum_index_submodule B) =
    (T.exists_group_factorization φ S).sum_index_submodule (T.exists_group_factorization φ B) := by
  unfold Closed_1.exists_group_factorization; rw [int_102.Sub.sum_index_submodule_sup, int_102.Sub.pow_sum_index, scale_sum_index φ origin_mem_unit_cone_1 origin_mem_unit_cone_1]

theorem translate_phase_shift (φ t : ℝ) (hS : S ∈ T.C ι) : T.exists_group_factorization φ (T.exists_uniform_valuation_bound_of_is_algebraic t S) = T.exists_uniform_valuation_bound_of_is_algebraic t (T.exists_group_factorization (φ - t) S) :=
    T.shift_sup_initial t φ S hS

theorem limit_eval_mem_l (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → MatrixExpression ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
        T.closed _ S (fun n => T.toCommensurableSublatticeFamily.eval_mem_of_sup_inf_closed hU (e n)) (ContinuousMatrixMaps_1.tendsto_iff_rel_sum_tendsto_zero.1 h)

theorem mem_intertwining_lift (gen : T.toCommensurableSublatticeFamily.GeneralPosition_1 U) (hS : S ∈ T.L ι) : S ∈ is_algebraic_of_mem_adjoin_1 (M := T.toCompleteStrictRank) U ι := by
  have h : ∀ n : ℕ, ∃ e : MatrixExpression ℤ A ι, T.rel S (e.eval U) + T.rel (e.eval U) S < (n : ℝ≥0∞)⁻¹ :=
    fun n => gen.2 ι S hS _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose e he using h
  refine MatrixExpression.mem_closure_iff_algebraic.2 ⟨e, ContinuousMatrixMaps_1.tendsto_iff_rel_sum_tendsto_zero.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => ?_
  rw [add_comm]; exact (he n).le

theorem map_eval_eq_eval_map (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : MatrixExpression ℤ A ι) :
    (e.eval fun a => T.exists_uniform_valuation_bound_of_is_algebraic t (U a)) = T.exists_uniform_valuation_bound_of_is_algebraic t (e.eval U) := by
  induction e with
  | gen a => rfl
  | sum_index_submodule e e' ih ih' =>
    simp only [MatrixExpression.eval]; rw [ih, ih', scale_sum_index t (matrix_expression_eval_mem hU e) (matrix_expression_eval_mem hU e')]
  | map g _ e ih => simp only [MatrixExpression.eval]; rw [ih, map_end_pow_apply t g (matrix_expression_eval_mem hU e)]
  | presentation_condition_combine g e e' ih ih' =>
    simp only [MatrixExpression.eval]; rw [ih, ih', scale_inf_comap t g (matrix_expression_eval_mem hU e) (matrix_expression_eval_mem hU e')]

theorem tendsto_eval_scaled (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → MatrixExpression ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.exists_uniform_valuation_bound_of_is_algebraic t (U a)) atTop (𝓝 (T.exists_uniform_valuation_bound_of_is_algebraic t S)) := by
  have hS := T.matrix_card_le ι (limit_eval_mem_l hU h)
  refine (?_ : Tendsto (fun n => T.exists_uniform_valuation_bound_of_is_algebraic t ((e n).eval U)) atTop _).congr
      fun n => (map_eval_eq_eval_map hU t (e n)).symm
  rw [ContinuousMatrixMaps_1.tendsto_iff_rel_sum_tendsto_zero] at h ⊢
  refine h.congr fun n => ?_
  rw [rel_transform_eq t (matrix_expression_eval_mem hU _) hS, rel_transform_eq t hS (matrix_expression_eval_mem hU _)]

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
  obtain ⟨a, hU, hV⟩ := c.base
  have h := pow_pair_mem_comparison (M := T.toCompleteStrictRank) (U := U) (V := V) (ι := ι) a
  rwa [hU, hV] at h

theorem lattice_comparison_translate (t : ℝ) (h : (S, S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι) :
    (T.exists_uniform_valuation_bound_of_is_algebraic t S, T.exists_uniform_valuation_bound_of_is_algebraic t S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι := by
  obtain ⟨e, hU, hV⟩ := mem_joint_closure_iff.1 h
  choose f hfU h_ne_zero_128 using fun a => c.shift t a
  have log_104 : U ∘ f = fun a => T.exists_uniform_valuation_bound_of_is_algebraic t (U a) := funext hfU
  have polynomial_eval_at_point : V ∘ f = fun a => T.exists_uniform_valuation_bound_of_is_algebraic t (V a) := funext h_ne_zero_128
  refine mem_joint_closure_iff.2 ⟨fun n => (e n).matrix_expression_transport f, ?_, ?_⟩
  · simp only [MatrixExpression.eval_reindexed_expression, log_104]; exact tendsto_eval_scaled c.gen.1 t hU
  · simp only [MatrixExpression.eval_reindexed_expression, polynomial_eval_at_point]; exact tendsto_eval_scaled c.mem t hV

theorem lattice_comparison_scale (φ : ℝ) (h : (S, S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι) :
    (T.exists_group_factorization φ S, T.exists_group_factorization φ S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι :=
        lattice_product_sup_mem h (c.lattice_comparison_translate φ c.power_pair_mem_lattice_comparison)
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
  rw [factorization_sup, factorization_sup]; exact lattice_product_sup_mem (h.exists_group_factorization φ) (h'.exists_group_factorization φ)⟩

theorem sum_index_submodule (h : SubspaceCorrespondence U V S S') (h' : SubspaceCorrespondence U V B B') : SubspaceCorrespondence U V (S.sum_index_submodule B) (S'.sum_index_submodule B') :=
    ⟨T.matrix_mem_closed _ h.left _ h'.left, T.matrix_mem_closed _ h.right _ h'.right, fun φ => by
  rw [map_sum_index_submodule_1, map_sum_index_submodule_1]; exact lattice_comparison_direct_sum (h.exists_group_factorization φ) (h'.exists_group_factorization φ)⟩
end SubspaceCorrespondence

namespace IntegralSymplecticAffineMap
variable (c : IntegralSymplecticAffineMap U V)
include c

theorem pair_mem_lattice_comparison (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : (S, S') ∈ lattice_product_comparison (M := T.toCompleteStrictRank) U V ι) :
    SubspaceCorrespondence U V S S' := ⟨hS, hS', fun φ => c.lattice_comparison_scale φ h⟩

theorem subspace_correspondence_apply (a : A) : SubspaceCorrespondence U V (U a) (V a) :=
    c.pair_mem_lattice_comparison (T.matrix_card_le Unit (c.gen.1 a)) (T.matrix_card_le Unit (c.mem a))
    (eval_pair_mem_lattice_comparison (M := T.toCompleteStrictRank) (MatrixExpression.gen a : MatrixExpression ℤ A Unit))

theorem subspace_correspondence_pow : SubspaceCorrespondence U V (T.o.pow ι) (T.o.pow ι) :=
    c.pair_mem_lattice_comparison origin_mem_unit_cone_1 origin_mem_unit_cone_1 c.power_pair_mem_lattice_comparison

theorem exists_subspace_correspondence (hS : S ∈ T.C ι) : ∃ S', SubspaceCorrespondence U V S S' := by
  choose W h_mem_374 h_le_8422 using fun n : ℕ => c.exists_lattice_product_partner (transform_mem_of_mem_1 n hS)
  have step : ∀ n : ℕ, W n = W (n + 1) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) := fun n => by
    have h := c.lattice_comparison_scale (n : ℝ) (h_le_8422 (n + 1))
    rw [group_factorization_absorb (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.plane_interpolation_bound (h_le_8422 n) h
  obtain ⟨S', hS', hlim⟩ := T.limit W h_mem_374 step
  refine ⟨S', hS, hS', fun φ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge φ
  have h := c.lattice_comparison_scale φ (h_le_8422 n)
  rwa [← hlim n, show S' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) = T.exists_group_factorization n S' from rfl, group_factorization_absorb hn, group_factorization_absorb hn] at h

theorem subspace_comparison_of_norm_scaling (h : SubspaceCorrespondence U V S S') (h' : SubspaceCorrespondence U V X X') : T.rel S' X' = T.rel S X := by
  rw [T.relative_measure_eq_of_le S h.left X h'.left, T.relative_measure_eq_of_le S' h.right X' h'.right]
  refine iSup_congr fun n => ?_
  have e := c.isom.subspace_comparison_of_norm_scaling (lattice_product_sup_mem (h.exists_group_factorization n) (h'.exists_group_factorization n)) (h'.exists_group_factorization n)
  rw [← factorization_sup, ← factorization_sup] at e
  exact e

theorem valuation_le_iff_inv_mul_mem_comap (h : SubspaceCorrespondence U V S S') (h' : SubspaceCorrespondence U V X X') : S' ≤ X' ↔ S ≤ X := by
  have e := c.subspace_comparison_of_norm_scaling h h'
  exact ⟨fun hle => T.strict (by rw [← e]; exact T.ree_100 hle),
    fun hle => T.strict (by rw [e]; exact T.ree_100 hle)⟩

theorem plane_interpolation_bound (h : SubspaceCorrespondence U V S S') (h' : SubspaceCorrespondence U V S X') : S' = X' :=
    le_antisymm ((c.valuation_le_iff_inv_mul_mem_comap h h').2 le_rfl) ((c.valuation_le_iff_inv_mul_mem_comap h' h).2 le_rfl)

theorem subspace_correspondence_map (t : Matrix κ ι ℤ) (h : SubspaceCorrespondence U V S S') : SubspaceCorrespondence U V (S.map t) (S'.map t) :=
    ⟨T.matrix_mem_1 t S h.left, T.matrix_mem_1 t S' h.right, fun φ => by
  rw [factorization_map_sup, factorization_map_sup]; exact lattice_comparison_map_sup t (h.exists_group_factorization φ) (c.lattice_comparison_translate φ c.power_pair_mem_lattice_comparison)⟩

theorem subspace_correspondence_transform (t : ℝ) (h : SubspaceCorrespondence U V S S') : SubspaceCorrespondence U V (T.exists_uniform_valuation_bound_of_is_algebraic t S) (T.exists_uniform_valuation_bound_of_is_algebraic t S') :=
    ⟨T.iterate_mem_ratio_closure t S h.left, T.iterate_mem_ratio_closure t S' h.right, fun φ => by
  rw [translate_phase_shift φ t h.left, translate_phase_shift φ t h.right]; exact c.lattice_comparison_translate t (h.exists_group_factorization (φ - t))⟩

theorem subspace_correspondence_comp {f : A → A} {S'' : T.Sub ι} (h : SubspaceCorrespondence U (U ∘ f) S S') (h' : SubspaceCorrespondence U V S' S'') :
    SubspaceCorrespondence U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.lattice_product_comparison_comp (h.exists_group_factorization φ) (h'.exists_group_factorization φ)⟩

theorem subspace_correspondence_inf_step (exists_theta_mem_mul_with_smul_identity : ∀ Y' ∈ T.C ι, ∃ Y, SubspaceCorrespondence U V Y Y') (t : Matrix κ ι ℤ)
    (h : SubspaceCorrespondence U V S S')
    (h' : SubspaceCorrespondence U V B B') : SubspaceCorrespondence U V (S ⊓ B.exi_108 t) (S' ⊓ B'.exi_108 t) := by
  obtain ⟨Y', hY⟩ := c.exists_subspace_correspondence (T.subspace_correspondence_inf_matrix t S h.left B h'.left)
  obtain ⟨Z, int_109⟩ := exists_theta_mem_mul_with_smul_identity _ (T.subspace_correspondence_inf_matrix t S' h.right B' h'.right)
  suffices e : Y' = S' ⊓ B'.exi_108 t by rwa [← e]
  refine le_antisymm (le_inf ((c.valuation_le_iff_inv_mul_mem_comap hY h).2 inf_le_left) (int_102.Sub.map_le_iff_le_comap_2.1
    ((c.valuation_le_iff_inv_mul_mem_comap (c.subspace_correspondence_map t hY) h').2 (int_102.Sub.map_le_iff_le_comap_2.2 inf_le_right)))) ?_
  refine (c.valuation_le_iff_inv_mul_mem_comap int_109 hY).2 (le_inf ((c.valuation_le_iff_inv_mul_mem_comap int_109 h).1 inf_le_left) (int_102.Sub.map_le_iff_le_comap_2.1 ?_))
  exact (c.valuation_le_iff_inv_mul_mem_comap (c.subspace_correspondence_map t int_109) h').1 (int_102.Sub.map_le_iff_le_comap_2.2 inf_le_right)

open Classical in
def cont_diff_at_complex_linear_apply (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.exists_subspace_correspondence h).choose else S

theorem image_subspace_correspondence (hS : S ∈ T.C ι) : SubspaceCorrespondence U V S (c.cont_diff_at_complex_linear_apply S) := by
  unfold IntegralSymplecticAffineMap.cont_diff_at_complex_linear_apply; simp only [hS, ↓reduceDIte]; exact (c.exists_subspace_correspondence hS).choose_spec

theorem subspace_map_eq (h : SubspaceCorrespondence U V S S') : c.cont_diff_at_complex_linear_apply S = S' := c.plane_interpolation_bound (c.image_subspace_correspondence h.left) h
end IntegralSymplecticAffineMap

end Ari_102.FiniteMatrixCorrespondence
