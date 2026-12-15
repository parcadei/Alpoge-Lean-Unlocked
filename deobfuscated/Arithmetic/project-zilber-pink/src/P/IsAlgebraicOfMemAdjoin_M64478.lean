module
public import P.ExistsUnitFactorizationAtSimpleRoot_M61388
public import P.SymmRelTriangle_M64032

@[expose] public section

open Filter Topology
open scoped ENNReal Ari_102.ContinuousMatrixMaps_1
noncomputable section
namespace Ari_102
universe u
open int_102 int_102.Sub

namespace MatrixExpression
variable {R : Type} [CommRing R] {A : Type} {M : CompleteStrictRank.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def lattice_product_comparison (U V : A → M.toint_102.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toint_102.Sub ι × M.toint_102.Sub ι) :=
  closure (Set.range fun e : MatrixExpression R A ι => (e.eval U, e.eval V))

def is_algebraic_of_mem_adjoin_1 (U : A → M.toint_102.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toint_102.Sub ι) := {S | (S, S) ∈ lattice_product_comparison U U ι}

def subobject_family_relation (U V : A → M.toint_102.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : MatrixExpression R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toint_102.Sub Unit} {S S' T T' : M.toint_102.Sub ι} {B B' : M.toint_102.Sub κ}

theorem eval_pair_mem_lattice_comparison (e : MatrixExpression R A ι) : (e.eval U, e.eval V) ∈ lattice_product_comparison U V ι :=
  subset_closure ⟨e, rfl⟩

theorem pow_pair_mem_comparison (a : A) : ((U a).pow ι, (V a).pow ι) ∈ lattice_product_comparison U V ι := by
  obtain ⟨e, he⟩ := exists_unit_factorization_at_simple_root.{u} (R := R) a ι
  simpa only [he] using eval_pair_mem_lattice_comparison (U := U) (V := V) e

theorem mem_joint_closure_iff : (S, S') ∈ lattice_product_comparison U V ι ↔ ∃ e : ℕ → MatrixExpression R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [lattice_product_comparison, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, hlim⟩
    choose e he using hx
    have hx' : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    subst hx'
    exact ⟨e, (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨fun n => ((e n).eval U, (e n).eval V), fun n => ⟨e n, rfl⟩, h1.prodMk_nhds h2⟩

theorem lattice_comparison_direct_sum (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (B, B') ∈ lattice_product_comparison U V κ) :
    (S.sum_index_submodule B, S'.sum_index_submodule B') ∈ lattice_product_comparison U V (ι ⊕ κ) := by
  obtain ⟨e, h1, h2⟩ := mem_joint_closure_iff.1 h
  obtain ⟨e', h_loc_21736, h2'⟩ := mem_joint_closure_iff.1 h'
  exact mem_joint_closure_iff.2 ⟨fun n => .sum_index_submodule (e n) (e' n), ContinuousMatrixMaps_1.tendsto_sum_index_submodule h1 h_loc_21736,
      ContinuousMatrixMaps_1.tendsto_sum_index_submodule h2 h2'⟩

theorem lattice_comparison_map {t : Matrix κ ι R} (ht : matrix_row_condition t) (h : (S, S') ∈ lattice_product_comparison U V ι) :
    (S.map t, S'.map t) ∈ lattice_product_comparison U V κ := by
  obtain ⟨e, h1, h2⟩ := mem_joint_closure_iff.1 h
  exact mem_joint_closure_iff.2 ⟨fun n => .map t ht (e n), ContinuousMatrixMaps_1.tendsto_matrix_map t h1,
      ContinuousMatrixMaps_1.tendsto_matrix_map t h2⟩

theorem lattice_comparison_inf_preimage (t : Matrix κ ι R) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (B, B') ∈ lattice_product_comparison U V κ) :
    (S ⊓ B.exi_108 t, S' ⊓ B'.exi_108 t) ∈ lattice_product_comparison U V ι := by
  obtain ⟨e, h1, h2⟩ := mem_joint_closure_iff.1 h
  obtain ⟨e', h_loc_21736, h2'⟩ := mem_joint_closure_iff.1 h'
  exact mem_joint_closure_iff.2 ⟨fun n => .presentation_condition_combine t (e n) (e' n),
      ContinuousMatrixMaps_1.tendsto_inf_1 h1 (ContinuousMatrixMaps_1.tendsto_matrix_preimage t h_loc_21736),
    ContinuousMatrixMaps_1.tendsto_inf_1 h2 (ContinuousMatrixMaps_1.tendsto_matrix_preimage t h2')⟩

theorem lattice_comparison_map_sup (t : Matrix κ ι R) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (B, B') ∈ lattice_product_comparison U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ lattice_product_comparison U V κ := by
  classical
  simpa only [Sub.map_sum_index_from_cols, Sub.map_one_1] using
    lattice_comparison_map (row_condition_from_cols_identity t) (lattice_comparison_direct_sum h h')

theorem lattice_product_comparison_map [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (polynomial_criterion_of_level_bounds : t * s = 1)
    (h : (S, S') ∈ lattice_product_comparison U V ι) : (S.exi_108 s, S'.exi_108 s) ∈ lattice_product_comparison U V κ := by
  have ht : matrix_row_condition t := row_condition_iff_right_inverse.2 ⟨s, polynomial_criterion_of_level_bounds⟩
  have hle : ∀ X : M.toint_102.Sub ι, X.map t ⊓ X.exi_108 s = X.exi_108 s := fun X =>
    inf_eq_right.2 fun y hy => ⟨_, hy, by rw [matrix_action_comp_1, polynomial_criterion_of_level_bounds, one_matrix_action]⟩
  simpa only [hle] using lattice_comparison_inf_preimage s (lattice_comparison_map ht h) h

theorem lattice_product_sup_mem (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (T, T') ∈ lattice_product_comparison U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ lattice_product_comparison U V ι := by
  classical
  simpa only [Sub.map_one_1] using lattice_comparison_map_sup (1 : Matrix ι ι R) h h'

theorem lattice_product_comparison_inf (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (T, T') ∈ lattice_product_comparison U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ lattice_product_comparison U V ι := by
  classical
  simpa only [Sub.comap_valuation_eq_one_iff_3] using lattice_comparison_inf_preimage (1 : Matrix ι ι R) h h'

theorem le_of_lattice_product_comparison (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ lattice_product_comparison U V ι) : S ≤ S' :=
  closure_minimal (Set.range_subset_iff.2 fun e => eval_mono hUV e) ContinuousMatrixMaps_1.is_closed_submodule_le h

theorem mem_closure_iff_algebraic : S ∈ is_algebraic_of_mem_adjoin_1 U ι ↔ ∃ e : ℕ → MatrixExpression R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  show (S, S) ∈ lattice_product_comparison U U ι ↔ _
  exact mem_joint_closure_iff.trans (exists_congr fun _ => and_self_iff)

theorem is_closed_matrix_lift : IsClosed (is_algebraic_of_mem_adjoin_1 U ι) :=
  isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem mem_matrix_lift_of_comparison {f : A → A} (h : (S, S') ∈ lattice_product_comparison V (U ∘ f) ι) : S' ∈ is_algebraic_of_mem_adjoin_1 U ι := by
  obtain ⟨e, -, h2⟩ := mem_joint_closure_iff.1 h
  exact mem_closure_iff_algebraic.2 ⟨fun n => (e n).matrix_expression_transport f, by simpa only [eval_reindexed_expression] using h2⟩

theorem exists_matrix_expression_approximation (h : S ∈ is_algebraic_of_mem_adjoin_1 U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : MatrixExpression R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := mem_closure_iff_algebraic.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rw [edist_comm]; exact hn⟩

namespace subobject_family_relation

theorem subspace_comparison_of_norm_scaling (hI : subobject_family_relation U V) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (T, T') ∈ lattice_product_comparison U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h1, h2⟩ := mem_joint_closure_iff.1 h
  obtain ⟨e', h_loc_21736, h2'⟩ := mem_joint_closure_iff.1 h'
  refine tendsto_nhds_unique (ContinuousMatrixMaps_1.tendsto_rel_zero_of_map h2 h2') ?_
  simpa only [hI ι] using ContinuousMatrixMaps_1.tendsto_rel_zero_of_map h1 h_loc_21736

theorem lattice_product_preserves_edist (hI : subobject_family_relation U V) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (T, T') ∈ lattice_product_comparison U V ι) :
    edist S' T' = edist S T := by
  rw [ContinuousMatrixMaps_1.edist_eq_rel_add_rel, ContinuousMatrixMaps_1.edist_eq_rel_add_rel, hI.subspace_comparison_of_norm_scaling h h', hI.subspace_comparison_of_norm_scaling h' h]

theorem valuation_le_iff_inv_mul_mem_comap (hI : subobject_family_relation U V) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (T, T') ∈ lattice_product_comparison U V ι) : S' ≤ T' ↔ S ≤ T := by
  have key : ∀ X Y : M.toint_102.Sub ι, X ≤ Y ↔ M.rel X Y = 0 := fun _ _ => ⟨M.ree_100, M.strict⟩
  rw [key, key, hI.subspace_comparison_of_norm_scaling h h']

theorem plane_interpolation_bound (hI : subobject_family_relation U V) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (S, T') ∈ lattice_product_comparison U V ι) : S' = T' :=
  edist_eq_zero.1 (by rw [hI.lattice_product_preserves_edist h h', edist_self])

theorem exists_lattice_product_partner (hI : subobject_family_relation U V) (h : S ∈ is_algebraic_of_mem_adjoin_1 U ι) : ∃ S', (S, S') ∈ lattice_product_comparison U V ι := by
  obtain ⟨e, he⟩ := mem_closure_iff_algebraic.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 he.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [hI.lattice_product_preserves_edist (eval_pair_mem_lattice_comparison (e m)) (eval_pair_mem_lattice_comparison (e n))]
    exact hN m hm n hn
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', mem_joint_closure_iff.2 ⟨e, he, hS'⟩⟩

theorem lattice_product_comparison_comp (hI : subobject_family_relation U V) {f : A → A} {S'' : M.toint_102.Sub ι} (h : (S, S') ∈ lattice_product_comparison U (U ∘ f) ι)
    (h' : (S', S'') ∈ lattice_product_comparison U V ι) : (S, S'') ∈ lattice_product_comparison U (V ∘ f) ι := by
  obtain ⟨e, h1, h2⟩ := mem_joint_closure_iff.1 h
  refine mem_joint_closure_iff.2 ⟨e, h1, ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at h2 ⊢
  have key : ∀ n, edist ((e n).eval (V ∘ f)) S'' = edist ((e n).eval (U ∘ f)) S' := fun n => by
    simpa only [eval_reindexed_expression] using hI.lattice_product_preserves_edist (eval_pair_mem_lattice_comparison ((e n).matrix_expression_transport f)) h'
  simpa only [key] using h2
end subobject_family_relation
end MatrixExpression

end Ari_102
