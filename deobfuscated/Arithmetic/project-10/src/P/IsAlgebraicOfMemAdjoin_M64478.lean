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

theorem eval_pair_mem_lattice_comparison (e : MatrixExpression R A ι) : (e.eval U, e.eval V) ∈ lattice_product_comparison U V ι := subset_closure ⟨e, rfl⟩

theorem pow_pair_mem_comparison (a : A) : ((U a).pow ι, (V a).pow ι) ∈ lattice_product_comparison U V ι := by
  obtain ⟨e, he⟩ := exists_unit_factorization_at_simple_root.{u} (R := R) a ι
  simpa only [he] using e.eval_pair_mem_lattice_comparison (U := U) (V := V)

theorem mem_joint_closure_iff : (S, S') ∈ lattice_product_comparison U V ι ↔ ∃ e : ℕ → MatrixExpression R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [lattice_product_comparison, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, h⟩
    choose e he using hx
    obtain rfl : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    exact ⟨e, h.fst_nhds, h.snd_nhds⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨_, fun n => ⟨e n, rfl⟩, h.prodMk_nhds h'⟩

theorem lattice_comparison_direct_sum (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (B, B') ∈ lattice_product_comparison U V κ) :
    (S.sum_index_submodule B, S'.sum_index_submodule B') ∈ lattice_product_comparison U V (ι ⊕ κ) := by
  obtain ⟨e, h₁, h₂⟩ := mem_joint_closure_iff.1 h
  obtain ⟨e', h₁', h₂'⟩ := mem_joint_closure_iff.1 h'
  exact mem_joint_closure_iff.2 ⟨fun n => (e n).sum_index_submodule (e' n), ContinuousMatrixMaps_1.tendsto_sum_index_submodule h₁ h₁', ContinuousMatrixMaps_1.tendsto_sum_index_submodule h₂ h₂'⟩

theorem lattice_comparison_map {t : Matrix κ ι R} (ht : matrix_row_condition t) (h : (S, S') ∈ lattice_product_comparison U V ι) :
    (S.map t, S'.map t) ∈ lattice_product_comparison U V κ := by
  obtain ⟨e, h₁, h₂⟩ := mem_joint_closure_iff.1 h
  exact mem_joint_closure_iff.2 ⟨fun n => (e n).map t ht, ContinuousMatrixMaps_1.tendsto_matrix_map t h₁, ContinuousMatrixMaps_1.tendsto_matrix_map t h₂⟩

theorem lattice_comparison_inf_preimage (t : Matrix κ ι R) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (B, B') ∈ lattice_product_comparison U V κ) :
    (S ⊓ B.exi_108 t, S' ⊓ B'.exi_108 t) ∈ lattice_product_comparison U V ι := by
  obtain ⟨e, h₁, h₂⟩ := mem_joint_closure_iff.1 h
  obtain ⟨e', h₁', h₂'⟩ := mem_joint_closure_iff.1 h'
  exact mem_joint_closure_iff.2 ⟨fun n => .presentation_condition_combine t (e n) (e' n),
    ContinuousMatrixMaps_1.tendsto_inf_1 h₁ (ContinuousMatrixMaps_1.tendsto_matrix_preimage t h₁'), ContinuousMatrixMaps_1.tendsto_inf_1 h₂ (ContinuousMatrixMaps_1.tendsto_matrix_preimage t h₂')⟩

theorem lattice_comparison_map_sup (t : Matrix κ ι R) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (B, B') ∈ lattice_product_comparison U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ lattice_product_comparison U V κ := by
  classical
  simpa only [map_sum_index_from_cols, Sub.map_one_1] using lattice_comparison_map (row_condition_from_cols_identity t) (lattice_comparison_direct_sum h h')

theorem lattice_product_comparison_map [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (polynomial_criterion_of_level_bounds : t * s = 1)
    (h : (S, S') ∈ lattice_product_comparison U V ι) : (S.exi_108 s, S'.exi_108 s) ∈ lattice_product_comparison U V κ := by
  have hle : ∀ X : M.toint_102.Sub ι, X.map t ⊓ X.exi_108 s = X.exi_108 s := fun X => inf_eq_right.2 <| by
    rw [← Sub.map_one_1 (X.exi_108 s), ← polynomial_criterion_of_level_bounds, ← Sub.ring_map_comp_compatible]
    exact map_monomial_1 t (map_comap_le_1 s X)
  simpa only [hle] using lattice_comparison_inf_preimage s (lattice_comparison_map (row_condition_iff_right_inverse.2 ⟨s, polynomial_criterion_of_level_bounds⟩) h) h

theorem lattice_product_sup_mem (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (T, T') ∈ lattice_product_comparison U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ lattice_product_comparison U V ι := by
  classical
  simpa only [Sub.map_one_1] using lattice_comparison_map_sup 1 h h'

theorem lattice_product_comparison_inf (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (T, T') ∈ lattice_product_comparison U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ lattice_product_comparison U V ι := by
  classical
  simpa only [Sub.comap_valuation_eq_one_iff_3] using lattice_comparison_inf_preimage 1 h h'

theorem le_of_lattice_product_comparison (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ lattice_product_comparison U V ι) : S ≤ S' :=
  closure_minimal (by rintro _ ⟨e, rfl⟩; exact e.eval_mono hUV) ContinuousMatrixMaps_1.is_closed_submodule_le h

theorem mem_closure_iff_algebraic : S ∈ is_algebraic_of_mem_adjoin_1 U ι ↔ ∃ e : ℕ → MatrixExpression R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  simp only [is_algebraic_of_mem_adjoin_1, Set.mem_ofPred_eq, mem_joint_closure_iff, and_self]

theorem is_closed_matrix_lift : IsClosed (is_algebraic_of_mem_adjoin_1 U ι) := isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem mem_matrix_lift_of_comparison {f : A → A} (h : (S, S') ∈ lattice_product_comparison V (U ∘ f) ι) : S' ∈ is_algebraic_of_mem_adjoin_1 U ι :=
  let ⟨e, _, h₂⟩ := mem_joint_closure_iff.1 h
  mem_closure_iff_algebraic.2 ⟨fun n => (e n).matrix_expression_transport f, by simpa only [eval_reindexed_expression] using h₂⟩

theorem exists_matrix_expression_approximation (h : S ∈ is_algebraic_of_mem_adjoin_1 U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : MatrixExpression R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := mem_closure_iff_algebraic.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rwa [edist_comm]⟩

namespace subobject_family_relation

theorem subspace_comparison_of_norm_scaling (hI : subobject_family_relation U V) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (T, T') ∈ lattice_product_comparison U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h₁, h₂⟩ := mem_joint_closure_iff.1 h
  obtain ⟨e', h₁', h₂'⟩ := mem_joint_closure_iff.1 h'
  exact tendsto_nhds_unique (ContinuousMatrixMaps_1.tendsto_rel_zero_of_map h₂ h₂')
    ((ContinuousMatrixMaps_1.tendsto_rel_zero_of_map h₁ h₁').congr fun n => (hI ι _ _).symm)

theorem lattice_product_preserves_edist (hI : subobject_family_relation U V) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (T, T') ∈ lattice_product_comparison U V ι) :
    edist S' T' = edist S T := by
  rw [ContinuousMatrixMaps_1.edist_eq_rel_add_rel, ContinuousMatrixMaps_1.edist_eq_rel_add_rel, hI.subspace_comparison_of_norm_scaling h h', hI.subspace_comparison_of_norm_scaling h' h]

theorem valuation_le_iff_inv_mul_mem_comap (hI : subobject_family_relation U V) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (T, T') ∈ lattice_product_comparison U V ι) : S' ≤ T' ↔ S ≤ T :=
  ⟨fun hle => M.strict (hI.subspace_comparison_of_norm_scaling h h' ▸ M.ree_100 hle), fun hle => M.strict (hI.subspace_comparison_of_norm_scaling h h' ▸ M.ree_100 hle)⟩

theorem plane_interpolation_bound (hI : subobject_family_relation U V) (h : (S, S') ∈ lattice_product_comparison U V ι) (h' : (S, T') ∈ lattice_product_comparison U V ι) : S' = T' :=
  le_antisymm ((hI.valuation_le_iff_inv_mul_mem_comap h h').2 le_rfl) ((hI.valuation_le_iff_inv_mul_mem_comap h' h).2 le_rfl)

theorem exists_lattice_product_partner (hI : subobject_family_relation U V) (h : S ∈ is_algebraic_of_mem_adjoin_1 U ι) : ∃ S', (S, S') ∈ lattice_product_comparison U V ι := by
  obtain ⟨e, he⟩ := mem_closure_iff_algebraic.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    simpa only [EMetric.cauchySeq_iff, hI.lattice_product_preserves_edist (eval_pair_mem_lattice_comparison _) (eval_pair_mem_lattice_comparison _)] using he.cauchySeq
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', mem_joint_closure_iff.2 ⟨e, he, hS'⟩⟩

theorem lattice_product_comparison_comp (hI : subobject_family_relation U V) {f : A → A} {S'' : M.toint_102.Sub ι} (h : (S, S') ∈ lattice_product_comparison U (U ∘ f) ι)
    (h' : (S', S'') ∈ lattice_product_comparison U V ι) : (S, S'') ∈ lattice_product_comparison U (V ∘ f) ι := by
  obtain ⟨e, h₁, h₂⟩ := mem_joint_closure_iff.1 h
  refine mem_joint_closure_iff.2 ⟨e, h₁, ?_⟩
  simp only [← eval_reindexed_expression] at h₂ ⊢
  simpa only [EMetric.tendsto_nhds, hI.lattice_product_preserves_edist (eval_pair_mem_lattice_comparison _) h'] using h₂
end subobject_family_relation
end MatrixExpression

end Ari_102
