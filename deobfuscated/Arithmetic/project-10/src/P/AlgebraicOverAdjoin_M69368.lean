module

public import P.ExistsBoundAfterMatrixMap_M14708
import P.SymmRelTriangle_M64032

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal Ari_102.ContinuousMatrixMaps_1
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousMatrixOperators
open int_102 int_102.Sub ContinuousMatrixMaps_1 MonotoneSubspacePair
variable {C R : Type} [Preorder C] [Preorder R] {r r' : FilteredMatrixGauge C R} {ρ : MonotoneSubspacePair r} {ρ' : MonotoneSubspacePair r'}
  {ι infinite_place_bounds_1 : Type} [Fintype ι] [Fintype infinite_place_bounds_1] {b₀ : infinite_place_bounds_1 → R}

private def compatible_subspace_pairs (ρ : MonotoneSubspacePair r) (ρ' : MonotoneSubspacePair r') (b₀ : infinite_place_bounds_1 → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | RelatedMatrixImages ρ ρ' b₀ p.1 p.2}

private theorem product_map_composition_property {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α'] [TopologicalSpace β]
    [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ'] {s : Set (α × α')} {t : Set (β × β')}
    {u : Set (γ × γ')} (f : α → β → γ) (f' : α' → β' → γ') (hf : Continuous fun p : α × β => f p.1 p.2)
    (hf' : Continuous fun p : α' × β' => f' p.1 p.2) {a a' b b'} (ha : (a, a') ∈ closure s)
    (hb : (b, b') ∈ closure t) (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun (p : α × α') (q : β × β') => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : CompleteStrictRank.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuous_map_sup_const (L : M.toint_102.Sub κ) :
    Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub ι => p.1.map t ⊔ L :=
  continuous_of_rel_le fun _ _ _ _ => le_add_right ((M.rel_finset_sup_le_integral _ _ _).trans (M.rel_map_le t _ _))
private theorem continuous_inf_comap : Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub κ => p.1 ⊓ p.2.exi_108 t :=
  continuous_of_rel_le fun _ _ _ _ => (M.relation_inf_le_add _ _ _ _).trans (add_le_add le_rfl (M.rel_comap_le t _ _))
end ops

private theorem algebraic_over_adjoin {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : SubspaceCorrespondence ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (compatible_subspace_pairs ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (RelatedMatrixImages.mk (.mk a b q p) m)
  | sup _ _ h_arg_9163 h_arg_14040 =>
    exact product_map_composition_property (· ⊔ ·) (· ⊔ ·) ContinuousMatrixMaps_1.continuous_sup_1 ContinuousMatrixMaps_1.continuous_sup_1
      h_arg_9163 h_arg_14040 fun _ h _ h' => RelatedMatrixImages.ana_100 h h'
  | inf _ _ h_arg_9163 h_arg_14040 =>
    exact product_map_composition_property (· ⊓ ·) (· ⊓ ·) ContinuousMatrixMaps_1.continuous_submodule_inf ContinuousMatrixMaps_1.continuous_submodule_inf
      h_arg_9163 h_arg_14040 fun _ h _ h' => RelatedMatrixImages.log_quadratic_bound h h'
  | @map ι κ _ _ t _ _ _ ih =>
    exact product_map_composition_property (fun A _ : ρ.Sub ι => A.map t ⊔ (ρ.low b₀).pow κ)
      (fun A _ : ρ'.Sub ι => A.map t ⊔ (ρ'.low b₀).pow κ) (continuous_map_sup_const t ((ρ.low b₀).pow κ))
      (continuous_map_sup_const t ((ρ'.low b₀).pow κ)) ih ih fun _ h _ _ => RelatedMatrixImages.map t h
  | @comap ι κ _ _ t _ _ _ _ _ _ h_arg_9163 h_arg_14040 =>
    exact product_map_composition_property (fun (A : ρ.Sub ι) (B : ρ.Sub κ) => A ⊓ B.exi_108 t)
      (fun (A : ρ'.Sub ι) (B : ρ'.Sub κ) => A ⊓ B.exi_108 t) (continuous_inf_comap t) (continuous_inf_comap t)
      h_arg_9163 h_arg_14040 fun _ h _ h' => RelatedMatrixImages.exi_108 t h h'
  | lim _ lim lim' ih =>
    exact isClosed_closure.mem_of_tendsto ((tendsto_iff_rel_sum_tendsto_zero.2 lim).prodMk_nhds (tendsto_iff_rel_sum_tendsto_zero.2 lim')) (.of_forall ih)

theorem subspace_correspondence_pair {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
    (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : SubspaceCorrespondence ρ ρ' b₀ ι A A') (hB : SubspaceCorrespondence ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have closed : IsClosed {p : (ρ.Sub ι × ρ'.Sub ι) × ρ.Sub ι × ρ'.Sub ι |
      ρ'.M.rel p.1.2 p.2.2 = c * ρ.M.rel p.1.1 p.2.1} :=
    isClosed_eq (continuous_rel.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuous_rel.comp (continuous_fst.fst.prodMk continuous_snd.fst)))
  have mem : ((A, A'), (B, B')) ∈ closure (compatible_subspace_pairs ρ ρ' b₀ ι ×ˢ compatible_subspace_pairs ρ ρ' b₀ ι) := by
    rw [closure_prod_eq]
    exact ⟨algebraic_over_adjoin hA, algebraic_over_adjoin hB⟩
  exact closed.closure_subset_iff.2 (fun _ h => RelatedMatrixImages.subspace_comparison_of_norm_scaling hN h.1 h.2) mem

end Ari_102.FiniteConfigurations.ContinuousMatrixOperators
