module

public import P.FlatConditionTranspose_M10269
public import P.PowUnit_M60539
public import P.TendstoOfFlatValuationTransfer_M63203

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteNormBounds

def relative_measure_of_rank (M : CompleteStrictRank.{0} ℚ) : RelativeLatticeMeasure (M.toint_102.Sub Unit) where
  rel := M.rel
  of_le := M.ree_100
  inf := M.rel_inf_right
  sup A B := by simpa only [int_102.Sub.map_one_1, int_102.Sub.comap_valuation_eq_one_iff_3] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

private theorem unit_matrix_of_one : (Matrix.of fun _ _ => (1 : ℚ) : Matrix Unit Unit ℚ) = 1 := by
  ext; simp

private theorem test_columns_one_eq_sup {ι : Type} [Fintype ι] {M : int_102.{0} ℚ} (U : ι → M.Sub Unit) :
    exists_independent_test_columns (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) U = univ.sup U := by
  simp only [exists_independent_test_columns, int_102.Sub.homogeneous_gradient_estimate, Matrix.of_apply, unit_matrix_of_one, int_102.Sub.map_one_1]

private theorem rank_minor_ones_eq_inf {κ : Type} [Fintype κ] {M : int_102.{0} ℚ} (K : κ → M.Sub Unit) :
    exists_complementary_rank_minor (Matrix.of fun _ (_ : Unit) => (1 : ℚ)) K = univ.inf K :=
  Finset.inf_congr rfl fun k _ =>
    (congrArg (fun t : Matrix Unit Unit ℚ => (K k).exi_108 t) unit_matrix_of_one).trans (int_102.Sub.comap_valuation_eq_one_iff_3 _)

section differential_membership_iff
variable {C R : Type} [Preorder C] [Preorder R] {r r' : FilteredMatrixGauge C R} {ι κ infinite_place_bounds_1 : Type}
  [Fintype ι] [Fintype κ] [Fintype infinite_place_bounds_1]

private theorem unit_family_action_eq (ρ : MonotoneSubspacePair r) (u : C) : ρ.high (fun _ : Unit => u) = ρ.U u := by
  simp [MonotoneSubspacePair.high]

private theorem low_const_unit (ρ : MonotoneSubspacePair r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by
  simp [MonotoneSubspacePair.low]

theorem high_low_filtration_comparison (ρ : MonotoneSubspacePair r) (ρ' : MonotoneSubspacePair r') (b₀ : infinite_place_bounds_1 → R) (a : ι → C) (b : κ → R) :
    ρ.SubspaceCorrespondence ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := MonotoneSubspacePair.SubspaceCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b
    (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) (Matrix.of fun _ (_ : Unit) => (1 : ℚ))
    (1 : Matrix Unit Unit ℚ)
  simp only [test_columns_one_eq_sup, rank_minor_ones_eq_inf, int_102.Sub.map_one_1, int_102.Sub.pow_unit_1] at h
  exact h

theorem subspace_correspondence_sup_low (ρ : MonotoneSubspacePair r) (ρ' : MonotoneSubspacePair r') (b₀ : infinite_place_bounds_1 → R) (u : C) :
    ρ.SubspaceCorrespondence ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [unit_family_action_eq, MonotoneSubspacePair.low] using
    high_low_filtration_comparison ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem subspace_correspondence_high_inf_sup_low (ρ : MonotoneSubspacePair r) (ρ' : MonotoneSubspacePair r') (b₀ : infinite_place_bounds_1 → R) (a : ι → C) (k : R) :
    ρ.SubspaceCorrespondence ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa only [low_const_unit] using high_low_filtration_comparison ρ ρ' b₀ a (fun _ : Unit => k)

theorem high_option_1 (ρ : MonotoneSubspacePair r) (u : C) (a : ι → C) :
    ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a := by
  simp [MonotoneSubspacePair.high, univ_option, Finset.insertNone, Function.comp_def]

theorem low_option (ρ : MonotoneSubspacePair r) (k : R) (b : κ → R) :
    ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b := by
  simp [MonotoneSubspacePair.low, univ_option, Finset.insertNone, Function.comp_def]

theorem high_pair (ρ : MonotoneSubspacePair r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [MonotoneSubspacePair.high, Finset.univ_fin2]

theorem low_pair_eq_inf (ρ : MonotoneSubspacePair r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [MonotoneSubspacePair.low, Finset.univ_fin2]

theorem filtered_matrix_bound_nonneg (r : FilteredMatrixGauge C R) (b : κ → R) (a : ι → C) : 0 ≤ r.filtered_matrix_bound b a :=
  NNReal.coe_nonneg _

theorem filtered_matrix_bound_duplicate_col (ρ : MonotoneSubspacePair r) (b : κ → R) (a : ι → C) (i : ι) :
    r.filtered_matrix_bound b (fun o : Option ι => o.elim (a i) a) = r.filtered_matrix_bound b a := by
  have hi : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (Finset.mem_univ i)
  have h := ρ.high_low_pairing (fun o : Option ι => o.elim (a i) a) b
  rw [high_option_1, sup_eq_right.2 hi, ρ.high_low_pairing] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (filtered_matrix_bound_nonneg _ _ _) (filtered_matrix_bound_nonneg _ _ _)).1 h).symm

theorem filtered_matrix_bound_duplicate_row (ρ : MonotoneSubspacePair r) (b : κ → R) (a : ι → C) (k : κ) :
    r.filtered_matrix_bound (fun o : Option κ => o.elim (b k) b) a = r.filtered_matrix_bound b a := by
  have hk : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (Finset.mem_univ k)
  have h := ρ.high_low_pairing a (fun o : Option κ => o.elim (b k) b)
  rw [low_option, inf_eq_right.2 hk, ρ.high_low_pairing] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (filtered_matrix_bound_nonneg _ _ _) (filtered_matrix_bound_nonneg _ _ _)).1 h).symm

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : MonotoneSubspacePair r) (ρ' : MonotoneSubspacePair r')
include hN

theorem rel_inf_sup_transport (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have key {r₀ : FilteredMatrixGauge C R} (σ : MonotoneSubspacePair r₀) :
      σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b)) (σ.U u ⊔ σ.K k) =
        σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b))
          (σ.U u ⊔ σ.low b ⊔ (σ.high ![u₀, u] ⊓ σ.K k ⊔ σ.low b)) :=
    (relative_measure_of_rank σ.M).rel_sup_eq_of_le
      (by rw [high_pair]; exact inf_le_left.trans (sup_le_sup_right le_sup_left _))
      (by rw [high_pair]; exact le_sup_right)
      ((Finset.inf_le (f := σ.K ∘ b) (Finset.mem_univ i)).trans (σ.norm_eq_1 hi))
  rw [key ρ', key ρ, MonotoneSubspacePair.SubspaceCorrespondence.subspace_comparison_of_norm_scaling hN ((subspace_correspondence_sup_low ρ ρ' b u₀).inf (subspace_correspondence_sup_low ρ ρ' b u₁))
    ((subspace_correspondence_sup_low ρ ρ' b u).sup (subspace_correspondence_high_inf_sup_low ρ ρ' b ![u₀, u] k)), ENNReal.coe_one, one_mul]

theorem rel_sup_inf_transport (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  have key {r₀ : FilteredMatrixGauge C R} (σ : MonotoneSubspacePair r₀) :
      σ.M.rel (σ.K k ⊓ σ.U u) (σ.K k₀ ⊓ σ.high a ⊔ σ.K k₁ ⊓ σ.high a) =
        σ.M.rel (σ.high (fun _ : Unit => u) ⊓ σ.K k ⊔ σ.low fun _ : Unit => k₀)
          (σ.high a ⊓ σ.K k₀ ⊔ σ.low (fun _ : Unit => k₀) ⊔
            (σ.high a ⊓ σ.K k₁ ⊔ σ.low fun _ : Unit => k₀)) := by
    rw [unit_family_action_eq, low_const_unit, inf_comm (σ.U u), inf_comm (σ.high a), inf_comm (σ.high a),
      ← sup_sup_distrib_right]
    exact (relative_measure_of_rank σ.M).rel_eq_rel_sup_of_inf_le (S := σ.high a)
      (inf_le_right.trans
        ((σ.representation_identity hi).trans (Finset.le_sup (f := σ.U ∘ a) (Finset.mem_univ i))))
      (sup_le inf_le_right inf_le_right) le_sup_left
  rw [key ρ', key ρ, MonotoneSubspacePair.SubspaceCorrespondence.subspace_comparison_of_norm_scaling hN (subspace_correspondence_high_inf_sup_low ρ ρ' _ _ k)
    ((subspace_correspondence_high_inf_sup_low ρ ρ' _ a k₀).sup (subspace_correspondence_high_inf_sup_low ρ ρ' _ a k₁)), ENNReal.coe_one, one_mul]
end differential_membership_iff

def tag_scale_order_hom (C : Type) (c : ℝ) : Tag C →o Tag C :=
  ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem dual_tag_up {C : Type} (c : ℝ) (t : Tag C) : (t.up c).exi_106 = t.exi_106.up (-c) :=
  Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : FinitelyGeneratedRelAlgClosedBase C R} (h : r.MatrixNormScaling) (ρ : MonotoneSubspacePair r) {ι κ : Type} [Fintype ι]
  [Fintype κ]
include h

theorem norm_pull_common_shift (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (tag_scale_order_hom C c) (tag_scale_order_hom R c)).N b a m = 1 * r.N b a m := by
  show r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m = 1 * r.N b a m
  rw [one_mul]
  apply NNReal.eq
  rw [h.row, h.col, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem rel_high_shift (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) =
      .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.high_low_pairing, ρ.high_low_pairing, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.col b a _ c)

theorem rel_low_shift (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) =
      .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.high_low_pairing, ρ.high_low_pairing, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row b a _ c)

end Ari_102.FiniteConfigurations.FiniteNormBounds
