module

public import P.FlatConditionTranspose_M10269
import P.LowConstUnit_M34025

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure MatrixNormConvexity (r : FinitelyGeneratedRelAlgClosedBase E E) : Prop where
  matrix_norm_scaling_smul : r.MatrixNormScaling
  optional_column_condition : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix κ (Option ι) ℚ)
    (ξ coordinate_values : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • coordinate_values, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) *
        (r.N b (fun o => o.elim ⟨coordinate_values, β'⟩ a) m : ℝ) ^ θ
  optional_row_condition : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) *
        (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.tendsto_of_flat_valuation_transfer ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

private theorem weighted_geometric_mean_bound_of_eq {w y z x θ : ℝ} (h : w ≤ y ^ (1 - θ) * z ^ θ) (hx : 0 ≤ x)
    (hy : y = x) (hz : z = x) : w ≤ x := by
  rwa [hy, hz, ← Real.rpow_add' hx (by norm_num), sub_add_cancel, Real.rpow_one] at h

namespace MatrixNormConvexity
variable {r : FinitelyGeneratedRelAlgClosedBase E E} (h : MatrixNormConvexity r) (ρ : MonotoneSubspacePair r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem flat_condition_transpose : MatrixNormConvexity r.flat_condition_transpose := by
  have e : ∀ {ι : Type} (t : Tag E) (a : ι → Tag E),
      Tag.exi_106 ∘ (fun o : Option ι => o.elim t a) = fun o => o.elim t.exi_106 (Tag.exi_106 ∘ a) :=
    fun _ _ => funext fun o => by cases o <;> rfl
  refine ⟨h.matrix_norm_scaling_smul.flat_condition_transpose, fun b a M ξ coordinate_values β β' θ hθ => ?_, fun b a M ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => ?_⟩
  · simpa only [FilteredMatrixGauge.dual_norm_eq_transpose, e, Tag.exi_106, mul_neg, neg_add] using
      h.optional_row_condition (Tag.exi_106 ∘ a) (Tag.exi_106 ∘ b) M.transpose ξ coordinate_values (-β) (-β') θ hθ
  · simpa only [FilteredMatrixGauge.dual_norm_eq_transpose, e, Tag.exi_106, mul_neg, neg_add] using
      h.optional_column_condition (Tag.exi_106 ∘ a) (Tag.exi_106 ∘ b) M.transpose ζ ζ' (-β) (-β') θ hθ
  · simpa only [FilteredMatrixGauge.tendsto_of_flat_valuation_transfer, FilteredMatrixGauge.dual_norm_eq_transpose, Function.comp_def, Tag.exi_106, neg_zero,
      Matrix.transpose_one, norm_sub_rev] using h.pair ζ ξ

theorem gauge_eq_exp_sq_dist (ξ ζ : E) (c d : ℝ) :
    r.tendsto_of_flat_valuation_transfer ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have z : ∀ (x : E) (t : ℝ), (fun _ : Unit => (⟨x, t⟩ : Tag E)) = Tag.up t ∘ fun _ => ⟨x, 0⟩ :=
    fun x t => funext fun _ => Tag.ext rfl (zero_add t).symm
  have hp := h.pair ξ ζ
  rw [FilteredMatrixGauge.tendsto_of_flat_valuation_transfer] at hp
  rw [FilteredMatrixGauge.tendsto_of_flat_valuation_transfer, z ξ c, h.matrix_norm_scaling_smul.col, z ζ d, h.matrix_norm_scaling_smul.row, hp, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

theorem upper_convex_combo_le (ξ coordinate_values : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • coordinate_values, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨coordinate_values, c'⟩ ⊔ ρ.low b := by
  have hx := weighted_geometric_mean_bound_of_eq (h.optional_column_condition b ![(⟨ξ, c⟩ : Tag E), ⟨coordinate_values, c'⟩] (fun _ _ => 1) ξ coordinate_values c c' θ hθ)
    (FiniteNormBounds.filtered_matrix_bound_nonneg r b _) (FiniteNormBounds.filtered_matrix_bound_duplicate_col ρ b ![⟨ξ, c⟩, ⟨coordinate_values, c'⟩] 0)
    (FiniteNormBounds.filtered_matrix_bound_duplicate_col ρ b ![⟨ξ, c⟩, ⟨coordinate_values, c'⟩] 1)
  rw [← FiniteNormBounds.high_pair]
  refine (FiniteNormBounds.relative_measure_of_rank ρ.M).le_sup_of_rel_le ?_ ?_
  · show ρ.M.rel _ _ ≤ ρ.M.rel _ _
    rw [← FiniteNormBounds.high_option_1, ρ.high_low_pairing, ρ.high_low_pairing]
    exact ENNReal.ofReal_le_ofReal hx
  · show ρ.M.rel _ _ ≠ ⊤
    rw [ρ.high_low_pairing]
    exact ENNReal.ofReal_ne_top

theorem inf_le_lower_convex_combo (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤
      ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  have hx := weighted_geometric_mean_bound_of_eq (h.optional_row_condition ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩] a (fun _ _ => 1) ζ ζ' d d' θ hθ)
    (FiniteNormBounds.filtered_matrix_bound_nonneg r _ a) (FiniteNormBounds.filtered_matrix_bound_duplicate_row ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 0)
    (FiniteNormBounds.filtered_matrix_bound_duplicate_row ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 1)
  rw [← FiniteNormBounds.low_pair_eq_inf]
  show OrderDual.toDual _ ≤
    OrderDual.toDual (ρ.low ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩]) ⊔ OrderDual.toDual (ρ.high a)
  refine (FiniteNormBounds.relative_measure_of_rank ρ.M).exists_dual_coordinate_expansion.le_sup_of_rel_le ?_ ?_ <;>
    dsimp only [FiniteNormBounds.RelativeLatticeMeasure.exists_dual_coordinate_expansion, FiniteNormBounds.relative_measure_of_rank, _root_.ofDual_sup,
      OrderDual.ofDual_toDual]
  · rw [← FiniteNormBounds.low_option, ρ.high_low_pairing, ρ.high_low_pairing]
    exact ENNReal.ofReal_le_ofReal hx
  · rw [ρ.high_low_pairing]
    exact ENNReal.ofReal_ne_top

private def tagged_sublattice : FiniteNormBounds.TaggedLattice E (ρ.Sub Unit) where
  __ := FiniteNormBounds.relative_measure_of_rank ρ.M
  U := ρ.U
  K := ρ.K
  representation_identity := ρ.representation_identity
  norm_eq_1 := ρ.norm_eq_1
  pair ξ ζ c d := (ρ.eval_relations_eq_zero_iff _ _).trans (by rw [h.gauge_eq_exp_sq_dist])
  upper_convex_combo_le ξ coordinate_values c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.upper_convex_combo_le ρ ξ coordinate_values c c' hθ b
  inf_le_lower_convex_combo ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.inf_le_lower_convex_combo ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := FiniteNormBounds.rel_high_shift h.matrix_norm_scaling_smul ρ c (fun _ : Unit => u) b
    simp only [MonotoneSubspacePair.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    FiniteNormBounds.rel_inf_sup_transport (FiniteNormBounds.norm_pull_common_shift h.matrix_norm_scaling_smul c) ρ
      (ρ.pull (FiniteNormBounds.tag_scale_order_hom E c) (FiniteNormBounds.tag_scale_order_hom E c)) u₀ u₁ u k b i hi

private def dual_tagged_sublattice : FiniteNormBounds.TaggedLattice E (ρ.Sub Unit)ᵒᵈ where
  __ := (FiniteNormBounds.relative_measure_of_rank ρ.M).exists_dual_coordinate_expansion
  U t := OrderDual.toDual (ρ.K t.exi_106)
  K t := OrderDual.toDual (ρ.U t.exi_106)
  representation_identity _ _ h := ρ.norm_eq_1 ⟨h.1.symm, neg_le_neg h.2⟩
  norm_eq_1 _ _ h := ρ.representation_identity ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.eval_relations_eq_zero_iff _ _).trans
    (by rw [Tag.exi_106, Tag.exi_106, h.gauge_eq_exp_sq_dist, norm_sub_rev]; congr 2; ring)
  upper_convex_combo_le ξ coordinate_values c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.inf_le_lower_convex_combo ρ ξ coordinate_values (-c) (-c') hθ (Tag.exi_106 ∘ b)).trans
      (ρ.norm_eq_1 ⟨rfl, by simp only [Tag.exi_106]; linarith⟩)
  inf_le_lower_convex_combo ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.upper_convex_combo_le ρ ζ ζ' (-d) (-d') hθ (Tag.exi_106 ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := FiniteNormBounds.rel_low_shift h.matrix_norm_scaling_smul ρ (-c) (Tag.exi_106 ∘ b) (fun _ : Unit => u.exi_106)
    simp only [MonotoneSubspacePair.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg,
      ← FiniteNormBounds.dual_tag_up] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := FiniteNormBounds.rel_sup_inf_transport (FiniteNormBounds.norm_pull_common_shift h.matrix_norm_scaling_smul (-c)) ρ
      (ρ.pull (FiniteNormBounds.tag_scale_order_hom E (-c)) (FiniteNormBounds.tag_scale_order_hom E (-c)))
      u₀.exi_106 u₁.exi_106 u.exi_106 k.exi_106 (Tag.exi_106 ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, FiniteNormBounds.dual_tag_up]
    exact this

theorem upper_lattice_intersection_bound (ξ coordinate_values : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨coordinate_values, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨coordinate_values, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • coordinate_values, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (tagged_sublattice h ρ).tendsto_relative_weight_interpolation ξ coordinate_values c c' hθ ⟨κ, inferInstance, b, rfl⟩

theorem upper_shift_decomposition (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (tagged_sublattice h ρ).split ξ e c β ⟨κ, inferInstance, b, rfl⟩

theorem lower_shift_intersection_le (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤
      ρ.K ⟨ζ, d⟩ := by
  have hn : ∀ t : Tag E, t.exi_106.exi_106 = t := fun t => Tag.ext rfl (neg_neg t.h)
  have H := (dual_tagged_sublattice h ρ).split ζ e (-d) (-β) (B := OrderDual.toDual (ρ.high a))
    ⟨ι, inferInstance, Tag.exi_106 ∘ a, by
      show univ.inf (OrderDual.toDual ∘ ρ.U ∘ a) = _
      exact Finset.inf_congr rfl fun i _ =>
        congrArg (fun t => OrderDual.toDual (ρ.U t)) (hn (a i)).symm⟩
  simp only [dual_tagged_sublattice, Tag.exi_106, neg_neg, sub_neg_eq_add, neg_add', ← _root_.toDual_inf,
    ← _root_.toDual_sup, OrderDual.toDual_le_toDual] at H
  rw [sup_comm (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩),
    sup_inf_assoc_of_le _ (le_sup_right : ρ.K ⟨ζ, d⟩ ≤ ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ _)]
  refine sup_le le_rfl (le_trans (le_inf (inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le))
    ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans ?_)) H)
  exact (sup_inf_assoc_of_le _ inf_le_left).le.trans
    (sup_le (le_sup_of_le_right (inf_comm _ _).le) le_sup_left)

end MatrixNormConvexity
end Ari_102.FiniteConfigurations
