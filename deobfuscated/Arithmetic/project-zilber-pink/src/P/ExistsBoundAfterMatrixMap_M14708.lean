module

public import P.MemSwappedProductIff_M28216

@[expose] public section

open Finset Matrix
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousMatrixOperators
open int_102 int_102.Sub
variable {C R : Type} [Preorder C] [Preorder R] {r r' : FilteredMatrixGauge C R}
  {ι κ κ' μ ν ν' infinite_place_bounds_1 : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype infinite_place_bounds_1]

section one
variable (ρ : MonotoneSubspacePair r)

theorem high_low_pairing (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = r.N b a fun _ _ => 1 := by
  rw [MonotoneSubspacePair.high, MonotoneSubspacePair.low, ← test_columns_one_eq_sup, ← rank_minor_ones_eq_inf, ρ.rel_eq]
  congr 2
  ext k i
  simp [mul_apply]

theorem eval_relations_eq_zero_iff (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = r.N (fun _ : Unit => b) (fun _ : Unit => a) 1 := by
  have h := high_low_pairing ρ (fun _ : Unit => a) fun _ : Unit => b
  have one : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
  simpa [MonotoneSubspacePair.high, MonotoneSubspacePair.low, one] using h

theorem rel_inf_eq_add {M : RelativeSubmoduleMeasure.{0} ℚ} (X P P' : M.toint_102.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P + M.rel (X ⊓ P) P' := by
  rw [← M.rel_inf_right, ← inf_assoc, M.rel_add (inf_le_left : X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.rel_inf_right, M.rel_inf_right]

theorem norm_sum_elim_complementary_minors (a : ι → C) (b : κ → R) (b' : κ' → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (p' : Matrix κ' ν ℚ) :
    r.N b a (p * q) + ρ.M.rel (exists_independent_test_columns q (ρ.U ∘ a) ⊓ exists_complementary_rank_minor p (ρ.K ∘ b)) (exists_complementary_rank_minor p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p' * q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, complementary_minor_inf, rel_inf_eq_add]

theorem kernel_pullback_product (b₀ : infinite_place_bounds_1 → R) (m : Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).exi_108 m = exists_complementary_rank_minor (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd : μ × infinite_place_bounds_1 → infinite_place_bounds_1)) :=
  complementary_minor_submatrix_prod m _
end one

variable (ρ : MonotoneSubspacePair r) (ρ' : MonotoneSubspacePair r') (b₀ : infinite_place_bounds_1 → R)

inductive Com_101 : ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → C) (b : κ → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) :
      Com_101 (exists_independent_test_columns q (ρ.U ∘ a) ⊓ exists_complementary_rank_minor p (ρ.K ∘ b)) (exists_independent_test_columns q (ρ'.U ∘ a) ⊓ exists_complementary_rank_minor p (ρ'.K ∘ b))

inductive RelatedMatrixImages : ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν : Type} [Fintype ν] {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : Com_101 ρ ρ' X X') (m : Matrix μ ν ℚ) :
      RelatedMatrixImages (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)

variable {ρ ρ' b₀}

theorem Com_101.sum_index_submodule {X : ρ.Sub ν} {X' : ρ'.Sub ν} {Y : ρ.Sub ν'} {Y' : ρ'.Sub ν'} (h : Com_101 ρ ρ' X X')
    (h' : Com_101 ρ ρ' Y Y') : Com_101 ρ ρ' (X.sum_index_submodule Y) (X'.sum_index_submodule Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, test_columns_sum_submodule, complementary_minor_sum_submodule, sum_index_submodule_inf] using
    Com_101.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')

theorem Com_101.inter_complementary_minor_comparison {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : Com_101 ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    Com_101 ρ ρ' (X ⊓ exists_complementary_rank_minor p' (ρ.K ∘ b')) (X' ⊓ exists_complementary_rank_minor p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, complementary_minor_inf, inf_assoc] using
    Com_101.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')

namespace RelatedMatrixImages
variable {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}

theorem ana_100 (hA : RelatedMatrixImages ρ ρ' b₀ A A') (hB : RelatedMatrixImages ρ ρ' b₀ B B') : RelatedMatrixImages ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [map_sum_index_from_cols, ← sup_sup_distrib_right] using RelatedMatrixImages.mk (b₀ := b₀) (h.sum_index_submodule h') (fromCols m m')

theorem map (t : Matrix κ ι ℚ) (hA : RelatedMatrixImages ρ ρ' b₀ A A') :
    RelatedMatrixImages ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.subspace_correspondence_map_sup, Sub.ring_map_comp_compatible, sup_assoc, sup_eq_right.2 (map_pow_le_pow_1 t _)] using
    RelatedMatrixImages.mk (b₀ := b₀) h (t * m)

theorem exi_108 (t : Matrix κ ι ℚ) {B : ρ.Sub κ} {B' : ρ'.Sub κ} (hA : RelatedMatrixImages ρ ρ' b₀ A A')
    (hB : RelatedMatrixImages ρ ρ' b₀ B B') : RelatedMatrixImages ρ ρ' b₀ (A ⊓ B.exi_108 t) (A' ⊓ B'.exi_108 t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [matrix_map_sup_formula, matrix_map_sup_formula, kernel_pullback_product, kernel_pullback_product]
  exact .mk ((h.sum_index_submodule h').inter_complementary_minor_comparison _ _) _

theorem log_quadratic_bound (hA : RelatedMatrixImages ρ ρ' b₀ A A') (hB : RelatedMatrixImages ρ ρ' b₀ B B') : RelatedMatrixImages ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [comap_valuation_eq_one_iff_3] using hA.exi_108 1 hB

theorem mul_lower_le_error (hA : RelatedMatrixImages ρ ρ' b₀ A A') : (ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  obtain ⟨h, m⟩ := hA
  exact ⟨le_sup_right, le_sup_right⟩
end RelatedMatrixImages

theorem Com_101.rel_ne_top_of_generic_fiberwise {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : Com_101 ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ.M.rel X (exists_complementary_rank_minor p' (ρ.K ∘ b')) ≠ ∞ := by
  obtain ⟨a, b, q, p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (norm_sum_elim_complementary_minors ρ a b b' q p p').le)

theorem RelatedMatrixImages.rel_ne_top_of_generic_fiberwise {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : RelatedMatrixImages ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, kernel_pullback_product]
  exact h.rel_ne_top_of_generic_fiberwise _ _

variable {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = c * r.N b a m)
include hN

theorem Com_101.subspace_comparison_of_norm_scaling {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : Com_101 ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ'.M.rel X' (exists_complementary_rank_minor p' (ρ'.K ∘ b')) = c * ρ.M.rel X (exists_complementary_rank_minor p' (ρ.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p * q)))).1 ?_
  rw [norm_sum_elim_complementary_minors, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, norm_sum_elim_complementary_minors]

theorem RelatedMatrixImages.relative_invariant_scale {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : RelatedMatrixImages ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c * ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, kernel_pullback_product, kernel_pullback_product]
  exact h.subspace_comparison_of_norm_scaling hN _ _

theorem RelatedMatrixImages.subspace_comparison_of_norm_scaling {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι} (hA : RelatedMatrixImages ρ ρ' b₀ A A') (hB : RelatedMatrixImages ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have h := (hA.ana_100 hB).relative_invariant_scale hN
  rw [ρ.M.rel_add hB.mul_lower_le_error.1 le_sup_right, ρ'.M.rel_add hB.mul_lower_le_error.2 le_sup_right, hB.relative_invariant_scale hN, mul_add,
    ρ.M.rel_sup_right_1, ρ'.M.rel_sup_right_1] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.rel_ne_top_of_generic_fiberwise)).1 h

end Ari_102.FiniteConfigurations.ContinuousMatrixOperators
