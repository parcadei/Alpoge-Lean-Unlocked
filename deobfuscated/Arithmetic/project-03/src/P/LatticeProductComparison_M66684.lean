module

public import P.ExistsThresholdForLogBound_M45441
public import P.PowUnit_M60539
import P.ExistsBoundedIndexSpanningFamily_M22145
import P.RatioMultiplierMono_M87874

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixMethods
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def residue_basis_lifts_of_injective_matrix {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem map_residue_lifts (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : cast_int_matrix R (residue_basis_lifts_of_injective_matrix t) = residue_basis_lifts_of_injective_matrix (cast_int_matrix R t) := by
  ext k (i | j) <;> simp [residue_basis_lifts_of_injective_matrix, one_apply]

section Graph
variable {K : Type} [Field K] {M : Fin_101.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev lattice_product_comparison : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).sum_index_submodule Λ ⊓ exi_108 (residue_basis_lifts_of_injective_matrix t) ⊥

omit [DecidableEq ι] in
theorem mem_block_constraint_iff {x : ι ⊕ κ → M.W} : x ∈ (lattice_product_comparison t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ arithmeticAction_1 M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [mem_inf_iff_1, mem_sum_index_submodule_iff, subfield_condition_top, true_and, mem_matrix_preimage_iff, mem_bot_of_empty_variables, residue_basis_lifts_of_injective_matrix, arithmetic_action_from_cols, arithmetic_action_neg_1, one_matrix_action,
    add_neg_eq_zero]

theorem map_lattice_product_fst : (lattice_product_comparison t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.exi_108 t := by
  refine ext_apply_of_mem fun y => ?_
  simp only [variable_pow_eq_sum_iff_map, mem_block_constraint_iff, mem_matrix_preimage_iff, arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (arithmeticAction_1 M.W t y), ⟨hy, rfl⟩, rfl⟩

theorem comparison_inf_projection_kernel : lattice_product_comparison t Λ ⊓ exi_108 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => mem_bot_of_empty_variables.2 ?_
  obtain ⟨hx, h₀⟩ := mem_inf_iff_1.1 hx
  rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero] at h₀
  have h₁ := ((mem_block_constraint_iff t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm

theorem rank_comparison_eq_multiplier : Fin_101.eta_100 (lattice_product_comparison t Λ) = Fin_101.eta_100 (M := M) (Λ.exi_108 t) := by
  rw [Fin_101.weight_eq_map_add_inf_ker (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), map_lattice_product_fst, comparison_inf_projection_kernel, Fin_101.bottom_weight_eq_zero, add_zero]

omit [DecidableEq ι] in
theorem map_sum_top_eq_top (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).sum_index_submodule Λ).map (residue_basis_lifts_of_injective_matrix t) = ⊤ := by
  rw [residue_basis_lifts_of_injective_matrix, map_sum_index_from_cols, h, top_sup_eq]
end Graph

variable {A : DenseRationalPlaceSystem} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem matrix_image_eq_lattice_product (Λ : A.M.Sub κ) : local_bound_matrix_image (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ) = lattice_product_comparison (cast_int_matrix ℚ t) Λ := by
  rw [local_bound_matrix_image, map_residue_lifts]

theorem generated_sublattice_prime_bound (d : SubspaceDegree A) (hΛ : A.GeneratedSublattice Λ) (P : Nat.Primes) :
    Fin_101.eta_100 (M := (A.res P).M) ((A.red P Λ).exi_108 (cast_int_matrix _ t)) - Fin_101.eta_100 (M := A.M) (Λ.exi_108 (cast_int_matrix ℚ t)) ≤
      A.prime_subspace_weight P (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ) := by
  obtain ⟨hle, hrel⟩ := A.relation_bound_map_int_matrix P (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ)
  have image := ENNReal.toReal_mono (prime_bound_sum_ne_top P (d.summable (residue_basis_lifts_of_injective_matrix t) _ (generated_sublattice_combine generated_sublattice_top_1 hΛ))) hrel
  have below := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ (residue_basis_lifts_of_injective_matrix t)) (is_big_o_finset_sum (⊤ : A.M.Sub ι) Λ)
  have above := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix (prime_field_alg_closure P) (residue_basis_lifts_of_injective_matrix t)) (A.red P (is_big_o_finset_sum (⊤ : A.M.Sub ι) Λ))
  rw [Fin_101.relative_rank_eq_sub hle, A.eventually_exists_bounded_ratio_multiplier_1, ← matrix_weight_eq_to_real] at image
  rw [A.eventually_exists_bounded_ratio_multiplier_1] at above
  rw [← rank_comparison_eq_multiplier, ← rank_comparison_eq_multiplier, lattice_product_comparison, lattice_product_comparison, ← map_residue_lifts, ← map_residue_lifts, ← red_top P, ← A.scalar_extension_subspace_comparison]
  linarith

variable (d : SubspaceDegree A) (ν : LocalDivisorSpaces A)

theorem local_divisor_weight_map_le (hΛ : A.GeneratedSublattice Λ) : d.local_divisor_weight_1 ν (local_bound_matrix_image (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ)) ≤
    d.local_divisor_weight_1 ν (Λ.exi_108 (cast_int_matrix ℚ t) : A.M.Sub ι) + scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) := by
  have hK := generated_sublattice_map_3 (residue_basis_lifts_of_injective_matrix t) (generated_sublattice_combine generated_sublattice_top_1 hΛ)
  have cast : cast_int_matrix ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
    ext i (j | j) <;> simp [one_apply]
  have compact_chart_density_gluing := d.sum_log_prime_weight_le ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have cut := d.matrix_size_le_reciprocal_bound hK
  rw [← cast, d.density_cast_int_matrix hK] at cut
  rw [matrix_image_eq_lattice_product] at compact_chart_density_gluing cut ⊢
  rw [local_bound_matrix_image, prime_degree_bounds_map_cast_int_matrix, cast, comparison_inf_projection_kernel, map_lattice_product_fst, d.local_divisor_weight_bot, Finset.sum_empty] at compact_chart_density_gluing
  linarith

def height_margin_inequality (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * scaled_observable_preserves_invariant_tensors (m + 2 * n)

theorem sublattice_prime_weight_bound (hΛ : A.GeneratedSublattice Λ) {N : ℝ} (hN : 1 ≤ N) (ht : rational_matrix_height_bound (cast_int_matrix ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.local_divisor_weight_1 ν Λ - d.local_divisor_weight_1 ν (prime_degree_bounds_map_cast_int_matrix (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ) -
      height_margin_inequality (Fintype.card ι) (Fintype.card κ) N ≤ d.local_divisor_weight_1 ν (Λ.exi_108 (cast_int_matrix ℚ t) : A.M.Sub ι) := by
  have hS : A.GeneratedSublattice (is_big_o_finset_sum (⊤ : A.M.Sub ι) Λ) := generated_sublattice_combine generated_sublattice_top_1 hΛ
  have norm : rational_matrix_height_bound (cast_int_matrix ℚ (residue_basis_lifts_of_injective_matrix t)) N := by
    rintro k (i | j)
    · simpa [residue_basis_lifts_of_injective_matrix] using ht k i
    · by_cases h : k = j
      · simpa [residue_basis_lifts_of_injective_matrix, h] using hN
      · simpa [residue_basis_lifts_of_injective_matrix, h] using zero_le_one.trans hN
  have compact_chart_density_gluing := d.sum_log_prime_weight_le ν (residue_basis_lifts_of_injective_matrix t) hS s hs
  have law := d.matrix_weight_le_rank_bound hS (zero_lt_one.trans_le hN) norm
  have cut := local_divisor_weight_map_le t d ν hΛ
  have rank : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ)) ≤ Fintype.card κ :=
    (Fin_101.ratio_multiplier_mono le_top).trans_eq (by rw [Fin_101.rank_top_eq_card, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  have mono : scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) ≤ scaled_observable_preserves_invariant_tensors (Fintype.card ι + 2 * Fintype.card κ) := integral_bound_mono_1 (by omega)
  rw [d.density_cast_int_matrix hS, Fintype.card_sum, add_assoc, ← two_mul] at law
  rw [d.local_divisor_weight_add ν generated_sublattice_top_1 hΛ, d.local_divisor_weight_top, zero_add] at compact_chart_density_gluing
  rw [height_margin_inequality]
  linarith

end PrimeMatrixMethods
end Ari_102
