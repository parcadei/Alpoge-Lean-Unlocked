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
  ext k (i | k')
  · simp [residue_basis_lifts_of_injective_matrix]
  · by_cases h : k = k' <;> simp [residue_basis_lifts_of_injective_matrix, h]

section Graph
variable {K : Type} [Field K] {M : Fin_101.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev lattice_product_comparison : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).sum_index_submodule Λ ⊓ exi_108 (residue_basis_lifts_of_injective_matrix t) ⊥

omit [DecidableEq ι] in
theorem mem_block_constraint_iff {x : ι ⊕ κ → M.W} : x ∈ (lattice_product_comparison t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ arithmeticAction_1 M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.top_carrier, Submodule.mem_top,
    true_and, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val, Submodule.mem_bot, residue_basis_lifts_of_injective_matrix, arithmetic_action_from_cols, arithmetic_action_neg_1,
    one_matrix_action, add_neg_eq_zero]

theorem map_lattice_product_fst : (lattice_product_comparison t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.exi_108 t := by
  refine int_102.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂⟩ := (mem_block_constraint_iff t Λ).1 hx
    rwa [int_102.Sub.mem_matrix_preimage_iff, arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero, h₂]
  · refine ⟨Sum.elim y (arithmeticAction_1 M.W t y), (mem_block_constraint_iff t Λ).2 ⟨hy, rfl⟩, ?_⟩
    rw [arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero]; rfl

theorem comparison_inf_projection_kernel : lattice_product_comparison t Λ ⊓ exi_108 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hg, hp⟩ => ?_
  have h0 : (fun i => x (.inl i)) = 0 := by simpa [int_102.Sub.mem_matrix_preimage_iff, arithmetic_action_from_cols] using hp
  have hx := h0 ▸ (mem_block_constraint_iff t Λ).1 hg
  ext (i | k)
  exacts [congrFun h0 i, by simpa using (congrFun hx.2 k).symm]

theorem rank_comparison_eq_multiplier : Fin_101.eta_100 (lattice_product_comparison t Λ) = Fin_101.eta_100 (M := M) (Λ.exi_108 t) := by
  rw [Fin_101.weight_eq_map_add_inf_ker (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), map_lattice_product_fst, comparison_inf_projection_kernel, Fin_101.bottom_weight_eq_zero,
    add_zero]

omit [DecidableEq ι] in
theorem map_sum_top_eq_top (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).sum_index_submodule Λ).map (residue_basis_lifts_of_injective_matrix t) = ⊤ := by
  rw [residue_basis_lifts_of_injective_matrix, int_102.Sub.map_sum_index_from_cols, h, top_sup_eq]
end Graph

variable {A : DenseRationalPlaceSystem} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem matrix_image_eq_lattice_product (Λ : A.M.Sub κ) : local_bound_matrix_image (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ) = lattice_product_comparison (cast_int_matrix ℚ t) Λ := by
  rw [DenseRationalPlaceSystem.local_bound_matrix_image, map_residue_lifts]

theorem generated_sublattice_prime_bound (d : SubspaceDegree A) (hΛ : A.GeneratedSublattice Λ) (P : Nat.Primes) :
    Fin_101.eta_100 (M := (A.res P).M) ((A.red P Λ).exi_108 (cast_int_matrix _ t)) - Fin_101.eta_100 (M := A.M) (Λ.exi_108 (cast_int_matrix ℚ t)) ≤
      A.prime_subspace_weight P (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ) := by
  set S : A.M.Sub (ι ⊕ κ) := is_big_o_finset_sum ⊤ Λ with hS
  have hQ := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ (residue_basis_lifts_of_injective_matrix t)) S
  rw [show S ⊓ exi_108 (cast_int_matrix ℚ (residue_basis_lifts_of_injective_matrix t)) ⊥ = local_bound_matrix_image (residue_basis_lifts_of_injective_matrix t) S from rfl, hS, matrix_image_eq_lattice_product, rank_comparison_eq_multiplier, ← hS] at hQ
  have h_loc_10644 : A.red P S = (⊤ : (A.res P).M.Sub ι).sum_index_submodule (A.red P Λ) := by
    rw [hS, is_big_o_finset_sum, A.scalar_extension_subspace_comparison, DenseRationalPlaceSystem.red_top]
  have hK := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix _ (residue_basis_lifts_of_injective_matrix t)) (A.red P S)
  rw [map_residue_lifts, h_loc_10644, rank_comparison_eq_multiplier, ← h_loc_10644, ← map_residue_lifts, A.eventually_exists_bounded_ratio_multiplier_1] at hK
  have hr := ENNReal.toReal_mono (DenseRationalPlaceSystem.prime_bound_sum_ne_top P
    (d.summable _ _ (DenseRationalPlaceSystem.generated_sublattice_combine DenseRationalPlaceSystem.generated_sublattice_top_1 hΛ))) (A.relation_bound_map_int_matrix P (residue_basis_lifts_of_injective_matrix t) S).2
  rw [Fin_101.relative_rank_eq_sub (A.relation_bound_map_int_matrix P (residue_basis_lifts_of_injective_matrix t) S).1, A.eventually_exists_bounded_ratio_multiplier_1] at hr
  rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real]; linarith

variable (d : SubspaceDegree A) (ν : LocalDivisorSpaces A)

theorem local_divisor_weight_map_le (hΛ : A.GeneratedSublattice Λ) : d.local_divisor_weight_1 ν (local_bound_matrix_image (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ)) ≤
    d.local_divisor_weight_1 ν (Λ.exi_108 (cast_int_matrix ℚ t) : A.M.Sub ι) + scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) := by
  have hG := DenseRationalPlaceSystem.generated_sublattice_map_3 (residue_basis_lifts_of_injective_matrix t) (DenseRationalPlaceSystem.generated_sublattice_combine DenseRationalPlaceSystem.generated_sublattice_top_1 hΛ)
  set p := fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)
  have hp : cast_int_matrix ℚ p = fromCols 1 0 := by ext i (j | j) <;> simp [p, Matrix.one_apply]
  have h := d.sum_log_prime_weight_le ν p hG ∅ (Finset.disjoint_empty_left _)
  have wed_100 := d.matrix_size_le_reciprocal_bound hG
  rw [← d.density_cast_int_matrix hG, hp] at h
  rw [matrix_image_eq_lattice_product] at h wed_100 ⊢
  rw [DenseRationalPlaceSystem.local_bound_matrix_image, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, hp, comparison_inf_projection_kernel, map_lattice_product_fst, d.local_divisor_weight_bot] at h
  simp only [Finset.sum_empty, add_zero, sub_zero] at h
  linarith

def height_margin_inequality (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * scaled_observable_preserves_invariant_tensors (m + 2 * n)

theorem sublattice_prime_weight_bound (hΛ : A.GeneratedSublattice Λ) {N : ℝ} (hN : 1 ≤ N) (ht : rational_matrix_height_bound (cast_int_matrix ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.local_divisor_weight_1 ν Λ - d.local_divisor_weight_1 ν (prime_degree_bounds_map_cast_int_matrix (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ (residue_basis_lifts_of_injective_matrix t) (is_big_o_finset_sum ⊤ Λ) -
      height_margin_inequality (Fintype.card ι) (Fintype.card κ) N ≤ d.local_divisor_weight_1 ν (Λ.exi_108 (cast_int_matrix ℚ t) : A.M.Sub ι) := by
  have hS := DenseRationalPlaceSystem.generated_sublattice_combine (DenseRationalPlaceSystem.generated_sublattice_top_1 (ι := ι)) hΛ
  have h := d.sum_log_prime_weight_le ν (residue_basis_lifts_of_injective_matrix t) hS s hs
  have hk := local_divisor_weight_map_le t d ν hΛ
  have hn : rational_matrix_height_bound (cast_int_matrix ℚ (residue_basis_lifts_of_injective_matrix t)) N := by
    rw [map_residue_lifts]; rintro k (i | k')
    · simpa [residue_basis_lifts_of_injective_matrix] using ht k i
    · by_cases e : k = k' <;> simp [residue_basis_lifts_of_injective_matrix, e, hN, zero_le_one.trans hN]
  have wed_100 := d.matrix_weight_le_rank_bound hS (by linarith) hn
  rw [d.density_cast_int_matrix hS, Fintype.card_sum, add_assoc, ← two_mul] at wed_100
  have hl := Fin_101.ratio_multiplier_mono (M := A.M) (le_top : (is_big_o_finset_sum ⊤ Λ).map (cast_int_matrix ℚ (residue_basis_lifts_of_injective_matrix t)) ≤ ⊤)
  rw [Fin_101.rank_top_eq_card, A.mass, mul_one] at hl
  have := mul_le_mul_of_nonneg_right hl (Real.log_nonneg hN)
  have hm : scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) ≤ scaled_observable_preserves_invariant_tensors (Fintype.card ι + 2 * Fintype.card κ) :=
    integral_bound_mono_1 (by omega)
  rw [d.local_divisor_weight_add ν DenseRationalPlaceSystem.generated_sublattice_top_1 hΛ, d.local_divisor_weight_top, zero_add] at h
  unfold height_margin_inequality
  linarith

end PrimeMatrixMethods
end Ari_102
