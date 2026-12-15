module

public import P.LatticeProductComparison_M66684
import P.RatioMultiplierMono_M87874
import P.ValLeVal_M50206

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixEstimates
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem controlled_product_sum_le (S T : M.Sub ι) :
    Con_101.is_term_conditional_prod (int_102.Sub.wei_100 fun _ : J => S : M.Sub (ι × J)) (int_102.Sub.wei_100 fun _ : J => T) =
      Fintype.card J * Con_101.is_term_conditional_prod S T := by
  simp only [Con_101.is_term_conditional_prod, Fin_101.val_eq_ratio_multiplier, ← weighted_product_sup, ← weighted_product_inf, Fin_101.product_dimension_eq_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]

theorem controlled_product_sum_index (S T : M.Sub κ) :
    Con_101.is_term_conditional_prod ((⊤ : M.Sub ι).sum_index_submodule S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).sum_index_submodule T) = Con_101.is_term_conditional_prod S T := by
  simp only [Con_101.is_term_conditional_prod, Fin_101.val_eq_ratio_multiplier, ← sum_index_submodule_sup, sum_index_submodule_inf, Fin_101.measure_sum_index_submodule, sup_idem, inf_idem,
    add_sub_add_left_eq_sub]
end Sums

def local_log_height (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * scaled_observable_preserves_invariant_tensors (m + n)

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {I : Nat.Primes → Type}

structure PrimeDegreeBounds (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) : Prop where
  word : A.GeneratedSublattice S
  nonneg : ∀ P, 0 ≤ ε P
  ultrascale_sqrt_bound : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  mab_100 : ∀ P i, Con_101.is_term_conditional_prod (A.red P S) (X P i) ≤ 2 * ε P

theorem generated_sublattice_height_bound {S : A.M.Sub ι} (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : rational_matrix_height_bound (cast_int_matrix ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.prime_subspace_weight P t S * Real.log P - local_log_height (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (prime_degree_bounds_map_cast_int_matrix t S) + d.deg (local_bound_matrix_image t S) := by
  have compact_chart_density_gluing := d.sum_log_prime_weight_le (LocalDivisorSpaces.triv A) t hS s (Finset.disjoint_empty_right _)
  have law := d.matrix_weight_le_rank_bound hS (zero_lt_one.trans_le hN) ht
  have rank : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) ≤ Fintype.card κ :=
    (Fin_101.ratio_multiplier_mono le_top).trans_eq (by rw [Fin_101.rank_top_eq_card, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  simp only [d.trivial_divisor_degree, mul_comm (Real.log _) (A.prime_subspace_weight _ _ _)] at compact_chart_density_gluing
  rw [d.density_cast_int_matrix hS] at law
  rw [local_log_height]
  linarith

namespace PrimeDegreeBounds
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : PrimeDegreeBounds d S X ε β) (le : β ≤ β') : PrimeDegreeBounds d S X ε β' :=
  ⟨h.word, h.nonneg, fun s => (h.ultrascale_sqrt_bound s).trans le, h.mab_100⟩

theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : PrimeDegreeBounds d S X ε β) (eq : ∀ P i, X' P i = X P i) :
    PrimeDegreeBounds d S X' ε β :=
  ⟨h.word, h.nonneg, h.ultrascale_sqrt_bound, fun P i => eq P i ▸ h.mab_100 P i⟩

theorem neg_degree_le_of_prime_bounds (h : PrimeDegreeBounds d S X ε β) : -d.deg S ≤ β := by simpa using h.ultrascale_sqrt_bound ∅

theorem bound_of_disjoint_prime_supports (h : PrimeDegreeBounds d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.ultrascale_sqrt_bound s, d.nonpos S h.word]

theorem weighted_product_bound_2 (h : PrimeDegreeBounds d S X ε β) (J : Type) [Fintype J] :
    PrimeDegreeBounds d (int_102.Sub.wei_100 fun _ : J => S : A.M.Sub (ι × J)) (fun P i => int_102.Sub.wei_100 fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) where
  word := generated_sublattice_weighted_product_1 fun _ => h.word
  nonneg P := mul_nonneg (Nat.cast_nonneg _) (h.nonneg P)
  ultrascale_sqrt_bound s := by
    simp only [d.degree_product_eq_sum fun _ : J => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.ultrascale_sqrt_bound s) (Nat.cast_nonneg _)
  mab_100 P i := by
    rw [reduction_weighted_product, controlled_product_sum_le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.mab_100 P i) (Nat.cast_nonneg _)

theorem prime_degree_bounds_sum_index (h : PrimeDegreeBounds d S X ε β) (κ : Type) [Fintype κ] :
    PrimeDegreeBounds d (is_big_o_finset_sum (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).sum_index_submodule (X P i)) ε β where
  word := generated_sublattice_combine generated_sublattice_top_1 h.word
  nonneg := h.nonneg
  ultrascale_sqrt_bound s := by
    rw [d.sum_index_submodule _ _ generated_sublattice_top_1 h.word, d.degree_top_1, zero_add]
    exact h.ultrascale_sqrt_bound s
  mab_100 P i := by
    rw [is_big_o_finset_sum, A.scalar_extension_subspace_comparison, red_top, controlled_product_sum_index]
    exact h.mab_100 P i

variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem prime_degree_bounds_map_cast_int_matrix (h : PrimeDegreeBounds d S X ε β) (hN : 1 ≤ N) (ht : rational_matrix_height_bound (cast_int_matrix ℚ t) N) :
    PrimeDegreeBounds d (prime_degree_bounds_map_cast_int_matrix t S) (fun P i => (X P i).map (cast_int_matrix _ t)) (fun P => ε P + A.prime_subspace_weight P t S)
      (β + local_log_height (Fintype.card ι) (Fintype.card κ) N) where
  word := generated_sublattice_map_2 _ h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  ultrascale_sqrt_bound s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.ultrascale_sqrt_bound s, generated_sublattice_height_bound d h.word t hN ht s, d.nonpos _ (generated_sublattice_map_3 t h.word)]
  mab_100 P i := by
    linarith [controlled_product_of_finite_local_error P t S (X P i) (prime_bound_sum_ne_top P (d.summable t S h.word)), h.mab_100 P i,
      Con_101.controlled_product_nonneg_1 (A.red P (local_bound_matrix_image t S)) (X P i ⊓ exi_108 (cast_int_matrix _ t) ⊥)]

theorem local_bound_matrix_image (h : PrimeDegreeBounds d S X ε β) (hN : 1 ≤ N) (ht : rational_matrix_height_bound (cast_int_matrix ℚ t) N) :
    PrimeDegreeBounds d (local_bound_matrix_image t S) (fun P i => X P i ⊓ exi_108 (cast_int_matrix _ t) ⊥) (fun P => ε P + A.prime_subspace_weight P t S)
      (β + local_log_height (Fintype.card ι) (Fintype.card κ) N) where
  word := generated_sublattice_map_3 t h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  ultrascale_sqrt_bound s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.ultrascale_sqrt_bound s, generated_sublattice_height_bound d h.word t hN ht s, d.nonpos _ (generated_sublattice_map_2 (cast_int_matrix ℚ t) h.word)]
  mab_100 P i := by
    linarith [controlled_product_of_finite_local_error P t S (X P i) (prime_bound_sum_ne_top P (d.summable t S h.word)), h.mab_100 P i,
      Con_101.controlled_product_nonneg_1 (A.red P (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S)) ((X P i).map (cast_int_matrix _ t) : (A.res P).M.Sub κ)]

theorem exi_108 (t : Matrix ι κ ℤ) (h : PrimeDegreeBounds d S X ε β) (hN : 1 ≤ N) (ht : rational_matrix_height_bound (cast_int_matrix ℚ t) N) :
    ∃ ε', PrimeDegreeBounds d (S.exi_108 (cast_int_matrix ℚ t) : A.M.Sub κ) (fun P i => (X P i).exi_108 (cast_int_matrix _ t)) ε'
      (β + local_log_height (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        local_log_height (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have gate : rational_matrix_height_bound (cast_int_matrix ℚ (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t)) N := by
    rintro k (i | j)
    · simpa [PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix] using ht k i
    · by_cases h : k = j
      · simpa [PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix, h] using hN
      · simpa [PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix, h] using zero_le_one.trans hN
  have cast : ∀ (R : Type) [CommRing R],
      cast_int_matrix R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := fun R _ => by
    ext i (j | j) <;> simp [one_apply]
  have proj : rational_matrix_height_bound (cast_int_matrix ℚ (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ))) 1 := by
    rintro k (i | j)
    · by_cases h : k = i <;> simp [h]
    · simp
  have polynomial_and_ideal_conditions := ((h.prime_degree_bounds_sum_index κ).local_bound_matrix_image (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) hN gate).prime_degree_bounds_map_cast_int_matrix _ le_rfl proj
  simp only [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, PrimeMatrixMethods.matrix_image_eq_lattice_product, cast, PrimeMatrixMethods.map_residue_lifts, PrimeMatrixMethods.map_lattice_product_fst, Fintype.card_sum] at polynomial_and_ideal_conditions
  exact ⟨_, polynomial_and_ideal_conditions⟩

end PrimeDegreeBounds
end PrimeMatrixEstimates
end Ari_102
