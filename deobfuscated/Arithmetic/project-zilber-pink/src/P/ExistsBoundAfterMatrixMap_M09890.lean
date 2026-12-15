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
  simp only [Con_101.is_term_conditional_prod, ← weighted_product_sup, ← weighted_product_inf, Fin_101.val_eq_ratio_multiplier, Fin_101.product_dimension_eq_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring
theorem controlled_product_sum_index (S T : M.Sub κ) :
    Con_101.is_term_conditional_prod ((⊤ : M.Sub ι).sum_index_submodule S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).sum_index_submodule T) = Con_101.is_term_conditional_prod S T := by
  simp only [Con_101.is_term_conditional_prod, ← sum_index_submodule_sup, sum_index_submodule_inf, Fin_101.val_eq_ratio_multiplier, Fin_101.measure_sum_index_submodule, sup_idem, inf_idem]
  ring
end Sums

def local_log_height (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * scaled_observable_preserves_invariant_tensors (m + n)

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {I : Nat.Primes → Type}

structure PrimeDegreeBounds (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) :
    Prop where
  word : A.GeneratedSublattice S
  nonneg : ∀ P, 0 ≤ ε P
  ultrascale_sqrt_bound : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  mab_100 : ∀ P i, Con_101.is_term_conditional_prod (A.red P S) (X P i) ≤ 2 * ε P

theorem generated_sublattice_height_bound {S : A.M.Sub ι} (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : rational_matrix_height_bound (cast_int_matrix ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.prime_subspace_weight P t S * Real.log P - local_log_height (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (prime_degree_bounds_map_cast_int_matrix t S) + d.deg (local_bound_matrix_image t S) := by
  have compact_chart_density_gluing := d.sum_log_prime_weight_le (LocalDivisorSpaces.triv A) t hS s (Finset.disjoint_empty_right _)
  simp only [d.trivial_divisor_degree] at compact_chart_density_gluing
  have law := d.matrix_weight_le_rank_bound hS (zero_lt_one.trans_le hN) ht
  rw [d.density_cast_int_matrix hS] at law
  have rank : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) ≤ Fintype.card κ :=
    (Fin_101.ratio_multiplier_mono le_top).trans_eq (by rw [Fin_101.rank_top_eq_card, A.mass, mul_one])
  simp only [local_log_height, mul_comm (A.prime_subspace_weight _ _ _)]
  linarith [mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)]
namespace PrimeDegreeBounds
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : PrimeDegreeBounds d S X ε β) (le : β ≤ β') : PrimeDegreeBounds d S X ε β' := by
  exact ⟨h.word, h.nonneg, fun s => (h.ultrascale_sqrt_bound s).trans le, h.mab_100⟩
theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : PrimeDegreeBounds d S X ε β)
    (eq : ∀ P i, X' P i = X P i) :
    PrimeDegreeBounds d S X' ε β := by
  exact ⟨h.word, h.nonneg, h.ultrascale_sqrt_bound, fun P i => by rw [eq]; exact h.mab_100 P i⟩
theorem neg_degree_le_of_prime_bounds (h : PrimeDegreeBounds d S X ε β) : -d.deg S ≤ β := by
  simpa using h.ultrascale_sqrt_bound ∅
theorem bound_of_disjoint_prime_supports (h : PrimeDegreeBounds d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.ultrascale_sqrt_bound s, d.nonpos S h.word]
theorem weighted_product_bound_2 (h : PrimeDegreeBounds d S X ε β) (J : Type) [Fintype J] :
    PrimeDegreeBounds d (int_102.Sub.wei_100 fun _ : J => S : A.M.Sub (ι × J)) (fun P i => int_102.Sub.wei_100 fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) := by
  have c0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  refine ⟨generated_sublattice_weighted_product_1 fun _ => h.word, fun P => mul_nonneg c0 (h.nonneg P), fun s => ?_,
    fun P i => ?_⟩
  · simp only [d.degree_product_eq_sum fun _ => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (h.ultrascale_sqrt_bound s) c0]
  · rw [reduction_weighted_product, controlled_product_sum_le]
    nlinarith [mul_le_mul_of_nonneg_left (h.mab_100 P i) c0]
theorem prime_degree_bounds_sum_index (h : PrimeDegreeBounds d S X ε β) (κ : Type) [Fintype κ] :
    PrimeDegreeBounds d (is_big_o_finset_sum (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).sum_index_submodule (X P i)) ε β := by
  refine ⟨generated_sublattice_combine generated_sublattice_top_1 h.word, h.nonneg, fun s => ?_, fun P i => ?_⟩
  · rw [d.sum_index_submodule _ _ generated_sublattice_top_1 h.word, d.degree_top_1, zero_add]
    exact h.ultrascale_sqrt_bound s
  · simp only [is_big_o_finset_sum, A.scalar_extension_subspace_comparison, red_top, controlled_product_sum_index]
    exact h.mab_100 P i
variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem prime_degree_bounds_map_cast_int_matrix (h : PrimeDegreeBounds d S X ε β) (hN : 1 ≤ N) (ht : rational_matrix_height_bound (cast_int_matrix ℚ t) N) :
    PrimeDegreeBounds d (prime_degree_bounds_map_cast_int_matrix t S) (fun P i => (X P i).map (cast_int_matrix _ t)) (fun P => ε P + A.prime_subspace_weight P t S)
      (β + local_log_height (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨generated_sublattice_map_2 _ h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.ultrascale_sqrt_bound s, generated_sublattice_height_bound d h.word t hN ht s, d.nonpos _ (generated_sublattice_map_3 t h.word)]
  · refine (le_add_of_nonneg_right (Con_101.controlled_product_nonneg_1 _ _)).trans ((controlled_product_of_finite_local_error P t S (X P i)
      (prime_bound_sum_ne_top P (d.summable t S h.word))).trans ?_)
    linarith [h.mab_100 P i]
theorem local_bound_matrix_image (h : PrimeDegreeBounds d S X ε β) (hN : 1 ≤ N) (ht : rational_matrix_height_bound (cast_int_matrix ℚ t) N) :
    PrimeDegreeBounds d (local_bound_matrix_image t S) (fun P i => X P i ⊓ exi_108 (cast_int_matrix _ t) ⊥) (fun P => ε P + A.prime_subspace_weight P t S)
      (β + local_log_height (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨generated_sublattice_map_3 t h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.ultrascale_sqrt_bound s, generated_sublattice_height_bound d h.word t hN ht s, d.nonpos _ (generated_sublattice_map_2 (cast_int_matrix ℚ t) h.word)]
  · refine (le_add_of_nonneg_left (Con_101.controlled_product_nonneg_1 _ _)).trans ((controlled_product_of_finite_local_error P t S (X P i)
      (prime_bound_sum_ne_top P (d.summable t S h.word))).trans ?_)
    linarith [h.mab_100 P i]
private theorem cast_from_cols_one_zero_1 (R : Type) [CommRing R] [DecidableEq κ] :
    cast_int_matrix R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := by
  ext k (j | j) <;> simp [Matrix.one_apply]
theorem exi_108 (t : Matrix ι κ ℤ) (h : PrimeDegreeBounds d S X ε β) (hN : 1 ≤ N) (ht : rational_matrix_height_bound (cast_int_matrix ℚ t) N) :
    ∃ ε', PrimeDegreeBounds d (S.exi_108 (cast_int_matrix ℚ t) : A.M.Sub κ) (fun P i => (X P i).exi_108 (cast_int_matrix _ t)) ε'
      (β + local_log_height (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        local_log_height (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have h2 := ((h.prime_degree_bounds_sum_index κ).local_bound_matrix_image (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) hN (by
    rintro k (i | j)
    · simpa [PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix] using ht k i
    · simp [PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix, Matrix.one_apply]
      split_ifs <;> simp [hN, zero_le_one.trans hN])).prime_degree_bounds_map_cast_int_matrix (fromCols (1 : Matrix κ κ ℤ) 0) le_rfl (by
    rintro k (j | j) <;> simp [Matrix.one_apply]
    split_ifs <;> simp)
  rw [PrimeMatrixMethods.matrix_image_eq_lattice_product, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, cast_from_cols_one_zero_1, PrimeMatrixMethods.map_lattice_product_fst,
    Fintype.card_sum] at h2
  refine ⟨_, h2.congr fun P i => ?_⟩
  rw [PrimeMatrixMethods.map_residue_lifts, cast_from_cols_one_zero_1]
  exact (PrimeMatrixMethods.map_lattice_product_fst _ _).symm
end PrimeDegreeBounds
end PrimeMatrixEstimates
end Ari_102
