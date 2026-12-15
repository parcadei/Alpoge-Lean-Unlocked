import P.FractionFieldImageMono_M53350
import P.ArithmeticSpecialization_M18837
import P.PolynomialGrowthPrinciple_M57859
import P.IsFractionFieldImage_M77875

section

namespace ExplicitBounds_1.IntegralPolynomialModel.is_number_ring_bound

open MvPolynomial IntermediateField integral_complexity_bound

section Constants

theorem constant_bound_of_nat_abs_le_1 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) :
    projective_point_field_condition X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, (ExplicitBounds_1.coefficient_height_nat_cast c).trans_le h⟩

theorem nat_abs_constant_le_pow {X a : ℕ} {σ : Type} {c : ℤ}
    (h : projective_point_field_condition X a (C c : MvPolynomial σ ℤ)) : c.natAbs ≤ X ^ a :=
  (ExplicitBounds_1.coefficient_height_nat_cast c).symm.trans_le h.2

end Constants

section h_arg_7067

variable (h_loc_23420 : arithmetic_point_stability) {X s : ℕ} (hX : 2 ≤ X)
include h_loc_23420 hX

private theorem arithmetic_point_condition_sum_1 {a : ℕ} (f : ℕ → integral_coordinate_family_1 s) :
    ∀ n : ℕ, (∀ k < n, arithmetic_point_condition X a (f k)) → arithmetic_point_condition X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using arithmetic_point_zero hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    simpa using arithmetic_point_add h_loc_23420 hX
      (arithmetic_point_condition_sum_1 f n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n n.lt_succ_self)

end h_arg_7067

theorem integral_parameter_map_condition {s : ℕ} (P : integral_parameter_space s) :
    ((restrict_derivation_to_int P : integral_coordinate_family_1 s) : integral_index_type s) =
      algebraMap (extension_index_2 s) (integral_index_type s) (algebraMap (integral_parameter_space s) (extension_index_2 s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem exists_integral_arithmetic_point (h_loc_23420 : arithmetic_point_stability) {X β n s : ℕ} (hX : 2 ≤ X)
    (q : Polynomial (integral_parameter_space s)) (hq : bounded_integral_polynomial X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ)
    (hh : h₀.natAbs ≤ X ^ β) (τ : integral_coordinate_family_1 s) (hτ : arithmetic_point_condition X β τ) :
    ∃ z : integral_coordinate_family_1 s, arithmetic_point_condition X ((n + 1) * β + (n + 1)) z ∧
      (z : integral_index_type s) ∈ (extension_index_2 s)⟮(τ : integral_index_type s)⟯ ∧
      ∀ (χ : integral_coordinate_family_1 s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp restrict_derivation_to_int) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), restrict_derivation_to_int (q.coeff k) * (h₀ : integral_coordinate_family_1 s) ^ (n - k) * τ ^ k,
    ?_, ?_, ?_⟩
  · refine arithmetic_point_condition_sum_1 h_loc_23420 hX _ (n + 1) fun k hk => ?_
    refine arithmetic_point_mono h_loc_23420 hX (arithmetic_point_mul h_loc_23420 hX (arithmetic_point_mul h_loc_23420 hX (arithmetic_point_of_restrict h_loc_23420 hX (hq.2 k))
      (arithmetic_point_pow h_loc_23420 hX (arithmetic_point_of_nat_abs_le h₀ hh) (n - k))) (arithmetic_point_pow h_loc_23420 hX hτ k)) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)]
    ring
  · have hP (P : integral_parameter_space s) : ((restrict_derivation_to_int P : integral_coordinate_family_1 s) : integral_index_type s) ∈ (extension_index_2 s)⟮(τ : integral_index_type s)⟯ := by
      rw [integral_parameter_map_condition]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (intCast_mem _ _) _))
      (pow_mem (mem_adjoin_simple_self _ _) _)
  · intro χ c hc
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_intCast, hc, RingHom.comp_apply, mul_pow,
      ← pow_sub_mul_pow (h₀ : ℂ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring

theorem exists_root_witness_of_monic {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (K : IntermediateField F Ω) [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω)
    (hq : q.Monic) (hn : q.natDegree ≤ n) (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, projection_intertwines_matrix⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, projection_intertwines_matrix, by rwa [← Polynomial.aeval_def]⟩
  have exists_weighted_homogeneous_monic_relation : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y projection_intertwines_matrix.ne_zero hp0)
    omega
  have : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hint
  have : Module.Free K K⟮y⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F K⟮y⟯ := Module.Finite.trans K _
  refine ⟨K⟮y⟯.restrictScalars F, fun x hx => K⟮y⟯.algebraMap_mem ⟨x, hx⟩,
    mem_adjoin_simple_self K y, inferInstanceAs (FiniteDimensional F K⟮y⟯), ?_⟩
  calc Module.finrank F (K⟮y⟯.restrictScalars F)
      = Module.finrank F K * Module.finrank K K⟮y⟯ := (Module.finrank_mul_finrank F K K⟮y⟯).symm
    _ ≤ Module.finrank F K * n := by
      rw [adjoin.finrank hint]
      exact Nat.mul_le_mul_left _ exists_weighted_homogeneous_monic_relation

section valuation_tower_compatibility_4

variable {s r : ℕ} (e : Fin s → ℕ)

def paired_row_transform : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim
    (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def block_reindex_matrix : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1)
      fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem paired_row_transform_apply_1 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (i : Fin s) (l : n) :
    (paired_row_transform (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [paired_row_transform, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem paired_row_transform_apply {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (j : Fin (r + 1)) (l : n) :
    (paired_row_transform (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [paired_row_transform, Matrix.mul_apply, Pi.single_apply]

theorem paired_row_transform_eq : paired_row_transform (r := r) e * block_reindex_matrix (r := r) e = 1 := by
  ext (i | j) l
  · rw [paired_row_transform_apply_1]
    simp [block_reindex_matrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [paired_row_transform_apply]
    cases j using Fin.cases <;> simp [block_reindex_matrix, Matrix.one_apply, Pi.single_apply, eq_comm]

def fin_sum_move_successor (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem block_reindex_matrix_identity : block_reindex_matrix (r := r) e * paired_row_transform (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (fin_sum_move_successor s r).symm).mp (paired_row_transform_eq e)

theorem mul_block_reindex_left {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (i : Fin s) :
    (M * block_reindex_matrix (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [block_reindex_matrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem mul_block_reindex_last {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) :
    (M * block_reindex_matrix (r := r) e) l (Sum.inr 0) =
      M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [block_reindex_matrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem mul_block_reindex_right {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) (j : Fin r) : (M * block_reindex_matrix (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [block_reindex_matrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end valuation_tower_compatibility_4

end ExplicitBounds_1.IntegralPolynomialModel.is_number_ring_bound
