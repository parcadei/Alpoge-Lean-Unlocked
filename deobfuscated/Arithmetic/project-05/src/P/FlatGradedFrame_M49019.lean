import P.TorsionActionOfFiniteStabilizer_M17213
import P.FourfoldPeriodMatrix_M27928
import P.ExistsSiegelCombinationMatrix_M52621

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

def integral_matrix_subring (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure IsInvariantCoveringOn (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  matrix_sum_identity : IsUnit E.det

noncomputable def trace_mul_inverse_mul_transpose_mul (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def real_matrix_bound_condition (j : Matrix κ κ ℝ) (N : ℕ) : Prop :=
  ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, IsInvariantCoveringOn j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ integral_matrix_subring j, Uᵀ * F a * U = F b

def integral_matrix_compatibility_1 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop :=
  ∀ T ∈ integral_matrix_subring j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ integral_matrix_subring j ∧ trace_mul_inverse_mul_transpose_mul E S ≤ t}

def integral_matrix_compatibility (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop :=
  ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def matrix_factorization_condition : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → IsInvariantCoveringOn j E → integral_matrix_compatibility_1 j E t → ∀ e ∈ integral_matrix_subring j, e * e = e →
    integral_matrix_compatibility j e (H t).factorial

abbrev period_matrix_1 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ :=
  fromCols Ω 1

def FlatGradedFrame (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i =>
    (x i : ℂ)

def lattice_rank_condition (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, is_period_matrix Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ period_subgroup_locus Ω) ∧ ∀ z ∈ period_subgroup_locus Ω, k • N *ᵥ z ∈ Λ

def period_subgroup_matrix_condition {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop :=
  is_period_matrix Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ period_subgroup_locus Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ period_subgroup_locus Ω

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

open Matrix Module NumberField

theorem exists_period_isogeny_map {K M : padic_galois_group} [NumberField K] [NumberField M] {A : ProperIntegralVariety K}
    {e ε g l h}
    {X : AlgebraicThetaData M e ε (Fin g)} {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A}
      {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : dedekind_domain_field_condition_2.PeriodMatrixCompatibility X π W φ l) :
      ∃ ψ : Fin 4 × Fin 8 → _, dedekind_domain_field_condition_2.PeriodMatrixCompatibility X π (fourfold_period_matrix W) ψ l ∧ ∀ γ,
      dedekind_domain_field_condition_2.matrix_embedding_compatibility ε π φ γ → dedekind_domain_field_condition_2.matrix_embedding_compatibility ε π ψ γ := by
  let q := four_block_equiv_1 h
  have rr : ∀ a, matrix_parameter_map q.symm (matrix_parameter_map q a) = a := matrix_parameter_map_apply_symm q.symm
  have l₁ : matrix_parameter_map_compatible (fourfold_period_matrix W) (blockDiagonal' fun _ : Fin 4 =>
    W) (matrix_parameter_map q.symm) := by
    simpa [fourfold_period_matrix, q] using dedekind_domain_field_condition_2.matrix_parameter_reindex_compatible q.symm (fourfold_period_matrix W)
  have mem : ∀ a ∈ prime_matrix_lattice _, ∀ k,
    sigma_block_projection k (matrix_parameter_map q.symm a) ∈ prime_matrix_lattice _ :=
    fun a o => mem_prime_lattice_iff_blocks.1 (matrix_parameter_mem_lattice q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ sigma_block_projection x.1 ∘ₗ matrix_parameter_map q.symm,
    ⟨z.definable_vector_combination, is_period_matrix_submatrix q (is_period_matrix_block_diagonal fun _ => z.sg),
    ⟨fun x => matrix_parameter_map_comp
    (matrix_parameter_map_comp l₁ (block_projection_compatible x.1)) (z.iso.lin x.2), fun a b => ?_,
      z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ =>
      ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← pairing_matrix_parameter_map q.symm a b,
      pairing_eq_sum_blocks]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.exists_theta_mem_mul_with_smul_identity fun i => x (k, i)
    exact ⟨matrix_parameter_map q (sigma_matrix_parameter a), fun y =>
      (congrArg (fun b => φ y.2 (sigma_block_projection y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [matrix_parameter_map_apply_symm] using matrix_parameter_mem_lattice q
      (mem_prime_lattice_iff_blocks.2 fun k =>
      z.low (sigma_block_projection k (matrix_parameter_map q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, finite_index_system_data⟩ := k N U d u
  refine ⟨matrix_parameter_map q ∘ₗ block_diagonal_linear_map (fun _ => U') ∘ₗ matrix_parameter_map q.symm, fun x a => ?_,
    fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, sigma_block_projection_map, u₁]
  · have := matrix_parameter_mem_lattice q ((mem_prime_lattice_iff_blocks (a := block_diagonal_linear_map (fun _ =>
      U') (matrix_parameter_map q.symm a) - matrix_parameter_map q.symm a)).2 fun k => by
      rw [map_sub, sigma_block_projection_map]
      exact finite_index_system_data _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, matrix_parameter_map_apply_symm] at this

theorem nat_abs_le_pow_of_log_bound {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧
    a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) :
      b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

end NumberFieldEmbeddings_1

end
