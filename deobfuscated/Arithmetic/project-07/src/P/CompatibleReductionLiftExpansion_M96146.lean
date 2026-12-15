module
public import P.LocalFactorMatrixScalar_M14319

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem CompatibleReductionLift.compatible_reduction_lift_expansion {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R) (hp : p ≠ 2)
    {a : ZMod p} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ≠ 0) (blo_104 : J.trace = 0) (hJ₀ : J ≠ 0)
    (ht : (a • 1 + J).det = t) {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (period_pair_of_tau τ).lattice, α * ω ∈ (period_pair_of_tau τ).lattice) → ∃ n : ℤ, α = n) :
    R (a • 1 + J) τ τ ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')
  have hJ' : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at blo_104
    linear_combination blo_104
  refine hR.ne_zero _ τ τ ht fun X hX hM => ?_
  obtain ⟨n, rfl⟩ := local_factor_matrix_scalar hτ hX
  have is_unit_of_matrix_base_change : (n • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map ((↑) : ℤ → ZMod p) = (n : ZMod p) • 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hn : (n : ZMod p) = 0 := by
    unfold ideal_relation_condition at hM
    rw [is_unit_of_matrix_base_change] at hM
    rcases hM with h | ⟨k, hk⟩
    · rw [smul_mul, one_mul, trace_smul, trace_fin_two, adjugate_fin_two] at h
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
        Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
        mul_one] at h
      rw [hJ'] at h
      have h'' : (n : ZMod p) * (2 * a) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h'').resolve_right (mul_ne_zero h2 ha)
    · have symplectic_entry_eq_dot_product := congrFun (congrFun hk 0) 0
      have h_loc_17818 := congrFun (congrFun hk 0) 1
      have frame_sub_ne_zero := congrFun (congrFun hk 1) 0
      have h_loc_8636 := congrFun (congrFun hk 1) 1
      simp [hJ'] at symplectic_entry_eq_dot_product h_loc_17818 frame_sub_ne_zero h_loc_8636
      by_cases matrix_comparison_of_local_data : k = 0
      · simpa [matrix_comparison_of_local_data] using symplectic_entry_eq_dot_product
      · exfalso
        apply hJ₀
        have h0 : J 0 0 = 0 := by
          have : k * (2 * J 0 0) = 0 := by linear_combination h_loc_8636 - symplectic_entry_eq_dot_product
          exact ((mul_eq_zero.mp this).resolve_left matrix_comparison_of_local_data |> mul_eq_zero.mp).resolve_left h2
        ext i j
        fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn
  exact ⟨k, 1, by rw [hk]; rfl⟩

end Corollaries_1
