module

public import P.ResiduePointMul_M01207
public import P.PowMulMemOfSpanMulLe_M84580
import P.SubmodulePreorderTrans_M94317
import P.ResidueBoundsPiecewise_M59742

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

namespace UltrafilterScale
variable {R : UltrafilterScale} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem exists_residue_family_refinement {Z Z₂ : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (h₂ : R.prime_residue_bounds Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.SubmodulePreorder (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → prime_residue_family, (∀ α, R.SubmodulePreorder (Q α) (Z α) (Z₃ α) ∧ R.SubmodulePreorder (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.prime_residue_bounds (s.piecewise Z₃ Z) z ∧ R.prime_residue_bounds (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, tot_100, int_109, h_loc_9389⟩ := FiniteSetMeasure.finite_residue_family_estimate_1 h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨tot_100 α, FiniteSetMeasure.submodule_preorder_trans (FiniteSetMeasure.inverse_perm_agrees (hc α)) (tot_100 α)⟩,
    fun s => ⟨int_109 s s.subset_univ, h_loc_9389 s s.subset_univ⟩⟩

end UltrafilterScale

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R)

theorem eventually_uniform_residue_estimate {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → prime_residue_family}, (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) → W.Num_100 𝔖 P → (∀ α, Tow_100 R 𝔖 (z α)) → R.prime_residue_bounds Z z →
      R.prime_residue_bounds Z₂ z → (∀ α, R.SubmodulePreorder (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (indexed_coordinate_pair_weight o fun α => k α))) (W.ν (.fin P) (W.K Z₂ (indexed_coordinate_pair_weight o fun α => k α))) ≤
        ε * r := by
  classical
  have hη : 0 < ε / (2 * Fintype.card σ + 1) := by positivity
  filter_upwards [FiniteSetMeasure.eventually_exists_quadratic_slack (32 * R.n * T * W.determinant_product_equations_of_fintype) (64 * R.n ^ 2 * W.determinant_product_equations_of_fintype)
    (Real.sqrt_nonneg (Fintype.card σ * (T ^ 2 * W.determinant_product_equations_of_fintype))) hη] with r ⟨δ, prime_bound_le, hδ, he⟩ o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  obtain ⟨C, tot_100, hC⟩ := UltrafilterScale.exists_residue_family_refinement h h₂ _ (fun α => FiniteCountingMeasure_1.eventually_prime_pow_le_exp hP (h.2.1 α) (k α)) hc
  have prime_measure_eq_3 : (32 * R.n * (r * T) + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype ≤ δ ^ 2 := hδ.trans_eq' (by ring)
  have scale : √(Fintype.card σ * ((r * T) ^ 2 * W.determinant_product_equations_of_fintype)) = √(Fintype.card σ * (T ^ 2 * W.determinant_product_equations_of_fintype)) * r := by
    rw [← Real.sqrt_sq (r.cast_nonneg (α := ℝ)), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq r.cast_nonneg]
    congr 1
    ring
  rw [← scale] at he
  have left := FiniteSetMeasure.residue_bounds_piecewise W hP hg hz o k (fun s => (hC s).1) (fun α => (tot_100 α).1) hk prime_bound_le prime_measure_eq_3 (by positivity) he
  have right := FiniteSetMeasure.residue_bounds_piecewise W hP hg hz o k (fun s => (hC s).2) (fun α => (tot_100 α).2) hk prime_bound_le prime_measure_eq_3 (by positivity) he
  refine (dist_triangle_right _ _ _).trans ((add_le_add left right).trans ?_)
  calc _ = 2 * Fintype.card σ * (ε / (2 * Fintype.card σ + 1)) * r := by ring
    _ ≤ (2 * Fintype.card σ + 1) * (ε / (2 * Fintype.card σ + 1)) * r := by gcongr; linarith
    _ = ε * r := by field_simp

end EquivariantCone
end Ari_102.number_field_zeta_condition
