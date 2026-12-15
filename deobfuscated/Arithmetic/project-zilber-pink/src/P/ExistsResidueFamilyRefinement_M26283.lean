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
  obtain ⟨C, -, hC, h1, h2⟩ := FiniteSetMeasure.finite_residue_family_estimate_1 h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨hC α, FiniteSetMeasure.submodule_preorder_trans (FiniteSetMeasure.inverse_perm_agrees (hc α)) (hC α)⟩,
    fun s => ⟨h1 s s.subset_univ, h2 s s.subset_univ⟩⟩

end UltrafilterScale

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R)

theorem eventually_uniform_residue_estimate {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → prime_residue_family},
      (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) → W.Num_100 𝔖 P → (∀ α, Tow_100 R 𝔖 (z α)) →
      R.prime_residue_bounds Z z → R.prime_residue_bounds Z₂ z → (∀ α, R.SubmodulePreorder (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (indexed_coordinate_pair_weight o fun α => k α)))
        (W.ν (.fin P) (W.K Z₂ (indexed_coordinate_pair_weight o fun α => k α))) ≤ ε * r := by
  classical
  set N : ℝ := (Fintype.card σ : ℝ)
  have hη : 0 < ε / (2 * N + 1) := by positivity
  filter_upwards [FiniteSetMeasure.eventually_exists_quadratic_slack (32 * R.n * T * W.determinant_product_equations_of_fintype) (64 * R.n ^ 2 * W.determinant_product_equations_of_fintype)
    (M := √(N * (T ^ 2 * W.determinant_product_equations_of_fintype))) (by positivity) hη] with r ⟨δ, prime_bound_le, hδ, he⟩
  intro o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  have blo_104 := (R.blo_104.eventually (eventually_ge_atTop 0)).filter_mono R.hU
  obtain ⟨Z₃, hc₃, h_ne_219⟩ := UltrafilterScale.exists_residue_family_refinement h h₂ (fun α i => P i ^ k α) (fun α => by
    filter_upwards [FiniteCountingMeasure_1.eventually_prime_pow_le_exp hP (h.2.1 α) ⌊r * T⌋₊, hP, blo_104] with i hi hPi _
    have hp := (Finset.mem_filter.1 hPi).2.pos
    have := Nat.pow_le_pow_right hp (Nat.le_floor (hk α))
    exact ⟨Nat.one_le_pow _ _ hp, le_trans (by gcongr) hi.2⟩) hc
  have hs : √(N * ((r * T) ^ 2 * W.determinant_product_equations_of_fintype)) = √(N * (T ^ 2 * W.determinant_product_equations_of_fintype)) * r := by
    rw [show N * ((r * T) ^ 2 * W.determinant_product_equations_of_fintype) = N * (T ^ 2 * W.determinant_product_equations_of_fintype) * r ^ 2 by ring,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hN : 2 * N * (ε / (2 * N + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have := add_le_add (FiniteSetMeasure.residue_bounds_piecewise W hP hg hz o k (fun s => (h_ne_219 s).1)
    (fun α => (hc₃ α).1) hk prime_bound_le (by linarith) (by positivity) (hs ▸ he))
    (FiniteSetMeasure.residue_bounds_piecewise W hP hg hz o k (fun s => (h_ne_219 s).2) (fun α => (hc₃ α).2) hk prime_bound_le
    (by linarith) (by positivity) (hs ▸ he))
  exact (dist_triangle_right _ _ _).trans
    (this.trans (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]))

end EquivariantCone
end Ari_102.number_field_zeta_condition
