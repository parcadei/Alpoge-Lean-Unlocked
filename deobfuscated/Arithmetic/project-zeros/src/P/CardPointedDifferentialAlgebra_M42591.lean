module

public import P.MaxEntryValuationLtInverseBound_M66888
public import P.PortPermutationBound_M75886

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop}

lemma card_pointed_differential_algebra (G₁ G : Type) [Fintype G₁] [Fintype G] :
    card (PointedDifferentialAlgebra G₁ G) = 3 * (card G₁ * card G) := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  simp [optional_sum_weight, Fintype.sum_sum_type] <;> ring

private lemma permutation_estimate_transport {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {log_growth_bound_1 s : ℕ}
    {π' : D → Equiv.Perm X'} (h : mem_valuation_relation_of_basis_power log_growth_bound_1 s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'}
    (fl : Q → Equiv.Perm H) (projection_intertwines_matrix : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) :
    mem_valuation_relation_of_basis_power (card H * log_growth_bound_1) s fun q => ad_kernel_stable ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, hY, hc⟩ := h
  refine ⟨H × Y, inferInstance, (Equiv.prodAssoc _ _ _).trans ((Equiv.prodComm _ _).trans
    ((e.prodCongr (Equiv.refl H)).trans ε)), by simpa using Nat.mul_le_mul_left _ hY,
    fun q => equivariant_iff_skew_translation.2 ?_⟩
  choose σ v wed_100 using fun u => show ∃ σ, ∃ v : Y → modular_matrix_space s, ∀ y w,
      pm q u (e (y, w)) = e (σ y, w + v y) from (projection_intertwines_matrix q u).elim
    (fun h1 => ⟨id, 0, by simp [h1]⟩) fun ⟨i, hi⟩ => by rw [hi]; exact equivariant_iff_skew_translation.1 (hc i)
  exact ⟨fun p => (fl q p.1, σ p.1 p.2), fun p => v p.1 p.2, fun ⟨u, y⟩ w => by simp [wed_100]⟩

private lemma scaled_product_inequality {x d h c t lam : ℕ} {g y Ψ h_loc_7724 Φ measure_element : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d)
    (hx : x ≤ measure_element) (hy0 : 0 ≤ y) (hy : y ≤ measure_element) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (h_loc_20096 : g * h_loc_7724 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * h_loc_7724 ≤ (192 * lam + 24) * Φ + t * measure_element ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have h3 : (x : ℝ) * x ≤ measure_element ^ 2 := by nlinarith
  have h4 : (x : ℝ) * y ≤ measure_element ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hh : (h : ℝ) ≤ 4 * d) (by positivity : (0 : ℝ) ≤ 16 * lam + 2)) hΨ
  calc (x : ℝ) * (3 * g) * h_loc_7724 = 3 * x * (g * h_loc_7724) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c * x +           c * y) :=
      mul_le_mul_of_nonneg_left (h_loc_20096.trans (by linarith))     (by positivity)
    _ = (192 * lam + 24) * (x * d * Ψ) + 3 * c * (x * x)          + 3 * c * (x * y) := by ring
    _ ≤ (192 * lam + 24) * Φ + 3 * c * measure_element ^ 2 + 3 * c *      measure_element ^ 2 := by gcongr
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast    ht : (6 * c : ℝ) ≤ t) (sq_nonneg measure_element)]

lemma modular_permutation_embedding_bound (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁]
    [Nonempty G] {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ modular_matrix_space k)
    {f₁ : G₁ → Equiv.Perm (modular_matrix_space k)} {fl : G → Equiv.Perm (modular_matrix_space k)}
    (hh : ∀ 𝓕 p j, hyp 𝓕 p j → finite_permutation_bound 𝓕 p j fl β ld) (hR : SubspaceDivisorData f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, finite_pair_substitution_estimate hyp D (PointedDifferentialAlgebra G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', hc'⟩ := port_permutation_bound D fl port hR c
  refine ⟨6 * c' + 4 * card D + 1, Module.finrank (ZMod 2) (modular_matrix_space k),
    fun 𝒜 nR N K log_growth_bound_1 s B measure_element Φ ok hy global_bound_of_local_estimates_1 sd hΦ zero_free_polydisc_iff_ring_bifiltration => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_arg_4041, sym, state, wedge_derivative_formula⟩ := zero_free_polydisc_iff_ring_bifiltration
  have hXB : card X ≤ B := by exact_mod_cast h_arg_4041.trans sd.nodes
  have hσ : 𝒜.σ₁ ≤ B := by
    have h1 : 𝒜.z * 𝒜.σ₁ ≤ B := by exact_mod_cast (sd.sum_lattice_height_sq_le (by omega)).trans sd.nodes
    nlinarith [𝒜.hz.out]
  have hH : card (modular_matrix_space k) ≤ 4 * card D := by simpa [modular_matrix_space] using hk
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    unfold sym ((Nat.mul_le_mul_right log_growth_bound_1 (by omega)).trans_lt sd.exists_finite_invariant_extension)
  obtain ⟨pm, h_loc_5659, h_loc_7724, projection_intertwines_matrix, st, h_arg_4487⟩ := hc' 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) state (sd.mul_succ_lt_capacity (by omega)) (wedge_derivative_formula.trans hΦ)
    sd.witt_substitution_bound (sd.mul_vanishing_bound_le_capacity (by nlinarith) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := permutation_estimate_transport sym' ε h_loc_5659 projection_intertwines_matrix
  refine ⟨X, _, ‹_›, fun q => ad_kernel_stable ε (pm q) (h_loc_5659 q), h_loc_7724, by simpa using h_arg_4041,
    ⟨Y, _, e, hY.trans (Nat.mul_le_mul_right _ (by omega)), hc⟩,
    st.mono (by omega) (by gcongr; omega) (by nlinarith) (Nat.mul_le_mul_right _ (by omega)) le_rfl,
    ?_⟩
  simp only [card_pointed_differential_algebra, Nat.cast_mul, Nat.cast_ofNat]
  exact scaled_product_inequality state.nonneg_of_invariant_approximation hH h_arg_4041 (by positivity) (sd.sum_lattice_height_sq_le (by omega)) wedge_derivative_formula (by omega) h_arg_4487

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
