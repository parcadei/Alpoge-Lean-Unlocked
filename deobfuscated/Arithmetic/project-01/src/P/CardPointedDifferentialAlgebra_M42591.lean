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

lemma card_pointed_differential_algebra (G₁ G : Type) [Fintype G₁] [Fintype G] : card (PointedDifferentialAlgebra G₁ G) = 3 * (card G₁ * card G) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [optional_sum_weight]
  ring

private lemma permutation_estimate_transport {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {log_growth_bound_1 s : ℕ}
    {π' : D → Equiv.Perm X'} (h : mem_valuation_relation_of_basis_power log_growth_bound_1 s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'} (fl : Q → Equiv.Perm H)
    (projection_intertwines_matrix : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) : mem_valuation_relation_of_basis_power (card H * log_growth_bound_1) s fun q => ad_kernel_stable ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, h_arg_8994, comm⟩ := h
  refine ⟨H × Y, inferInstance, ((Equiv.prodAssoc ..).trans
    ((Equiv.prodComm ..).trans (e.prodCongr (.refl _)))).trans ε, ?_, fun q => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ h_arg_8994
  · have mem : ∀ u, pm q u ∈ FilteredCoefficientConditions e := fun u => by
      rcases projection_intertwines_matrix q u with h | ⟨i, h⟩ <;> rw [h]
      exacts [one_mem _, comm i]
    choose σ v wed_100 using fun u => equivariant_iff_skew_translation.1 (mem u)
    exact equivariant_iff_skew_translation.2 ⟨fun y => (fl q y.1, σ y.1 y.2), fun y => v y.1 y.2, fun y w => by simp [wed_100]⟩

private lemma scaled_product_inequality {x d h c t lam : ℕ} {g y Ψ h_loc_7724 Φ measure_element : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d) (hx : x ≤ measure_element)
    (hy0 : 0 ≤ y) (hy : y ≤ measure_element) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (h_loc_20096 : g * h_loc_7724 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * h_loc_7724 ≤ (192 * lam + 24) * Φ + t * measure_element ^ 2 := by
  have hh' : (h : ℝ) ≤ 4 * d := by exact_mod_cast hh
  have ht' : (6 * c : ℝ) ≤ t := by exact_mod_cast ht
  have hX : 0 ≤ measure_element := hy0.trans hy
  calc x * (3 * g) * h_loc_7724 = 3 * x * (g * h_loc_7724) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * h * Ψ + c * x +           c * y) := by gcongr
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c           * measure_element + c * measure_element) := by gcongr
    _ = (192 * lam + 24) * (x * d * Ψ) + 6 * c * (x         * measure_element) := by ring
    _ ≤ (192 * lam + 24) * Φ + t * (measure_element * measure_element) := by gcongr
    _ = (192 * lam + 24) * Φ + t * measure_element ^ 2 := by ring

lemma modular_permutation_embedding_bound (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ modular_matrix_space k) {f₁ : G₁ → Equiv.Perm (modular_matrix_space k)}
    {fl : G → Equiv.Perm (modular_matrix_space k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → finite_permutation_bound 𝓕 p j fl β ld)
    (hR : SubspaceDivisorData f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, finite_pair_substitution_estimate hyp D (PointedDifferentialAlgebra G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', h⟩ := port_permutation_bound D fl port hR c
  obtain ⟨t, hc, hd, h1⟩ : ∃ t, 6 * c' ≤ t ∧ 4 * card D ≤ t ∧ 1 ≤ t :=
    ⟨6 * c' + 4 * card D + 1, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (modular_matrix_space k), fun 𝒜 nR N K log_growth_bound_1 s B measure_element Φ ok hy global_bound_of_local_estimates_1 sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_arg_4041, sym, state, wedge_derivative_formula⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.mul_log_growth_lt_pow (by omega))
  have hXB : card X ≤ B := by exact_mod_cast h_arg_4041.trans sd.nodes
  have lattice_height_data_1 := sd.sum_lattice_height_sq_le h1
  have hσ : 𝒜.σ₁ ≤ B := by
    have hz : 0 < 𝒜.z := lt_of_lt_of_le two_pos 𝒜.hz.out
    exact (Nat.le_mul_of_pos_left _ hz).trans (by exact_mod_cast lattice_height_data_1.trans sd.nodes)
  have count : c' * (B + card X + 𝒜.σ₁) ≤ t * B :=
    calc c' * (B + card X + 𝒜.σ₁) ≤ c' * (6 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * c' * B := by ring
      _ ≤ t * B := Nat.mul_le_mul_right _ hc
  obtain ⟨pm, h_loc_5659, h_loc_7724, projection_intertwines_matrix, state', h_arg_4487⟩ := h 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) state (sd.mul_succ_lt_capacity (by omega)) (wedge_derivative_formula.trans hΦ)
    sd.witt_substitution_bound (sd.mul_vanishing_bound_le_capacity (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) count) (by omega))
  have h_loc_25185 : card (modular_matrix_space k) = 2 ^ k := by simp
  obtain ⟨Y, _, e, h_arg_8994, comm⟩ := permutation_estimate_transport sym' ε h_loc_5659 projection_intertwines_matrix
  refine ⟨X, _, ‹_›, _, h_loc_7724, by rwa [one_mul], ⟨Y, _, e, h_arg_8994.trans (Nat.mul_le_mul_right _ (by omega)), comm⟩,
    state'.mono (by omega) (by gcongr; omega) (Nat.add_le_add_left count _) (Nat.mul_le_mul_right _ (by omega))
      le_rfl, ?_⟩
  rw [card_pointed_differential_algebra]
  push_cast
  exact scaled_product_inequality state.nonneg_of_invariant_approximation (h_loc_25185 ▸ hk) h_arg_4041 (by positivity) lattice_height_data_1 wedge_derivative_formula hc h_arg_4487

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
