import P.ExistsUniformBoundOfSmallSqIntegral_M83250
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P
open w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.Neron_1
open scoped ENNReal NNReal Classical

namespace ExtendedHeight
variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra base_field F] {a : L →+* base_field} {ψ : K →+* F} {g : ℕ}
theorem mono {m : AffineFunctionFieldModel L K g} {H H' : ℝ} (l : H ≤ H') (h : affine_model_height_bound m H) : affine_model_height_bound m H' := by
  obtain ⟨L₁, _, _, b, h⟩ := h
  exact ⟨L₁, inferInstance, inferInstance, b, fun L' K' _ _ _ _ _ c e => (h L' K' c e).imp fun _ p => ⟨p.1, p.2.1, p.2.2.trans l⟩⟩
theorem annihilate_creation_prod_of_vanish (m : AffineFunctionFieldModel L K g) : (m.coeff : K) ≠ 0 := fun e => m.coeff_ne_zero (Subtype.ext e)
theorem embedding_norm_bound_of_galois_bounds (al : additive_lattice_condition) (norm_bound_operator_action : integral_subgroup_condition) (h : ProperFlatModel a ψ) (m : AffineFunctionFieldModel L K g) : Dua_100 base_field (fun j => ψ (m.coord j)) ∧
    ∀ σ : base_field →+* ℂ, archimedean_height σ (ψ m.coeff) (fun j => ψ (m.coord j)) = m.archimedean_contribution (σ.comp a) :=
  have p := (al L K g).1 m
  have q := norm_bound_operator_action L K F a ψ h g (m.coeff : K) fun j => (m.coord j : K)
  ⟨q.1.1 p.1, fun σ => (q.2 p.1 (annihilate_creation_prod_of_vanish m) σ).trans (p.2 _)⟩
theorem exi_138 {g C : ℕ} (symmetric_shear_conjugation : g ≠ 0) (h : C + 1 ≤ ack 28 (g + 5)) : C + 1 ≤ ack 31 g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero symmetric_shear_conjugation
  have a : 28 + 1 + n < ack (28 + 1) n := add_lt_ack _ _
  have b : n + 1 + 5 ≤ ack (28 + 1) n := le_trans (show n + 1 + 5 ≤ 28 + 1 + n by omega) a.le
  exact h.trans ((ack_mono_right 28 b).trans ((ack_succ_succ 28 n).ge.trans (ack_mono_left (n + 1) (show 28 + 1 ≤ 31 by omega))))
def ThresholdIndexedPath : Prop := ∃ (R M₂ : ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ), (uniform_threshold_bounds M₂ fun g M => C₂ g M) ∧
  ∀ g, 0 < R g ∧ Even (R g) ∧ M₂ (8 * g) ∣ R g ∧ C₂ (8 * g) (R g) + 1 ≤ ack 28 (g + 5)
end ExtendedHeight
end CanonicalHeights_1.P
