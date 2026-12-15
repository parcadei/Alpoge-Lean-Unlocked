module
public import P.ExistsSectionDerivativeMatrix_M69096

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.is_integral_at_place
open w_arith.MonotoneChainCompleteness w_arith.V.SchemeSetting_1

theorem radial_derivation_basis_formula (hFE : number_field_extension_condition_11) {k K : Type} [Field k]
    [NumberField k] [Field K] [Algebra k K] [CharZero K] {n : ℕ} (hrank : Module.rank K Ω[K⁄k] = n)
    (aev_100 : Module.Basis (Fin n) K (Derivation ℚ K K)) {τ y : Fin n → K}
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (τ a) = if a = b then 1 else 0) {a φ c : K}
    (h : a • φ • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (τ i)) =
      c • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (y i))) :
    a * φ = c * exists_section_derivative_matrix (fun j => aev_100 j) y := by
  obtain ⟨E, hE, -⟩ := hFE k K n hrank aev_100
  have hτ : (Matrix.of fun i j => aev_100 j (τ i)).det = 1 := by
    have bounded_field_representation_one : (Matrix.of fun i j => aev_100 j (τ i)) = 1 := by
      ext i j
      simp [has_deriv_at_radial_eval, Matrix.one_apply]
    rw [bounded_field_representation_one, Matrix.det_one]
  have hle_121 := congrArg E h
  simp only [map_smul, smul_eq_mul] at hle_121
  rw [hE τ, hE y, hτ, mul_one] at hle_121
  simpa [exists_section_derivative_matrix, mul_assoc] using hle_121

end w_arith.MonotoneChainCompleteness.is_integral_at_place
