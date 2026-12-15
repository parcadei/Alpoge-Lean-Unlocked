module

public import P.TupleClosureAxioms_M37059

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Log_1

private theorem exists_period_endomorphism (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @eventually_pow_le_two_pow Val.aeval_zero_of_universal_vanishing c 1
  have := hb (b₀ + 10000) (Nat.le_add_right ..)
  rw [pow_one] at this
  exact ⟨b₀ + 10000, Nat.le_add_left .., (Nat.le_add_right ..).trans this⟩

private def natural_growth_bound_3 (a : ℕ) : ℕ := 464 + 2 * (12 * (a * 466) + 11)
private def growth_threshold (a : ℕ) : ℕ := a * natural_growth_bound_3 a + 1021 * (a * natural_growth_bound_3 a + natural_growth_bound_3 a) + 1

private def finite_scale_parameters (k : subgroup_set_condition) (g : ArithmeticParameterTuple) (I₁ I₂ l l₂ T₂ T' : ℕ) : FiniteScaleParameters :=
  let T := T' + (l + 1)
  { T', l, T₂, l₂, I₁, I₂
    H := 2 ^ (10 * g.ζ) - 1, b := 10 * g.ζ, π := 2 ^ g.p, q := 2 ^ (22 * g.ζ)
    ThetaAdditionLaw := 2 ^ g.R, ArithmeticProjectorData := 2 ^ g.R, skew_adjoint_of_hermitian_contraction := 2 ^ g.R, k₀ := 2 ^ (g.A₁ + g.Γ + g.p + g.ζ), W₀ := 2 ^ g.w₀
    y := 2 ^ (g.Γ + g.Ω), Co := 2 ^ (2 * g.A₁ + 2 * g.ζ), coordinate_map_condition := 2 ^ (4 * g.A₁ + 3 * g.ζ)
    no := 2 ^ (12 * g.A₁ + 10 * g.ζ), γ₁ := 2 ^ g.Γ, padic_subfield_condition := g.ζ, σ₁ := 2 ^ g.s₁, q₁ := g.μ
    is_valuation_admissible := 2 ^ (3 * g.A₂ + 2 * I₂ + 3 * g.ζ), right_exponent_spec := 2 ^ (6 * g.A₂ + 4 * I₂ + 5 * g.ζ)
    integral_matrix_hypotheses_of_growth := 2 ^ (18 * g.A₂ + 12 * I₂ + 16 * g.ζ), γ₂ := 2 ^ I₂
    dyadic_bound_eq := 4 * (0 + k.K * 2 ^ (12 * g.A₁ + 10 * g.ζ)) + g.ζ
    σ₂ := 2 ^ g.s₂, σ₃ := 2 ^ (2 * g.A₁ + g.Γ + 2 * (l + 1) + I₂ + g.ζ)
    D₁ := 2 ^ (25 * (g.A₂ + I₂)), D := 2 ^ (2 * l₂), d := 2 * l₂, chain_degree_pos := Nat.two_pow_pos _
    s := 2 ^ (g.Ω + T + 11 * g.ζ), Δ := 2 ^ (g.Ω + T), h₀ := 2 ^ (g.Ω + 22 * g.ζ)
    h := 2 ^ (g.Ω + 22 * g.ζ) * 2 ^ T + 1
    left_dyadic_scale := 2 ^ (g.Ω + T + g.A₁ + g.Γ + g.ζ), right_scale_spec := 2 ^ (g.Ω + T + g.A₂ + I₂ + 2 * g.ζ)
    dyadic_scale := 2 ^ (2 * g.A₁ + 2 * (l + 1) + I₂ + 2 * g.ζ), combined_size_bound_1 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + 2 * I₂ + g.A₂ + 2 * g.ζ)
    Λ := T₂ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    OrbitChartFamily := 2 ^ g.exists_diagonalizing_matrix, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), transfer_of_algebraic_independent_images := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), definable_exists_of_reindexing := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    map_polynomial_family_comp := 2 ^ (74 * g.ζ), w := 3 * T, complex_transform := 2 ^ (g.Ω + 167 * g.ζ) }

private theorem tuple_closure_axioms_hold (k : subgroup_set_condition) {g : ArithmeticParameterTuple} (hμ : bounded_lattice_pairs_of_mem g.μ g.ν) (I₁ I₂ l l₂ T₂ T' : ℕ) :
    TupleClosureAxioms (finite_scale_parameters k g I₁ I₂ l l₂ T₂ T') g := by
  constructor
  case μ => exact hμ
  case H => exact Nat.sub_add_cancel Nat.one_le_two_pow
  all_goals rfl

theorem matrix_span_of_local_relations (k : subgroup_set_condition) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ scaled_product_le_scaled_sq : FiniteGrowthConstants, scaled_product_le_scaled_sq.e' = e' →
    ∃ P g, Choice k scaled_product_le_scaled_sq P g := by
  refine ⟨2 * growth_threshold k.a + 8, Nat.le_add_left .., fun scaled_product_le_scaled_sq he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + scaled_product_le_scaled_sq.x + scaled_product_le_scaled_sq.C + scaled_product_le_scaled_sq.C₂ + scaled_product_le_scaled_sq.C₃ + scaled_product_le_scaled_sq.n₀ + scaled_product_le_scaled_sq.β + scaled_product_le_scaled_sq.K :=
    ⟨_, rfl⟩
  obtain ⟨ν, h_loc_2383, hν⟩ := exists_period_endomorphism ((10400 + 20 * scaled_product_le_scaled_sq.C₂ + 2 * scaled_product_le_scaled_sq.C₃) * growth_threshold k.a * (10000 + scaled_product_le_scaled_sq.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + scaled_product_le_scaled_sq.C₃) * ν := ⟨_, rfl⟩
  have h_loc_1633 : 10000 * ν + scaled_product_le_scaled_sq.C₃ * ν = ζ := by rw [hζ, add_mul]
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (464 * ζ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = 464 * ζ + 2 * (12 * A₁ + 11 * ζ) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + scaled_product_le_scaled_sq.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 10 * l + (S + scaled_product_le_scaled_sq.C₃ * (2 * τ)) := ⟨_, rfl⟩
  have a1 : 464 * ζ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have a2 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have h_loc_8968 : τ = growth_threshold k.a * ζ := by rw [hτ, hl₂, ← hA₂, hI₂, ← hA₁, growth_threshold, natural_growth_bound_3]; ring
  have μν : bounded_lattice_pairs_of_mem μ ν := by
    refine le_trans ?_ hν
    calc μ = (10400 + 20 * scaled_product_le_scaled_sq.C₂ + 2 * scaled_product_le_scaled_sq.C₃) * growth_threshold k.a * (10000 + scaled_product_le_scaled_sq.C₃) * ν + S := by rw [hμ, hl, h_loc_8968, hζ]; ring
      _ ≤ _ := by rw [add_mul _ S]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by                omega)) _
  have kt : 100 * μ ≤ 2 ^ (74 * ζ) := valuation_subring_le_of_center_le ((bounded_lattice_pairs_of_mem.bounded_projection_nat_cast _ : bounded_lattice_pairs_of_mem 100 100).mul μν) (.lie_factor_iso_scale _) (by omega)
  have transfer_of_algebraic_independent_images : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ := valuation_subring_le_of_center_le ((bounded_lattice_pairs_of_mem.bounded_projection_nat_cast _ : bounded_lattice_pairs_of_mem 100 100).mul (.lie_factor_iso_scale _)) (.lie_factor_iso_scale _) (by omega)
  obtain ⟨exists_diagonalizing_matrix, hwb⟩ : ∃ exists_diagonalizing_matrix, exists_diagonalizing_matrix + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1) = 10 * 2 ^ τ :=
    ⟨10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)), by omega⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ + τ + 2 * 2 ^ τ = 10 * 2 ^ τ + 4 * ζ := ⟨8 * 2 ^ τ + 4 * ζ - τ, by omega⟩
  let p := exists_diagonalizing_matrix + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁
  let T' := p + (l + 1) + 464 * ζ + A₁ + ζ
  let g : ArithmeticParameterTuple :=
    { ν, ζ, μ, τ, A₁, A₂, p, exists_diagonalizing_matrix, w₃, Γ := 464 * ζ, Ω := p + (l + 1), α₀ := 12 * A₁ + 11 * ζ, w₀ := exists_diagonalizing_matrix + A₂ + I₂
      R := exists_diagonalizing_matrix + A₂ + I₂ + (A₁ + (463 * ζ + 2 * (12 * A₁ + 11 * ζ)) + A₂ + (l + 1)) + l₂ + A₁
      s₁ := 464 * ζ + p + (p + (l + 1) + 464 * ζ + ζ + (l + 1))
      s₂ := exists_diagonalizing_matrix + 2 * A₁ + I₂ + 2 * (l + 1) + (T' + (l + 1)) + 464 * ζ }
  refine ⟨finite_scale_parameters k g (464 * ζ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) T', g, ?_, ?_, tuple_closure_axioms_hold k μν .., rfl, h3⟩
  · constructor
    case A₁ => exact hA₁
    case A₂ => exact hA₂
    case I₂ => exact hI₂
    case l₂ => exact hl₂
    case τ => exact hτ
    case l => exact hl
    all_goals rfl
  · refine ⟨⟨h_loc_2383, (Nat.le_add_right ..).trans h_loc_1633.le, a1, a2, (Nat.le_add_right ..).trans hμ.ge, hwb⟩, ⟨kt, transfer_of_algebraic_independent_images⟩,
      hS ▸ (Nat.le_add_left ..).trans hμ.ge, (Nat.le_add_left ..).trans h_loc_1633.le, ?_,
      hw₃.trans (congrArg (· + 4 * ζ) hwb.symm)⟩
    change 2 * τ ≤ scaled_product_le_scaled_sq.e' * ζ
    rw [he, h_loc_8968, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

end Ari_102.PolynomialEliminationData
