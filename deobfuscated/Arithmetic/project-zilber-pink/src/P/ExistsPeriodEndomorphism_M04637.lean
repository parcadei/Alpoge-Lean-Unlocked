module
public import P.TupleClosureAxioms_M37059

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Log_1

private theorem exists_period_endomorphism (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @eventually_pow_le_two_pow Val.aeval_zero_of_universal_vanishing c 1
  refine ⟨b₀ + 10000, by omega, ?_⟩
  have h := hb (b₀ + 10000) (by omega)
  rw [pow_one] at h
  exact le_trans (Nat.le_add_right _ 2) h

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
  all_goals first | exact hμ | exact Nat.sub_add_cancel Nat.one_le_two_pow | rfl

theorem matrix_span_of_local_relations (k : subgroup_set_condition) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ scaled_product_le_scaled_sq : FiniteGrowthConstants, scaled_product_le_scaled_sq.e' = e' →
    ∃ P g, Choice k scaled_product_le_scaled_sq P g := by
  refine ⟨2 * growth_threshold k.a + 8, by omega, fun scaled_product_le_scaled_sq he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + scaled_product_le_scaled_sq.x + scaled_product_le_scaled_sq.C + scaled_product_le_scaled_sq.C₂ + scaled_product_le_scaled_sq.C₃ + scaled_product_le_scaled_sq.n₀ + scaled_product_le_scaled_sq.β +
    scaled_product_le_scaled_sq.K := ⟨_, rfl⟩
  obtain ⟨ν, hν, hc⟩ := exists_period_endomorphism ((10400 + 20 * scaled_product_le_scaled_sq.C₂ + 2 * scaled_product_le_scaled_sq.C₃) * growth_threshold k.a * (10000 + scaled_product_le_scaled_sq.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + scaled_product_le_scaled_sq.C₃) * ν := ⟨_, rfl⟩
  have h_le_5257 : 10000 * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  have h_le_5225 : scaled_product_le_scaled_sq.C₃ * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 464 * ζ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (Γ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, α₀ = 12 * A₁ + 11 * ζ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = Γ + 2 * α₀ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  have h_le_3157 : τ = growth_threshold k.a * ζ := by subst_vars; unfold growth_threshold natural_growth_bound_3; ring
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + scaled_product_le_scaled_sq.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, h_le_3748⟩ : ∃ μ, μ = 10 * l + S + scaled_product_le_scaled_sq.C₃ * (2 * τ) := ⟨_, rfl⟩
  have h_le_5147 : Γ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have h_loc_10225 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have hμ : bounded_lattice_pairs_of_mem μ ν := by
    have e : μ = (10400 + 20 * scaled_product_le_scaled_sq.C₂ + 2 * scaled_product_le_scaled_sq.C₃) * growth_threshold k.a * (10000 + scaled_product_le_scaled_sq.C₃) * ν + S := by
      rw [h_le_3748, hl, h_le_3157, hζ]; ring
    have hS' : S ≤ S * ν := Nat.le_mul_of_pos_right _ (by omega)
    unfold bounded_lattice_pairs_of_mem
    rw [add_mul] at hc
    omega
  have prime_condition_of_integral_matrix : 100 * μ ≤ 2 ^ (74 * ζ) :=
    valuation_subring_le_of_center_le (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.bounded_projection_nat_cast 100) hμ) (Moc_103.lie_factor_iso_scale _) (by show 100 + ν ≤ 74 * ζ; omega)
  have h_le_515 : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ :=
    valuation_subring_le_of_center_le (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.bounded_projection_nat_cast 100) (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _)) (Moc_103.lie_factor_iso_scale _) (by show 100 + 74 * ζ ≤ τ; omega)
  obtain ⟨exists_diagonalizing_matrix, hwb⟩ : ∃ exists_diagonalizing_matrix, exists_diagonalizing_matrix = 10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = exists_diagonalizing_matrix + A₂ + I₂ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = w₀ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = w₀ + (A₁ + (463 * ζ + 2 * α₀) + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨Ω, h_mem_2487⟩ : ∃ Ω, Ω = p + (l + 1) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = Γ + p + (Ω + Γ + ζ + (l + 1)) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = exists_diagonalizing_matrix + 2 * A₁ + I₂ + 2 * (l + 1) + (Ω + Γ + A₁ + ζ + (l + 1)) + Γ := ⟨_, rfl⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ = Ω + 4 * ζ - τ - 2 * 2 ^ τ := ⟨_, rfl⟩
  have h_loc_18065 : Ω = 10 * 2 ^ τ := by
    clear * - hwb hw₀ hp h_mem_2487 prime_condition_of_integral_matrix h_le_515 h_le_3748 hl hτ hl₂ hI₂ hα₀ hS
    omega
  have h_loc_463 : w₃ + τ + 2 * 2 ^ τ = Ω + 4 * ζ := by
    clear * - hw₃ h_loc_18065 prime_condition_of_integral_matrix h_le_515 h_le_3748 hl
    omega
  have hcon : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + scaled_product_le_scaled_sq.x + scaled_product_le_scaled_sq.C + scaled_product_le_scaled_sq.C₂ + scaled_product_le_scaled_sq.C₃ + scaled_product_le_scaled_sq.n₀ + scaled_product_le_scaled_sq.β + scaled_product_le_scaled_sq.K +
      scaled_product_le_scaled_sq.C₃ * (2 * τ) ≤ μ := by
    clear * - h_le_3748 hS
    omega
  have h_lt_665 : 2 * τ ≤ scaled_product_le_scaled_sq.e' * ζ := by
    rw [he, h_le_3157]; ring_nf; omega
  let g : ArithmeticParameterTuple := ⟨ν, ζ, μ, τ, Γ, Ω, A₁, A₂, α₀, p, R, w₀, exists_diagonalizing_matrix, w₃, s₁, s₂⟩
  refine ⟨finite_scale_parameters k g (Γ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) (Ω + Γ + A₁ + ζ), g, ?_, ?_,
    tuple_closure_axioms_hold k hμ _ _ _ _ _ _, rfl, h3⟩
  · exact ⟨hA₁, hA₂, hΓ, rfl, hα₀, hI₂, hl₂, hτ, hl, rfl, rfl, hw₀, hp, hR, h_mem_2487, rfl, hs₁, hs₂, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · have hlo_156 : 10 * l ≤ μ := by omega
    exact ⟨⟨hν, h_le_5257, h_le_5147, h_loc_10225, hlo_156, h_loc_18065⟩, ⟨prime_condition_of_integral_matrix, h_le_515⟩, hcon, h_le_5225, h_lt_665, h_loc_463⟩

end Ari_102.PolynomialEliminationData
