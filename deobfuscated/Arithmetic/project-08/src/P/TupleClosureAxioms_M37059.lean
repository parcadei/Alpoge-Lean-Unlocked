module

public import P.DifferentialGeneratingSystem_M33067
public import P.EtaleSolutionProductRatio_M17606

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Log_1

structure ArithmeticParameterTuple where
  (ν ζ μ τ Γ Ω A₁ A₂ α₀ p R w₀ exists_diagonalizing_matrix w₃ s₁ s₂ : ℕ)

structure ParameterIdentities (k : subgroup_set_condition) (scaled_product_le_scaled_sq : FiniteGrowthConstants) (P : FiniteScaleParameters) (g : ArithmeticParameterTuple) : Prop where
  A₁ : k.a * P.I₁ = g.A₁
  A₂ : k.a * P.I₂ = g.A₂
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = g.Γ + 2 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  I₂ : P.I₂ = g.Γ + 2 * g.α₀
  l₂ : P.l₂ = 1021 * (g.A₂ + P.I₂)
  τ : g.τ = g.A₂ + P.l₂ + g.ζ
  l : P.l = 1040 * g.τ + scaled_product_le_scaled_sq.C₂ * (2 * g.τ)
  T₂ : P.T₂ = g.A₁ + P.I₂ + g.A₂ + (P.l + 1) + g.ζ
  Λ : P.Λ = P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + 2 * g.ζ
  w₀ : g.w₀ = g.exists_diagonalizing_matrix + g.A₂ + P.I₂
  p : g.p = g.w₀ + (g.A₁ + P.I₂ + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  R : g.R = g.w₀ + (g.A₁ + (463 * g.ζ + 2 * g.α₀) + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  Ω : g.Ω = g.p + (P.l + 1)
  T' : P.T' = g.Ω + g.Γ + g.A₁ + g.ζ
  s₁ : g.s₁ = g.Γ + g.p + (g.Ω + g.Γ + g.ζ + (P.l + 1))
  s₂ : g.s₂ = g.exists_diagonalizing_matrix + 2 * g.A₁ + P.I₂ + 2 * (P.l + 1) + P.T + g.Γ
  b : P.b = 10 * g.ζ
  padic_subfield_condition : P.padic_subfield_condition = g.ζ
  dyadic_bound_eq : P.dyadic_bound_eq = 4 * P.α k + g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2 * P.l₂
  w : P.w = 3 * P.T
  map_polynomial_family_comp : P.map_polynomial_family_comp = P.kt

structure ScaleHierarchy (k : subgroup_set_condition) (scaled_product_le_scaled_sq : FiniteGrowthConstants) (P : FiniteScaleParameters) (g : ArithmeticParameterTuple) : Prop where
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ P.I₁ ≤ g.A₁ ∧ P.I₂ ≤ g.A₂ ∧ 10 * P.l ≤ g.μ ∧
    g.Ω = 10 * P.transfer_of_algebraic_independent_images
  kt : 100 * g.μ ≤ P.kt ∧ 100 * P.kt ≤ P.transfer_of_algebraic_independent_images
  regular_level_log_bounds : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + scaled_product_le_scaled_sq.x + scaled_product_le_scaled_sq.C + scaled_product_le_scaled_sq.C₂ + scaled_product_le_scaled_sq.C₃ + scaled_product_le_scaled_sq.n₀ + scaled_product_le_scaled_sq.β + scaled_product_le_scaled_sq.K +
    scaled_product_le_scaled_sq.C₃ * (2 * g.τ) ≤ g.μ
  ζ : scaled_product_le_scaled_sq.C₃ * g.ν ≤ g.ζ
  τ : 2 * g.τ ≤ scaled_product_le_scaled_sq.e' * g.ζ
  w₃ : g.w₃ + g.τ + 2 * P.transfer_of_algebraic_independent_images = g.Ω + 4 * g.ζ

structure TupleClosureAxioms (P : FiniteScaleParameters) (g : ArithmeticParameterTuple) : Prop where
  μ : bounded_lattice_pairs_of_mem g.μ g.ν
  z : nat_pair_condition P.z g.ζ
  lam : nat_pair_condition P.lam g.ζ
  transfer_of_algebraic_independent_images : nat_pair_condition P.transfer_of_algebraic_independent_images g.τ
  H : nat_pair_condition (P.H + 1) P.b
  π : nat_pair_condition P.π g.p
  q : nat_pair_condition P.q (22 * g.ζ)
  ThetaAdditionLaw : nat_pair_condition P.ThetaAdditionLaw g.R
  ArithmeticProjectorData : nat_pair_condition P.ArithmeticProjectorData g.R
  skew_adjoint_of_hermitian_contraction : nat_pair_condition P.skew_adjoint_of_hermitian_contraction g.R
  definable_exists_of_reindexing : nat_pair_condition P.definable_exists_of_reindexing (g.p + 1032 * g.τ)
  y : nat_pair_condition P.y (g.Γ + g.Ω)
  γ₁ : nat_pair_condition P.γ₁ g.Γ
  k₀ : nat_pair_condition P.k₀ (g.A₁ + g.Γ + g.p + g.ζ)
  σ₁ : nat_pair_condition P.σ₁ g.s₁
  Co : nat_pair_condition P.Co (2 * g.A₁ + 2 * g.ζ)
  coordinate_map_condition : nat_pair_condition P.coordinate_map_condition (4 * g.A₁ + 3 * g.ζ)
  no : nat_pair_condition P.no (12 * g.A₁ + 10 * g.ζ)
  left_dyadic_scale : nat_pair_condition P.left_dyadic_scale (g.Ω + P.T + g.A₁ + g.Γ + g.ζ)
  γ₂ : nat_pair_condition P.γ₂ P.I₂
  W₀ : nat_pair_condition P.W₀ g.w₀
  OrbitChartFamily : nat_pair_condition P.OrbitChartFamily g.exists_diagonalizing_matrix
  W₃ : nat_pair_condition P.W₃ g.w₃
  σ₂ : nat_pair_condition P.σ₂ g.s₂
  σ₃ : nat_pair_condition P.σ₃ (2 * g.A₁ + g.Γ + 2 * (P.l + 1) + P.I₂ + g.ζ)
  is_valuation_admissible : nat_pair_condition P.is_valuation_admissible (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ)
  right_exponent_spec : nat_pair_condition P.right_exponent_spec (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ)
  integral_matrix_hypotheses_of_growth : nat_pair_condition P.integral_matrix_hypotheses_of_growth (18 * g.A₂ + 12 * P.I₂ + 16 * g.ζ)
  right_scale_spec : nat_pair_condition P.right_scale_spec (g.Ω + P.T + g.A₂ + P.I₂ + 2 * g.ζ)
  dyadic_scale : nat_pair_condition P.dyadic_scale (2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ)
  combined_size_bound_1 : nat_pair_condition P.combined_size_bound_1 (2 * g.A₁ + 2 * (P.l + 1) + 2 * P.I₂ + g.A₂ + 2 * g.ζ)
  x₂ : nat_pair_condition P.x₂ (g.w₀ + 5 * g.τ + g.ζ)
  D₁ : nat_pair_condition P.D₁ (25 * (g.A₂ + P.I₂))
  D : nat_pair_condition P.D P.d
  v₀ : nat_pair_condition P.v₀ g.Ω
  v : nat_pair_condition P.v (g.Ω + 5 * g.ζ)
  C₀ : nat_pair_condition P.C₀ (23 * g.ζ)
  C₀' : nat_pair_condition P.C₀' (24 * g.ζ)
  n : nat_pair_condition P.n (73 * g.ζ)
  kt : nat_pair_condition P.kt (74 * g.ζ)
  Δ : nat_pair_condition P.Δ (g.Ω + P.T)
  m₃ : nat_pair_condition P.m₃ (g.Ω + P.T + 9 * g.ζ)
  g' : nat_pair_condition P.g (g.Ω + P.T + 11 * g.ζ)
  s : nat_pair_condition P.s (g.Ω + P.T + 11 * g.ζ)
  h₀ : nat_pair_condition P.h₀ (g.Ω + 22 * g.ζ)
  c₁ : nat_pair_condition P.c₁ (g.Ω + P.T + 23 * g.ζ)
  m₁ : nat_pair_condition P.m₁ (g.Ω + P.T + g.Γ + 2 * g.ζ)
  c : nat_pair_condition P.c (g.Ω + P.T + g.Γ + 13 * g.ζ)
  c₂ : nat_pair_condition P.c₂ (g.Ω + P.T + g.Γ + 14 * g.ζ)
  complex_transform : nat_pair_condition P.complex_transform (g.Ω + 167 * g.ζ)

structure Choice (k : subgroup_set_condition) (scaled_product_le_scaled_sq : FiniteGrowthConstants) (P : FiniteScaleParameters) (g : ArithmeticParameterTuple) : Prop where
  lin : ParameterIdentities k scaled_product_le_scaled_sq P g
  sc : ScaleHierarchy k scaled_product_le_scaled_sq P g
  exists_uniform_valuation_bound_of_is_algebraic : TupleClosureAxioms P g
  h : P.h = P.h₀ * 2 ^ P.T + 1
  K : 1 ≤ k.K

structure Flat (P : FiniteScaleParameters) (g : ArithmeticParameterTuple) : Prop where
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = 466 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂
  T₂ : P.T₂ = g.A₁ + g.A₂ + P.I₂ + P.l + g.ζ + 1
  Λ : P.Λ = 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 3 * g.ζ + 2
  w₀ : g.w₀ = g.exists_diagonalizing_matrix + g.A₂ + P.I₂
  p : g.p = g.exists_diagonalizing_matrix + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + P.l + 1
  R : g.R = g.exists_diagonalizing_matrix + 26 * g.A₁ + 1023 * g.A₂ + 1022 * P.I₂ + P.l + 485 * g.ζ + 1
  Ω : g.Ω = g.exists_diagonalizing_matrix + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2
  T' : P.T' = g.exists_diagonalizing_matrix + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2
  T : P.T = g.exists_diagonalizing_matrix + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 3 * P.l + 465 * g.ζ + 3
  s₁ : g.s₁ = 2 * g.exists_diagonalizing_matrix + 4 * g.A₁ + 2046 * g.A₂ + 2046 * P.I₂ + 4 * P.l + 929 * g.ζ + 4
  s₂ : g.s₂ = 2 * g.exists_diagonalizing_matrix + 5 * g.A₁ + 1023 * g.A₂ + 1024 * P.I₂ + 5 * P.l + 929 * g.ζ + 5
  b : P.b = 10 * g.ζ
  padic_subfield_condition : P.padic_subfield_condition = g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2042 * g.A₂ + 2042 * P.I₂
  map_polynomial_family_comp : P.map_polynomial_family_comp = P.kt
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ 466 * g.ζ ≤ g.A₁ ∧ P.I₂ = 24 * g.A₁ + 486 * g.ζ ∧ P.I₂ ≤ g.A₂ ∧
    g.τ = 1022 * g.A₂ + 1021 * P.I₂ + g.ζ ∧ 1040 * g.τ ≤ P.l ∧ 10 * P.l ≤ g.μ ∧ 10000 * g.μ ≤ P.transfer_of_algebraic_independent_images ∧
    g.exists_diagonalizing_matrix + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 = 10 * P.transfer_of_algebraic_independent_images

theorem Choice.flat {k : subgroup_set_condition} {scaled_product_le_scaled_sq : FiniteGrowthConstants} {P : FiniteScaleParameters} {g : ArithmeticParameterTuple} (h : Choice k scaled_product_le_scaled_sq P g) : Flat P g := by
  have l := h.lin
  have Γ := l.Γ
  have I₁ : P.I₁ = 466 * g.ζ := by rw [l.I₁, Γ]; ring
  have I₂ : P.I₂ = 24 * g.A₁ + 486 * g.ζ := by rw [l.I₂, l.α₀, Γ]; ring
  have l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂ := by rw [l.l₂]; ring
  have Ω : g.Ω = g.exists_diagonalizing_matrix + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 := by rw [l.Ω, l.p, l.w₀, l₂]; ring
  have T' : P.T' = g.exists_diagonalizing_matrix + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2 := by rw [l.T', Ω, Γ]; ring
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le, order_dvd_two_pow⟩ := h.sc.order
  obtain ⟨t1, t2⟩ := h.sc.kt
  refine ⟨Γ, I₁, l.α₀, l₂, ?_, ?_, l.w₀, ?_, ?_, Ω, T', ?_, ?_, ?_, l.b, l.padic_subfield_condition, l.q₁, ?_, l.map_polynomial_family_comp, def_101, ist_100, I₁ ▸ matrix_criterion_of_valuation_reduction, I₂, parameter_product_le_1,
    ?_, l.l ▸ Nat.le_add_right .., cubic_threshold_le, by omega, Ω ▸ order_dvd_two_pow⟩
  · rw [l.T₂]; ring
  · rw [l.Λ, l.T₂, l₂]; ring
  · rw [l.p, l.w₀, l₂]; ring
  · rw [l.R, l.w₀, l₂, l.α₀]; ring
  · rw [FiniteScaleParameters.T, T']; ring
  · rw [l.s₁, Ω, l.p, l.w₀, l₂, Γ]; ring
  · rw [l.s₂, FiniteScaleParameters.T, T', Γ]; ring
  · rw [l.d, l₂]; ring
  · rw [l.τ, l₂]; ring

macro "elimination_of_distinct_indices " h:ident : tactic => `(tactic|
  (have lin := Choice.lin $h
   have fl := Choice.flat $h
   try simp only [max_add, add_max, mul_max, max_le_iff, max_lt_iff, lin.A₁, lin.A₂, lin.w] at *
   try simp only [fl.Γ, fl.I₁, fl.α₀, fl.l₂, fl.T₂, fl.Λ, fl.w₀, fl.p, fl.R, fl.Ω, fl.T', fl.T, fl.s₁, fl.s₂, fl.b,
     fl.padic_subfield_condition, fl.q₁, fl.d, fl.map_polynomial_family_comp] at *
   have order := fl.order
   repeat' apply And.intro
   all_goals omega))
macro "ad_span_le_iff " h:ident : tactic => `(tactic|
  ((with_reducible first | apply valuation_subring_le_of_center_le | apply valuation_lt_one_of_tendsto_zero); (· h_arg_9021); (· h_arg_12907); (· clear * - $h; elimination_of_distinct_indices $h)))
macro "ad_mem_iterate_succ " h:ident : tactic => `(tactic| (apply bounded_lattice_pairs_of_mem.mono; (· h_arg_9021); (· clear * - $h; elimination_of_distinct_indices $h)))
macro "h_arg_7088 " h:ident : tactic => `(tactic| (apply Moc_103.mono; (· h_arg_12907); (· clear * - $h; elimination_of_distinct_indices $h)))

end Ari_102.PolynomialEliminationData
