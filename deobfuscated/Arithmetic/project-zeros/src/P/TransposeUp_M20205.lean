module
public import P.TupleClosureAxioms_M37059

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Choice
open Log_1 FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)

variable {k : subgroup_set_condition} {scaled_product_le_scaled_sq : FiniteGrowthConstants} {P : FiniteScaleParameters} {g : ArithmeticParameterTuple} (h : Choice k scaled_product_le_scaled_sq P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : bounded_lattice_pairs_of_mem x g.ν := by
  exact h.exists_uniform_valuation_bound_of_is_algebraic.μ.hei_100 hx

structure projective_point_field_condition (k : subgroup_set_condition) (scaled_product_le_scaled_sq : FiniteGrowthConstants) (P : FiniteScaleParameters) (g : ArithmeticParameterTuple) : Prop where
  a : bounded_lattice_pairs_of_mem k.a g.ν
  e : bounded_lattice_pairs_of_mem k.e g.ν
  K : bounded_lattice_pairs_of_mem k.K g.ν
  n₀ : bounded_lattice_pairs_of_mem k.n₀ g.ν
  cp : bounded_lattice_pairs_of_mem k.cp g.ν
  x : bounded_lattice_pairs_of_mem scaled_product_le_scaled_sq.x g.ν
  C : bounded_lattice_pairs_of_mem scaled_product_le_scaled_sq.C g.ν
  C₂ : bounded_lattice_pairs_of_mem scaled_product_le_scaled_sq.C₂ g.ν
  C₃ : bounded_lattice_pairs_of_mem scaled_product_le_scaled_sq.C₃ g.ν
  n₄ : bounded_lattice_pairs_of_mem scaled_product_le_scaled_sq.n₀ g.ν
  β : bounded_lattice_pairs_of_mem scaled_product_le_scaled_sq.β g.ν
  padic_subfield : bounded_lattice_pairs_of_mem scaled_product_le_scaled_sq.K g.ν
  ζ : bounded_lattice_pairs_of_mem g.ζ g.ν
  τ : bounded_lattice_pairs_of_mem g.τ g.ν
  I₁ : bounded_lattice_pairs_of_mem P.I₁ g.ν
  I₂ : bounded_lattice_pairs_of_mem P.I₂ g.ν
  l : bounded_lattice_pairs_of_mem P.l g.ν
  l₂ : bounded_lattice_pairs_of_mem P.l₂ g.ν
  padic_subfield_condition : bounded_lattice_pairs_of_mem P.padic_subfield_condition g.ν
  q₁ : bounded_lattice_pairs_of_mem P.q₁ g.ν
  d : bounded_lattice_pairs_of_mem P.d g.ν
  Λ : bounded_lattice_pairs_of_mem P.Λ g.ν

theorem scaled_error_bounds : projective_point_field_condition k scaled_product_le_scaled_sq P g := by
  have := h.sc.regular_level_log_bounds
  constructor <;> apply small h <;> elimination_of_distinct_indices h

macro "h_arg_7682 " h:ident : tactic => `(tactic| (cases Choice.exists_uniform_valuation_bound_of_is_algebraic $h; cases Choice.scaled_error_bounds $h))

theorem local_subgroup_bounds_zero : Moc_103 k.K 0 := by
  exact Moc_103.witt_size_bound_of_pos_imp h.K
theorem transpose_up : bounded_lattice_pairs_of_mem P.T (g.τ + 16) := by
  have fl := h.flat; have := fl.T; have := fl.order
  rw [bounded_lattice_pairs_of_mem, pow_add, ← h.exists_uniform_valuation_bound_of_is_algebraic.transfer_of_algebraic_independent_images]; omega
theorem local_subgroup_bounds_tau : Moc_103 P.T g.τ := by
  have fl := h.flat; have := fl.T; have := fl.order
  rw [Moc_103, ← h.exists_uniform_valuation_bound_of_is_algebraic.transfer_of_algebraic_independent_images]; omega
theorem padic_subfield_triple_sum : bounded_lattice_pairs_of_mem (P.T + P.T + P.T) (2 * g.τ) := by
  have hT := transpose_up h; have o := h.flat.order
  rw [bounded_lattice_pairs_of_mem, pow_add, ← h.exists_uniform_valuation_bound_of_is_algebraic.transfer_of_algebraic_independent_images] at hT; rw [bounded_lattice_pairs_of_mem, two_mul, pow_add, ← h.exists_uniform_valuation_bound_of_is_algebraic.transfer_of_algebraic_independent_images]
  have : 196608 ≤ P.transfer_of_algebraic_independent_images := by omega
  norm_num at hT; nlinarith
theorem log_add_two_le_mu : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := (transpose_up h).derivation_bound_of_gauss_valuation; have := h.flat.order; omega
theorem binary_logarithm_bound : bounded_lattice_pairs_of_mem (Nat.log 2 P.T + 2) g.ν := by
  exact small h (log_add_two_le_mu h)
theorem padic_subfield_nu : bounded_lattice_pairs_of_mem P.Ari_100 g.ν := by
  exact (binary_logarithm_bound h).hei_100 (Nat.le_succ _)
theorem padic_subfield_height : bounded_lattice_pairs_of_mem P.H P.b := by
  exact h.exists_uniform_valuation_bound_of_is_algebraic.H.up.hei_100 (Nat.le_succ _)
theorem padic_valued_complex_subfield_bound : bounded_lattice_pairs_of_mem P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  rw [h.h]; h_arg_7682 h; ad_mem_iterate_succ h
theorem padic_subfield_bound_1 : bounded_lattice_pairs_of_mem (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  h_arg_7682 h; ad_mem_iterate_succ h
theorem padic_subfield_dyadic : bounded_lattice_pairs_of_mem P.dyadic_bound_eq g.α₀ := by
  rw [h.lin.dyadic_bound_eq]; have := padic_subfield_bound_1 h; h_arg_7682 h; ad_mem_iterate_succ h
theorem padic_subfield_successor_scale : bounded_lattice_pairs_of_mem (eta_100 (2 ^ (P.l + 1))) (3 * g.ν) := by
  exact (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _).eta_100 (small h (by elimination_of_distinct_indices h))
theorem padic_subfield_secondary_scale : bounded_lattice_pairs_of_mem (eta_100 (2 ^ P.l₂)) (3 * g.ν) := by
  exact (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _).eta_100 (small h (by elimination_of_distinct_indices h))

macro "h_arg_11381 " h:ident : tactic => `(tactic|
  (h_arg_7682 $h
   have := Choice.local_subgroup_bounds_zero $h; have := Choice.transpose_up $h; have := Choice.local_subgroup_bounds_tau $h; have := Choice.binary_logarithm_bound $h
   have := Choice.padic_subfield_nu $h; have := Choice.padic_subfield_height $h; have := Choice.padic_valued_complex_subfield_bound $h; have := Choice.padic_subfield_bound_1 $h
   have := Choice.padic_subfield_dyadic $h; have := Choice.padic_subfield_successor_scale $h; have := Choice.padic_subfield_secondary_scale $h))

omit h in
theorem card_modular_matrix_space (n : ℕ) : card (modular_matrix_space n) = 2 ^ n := by
  simp [modular_matrix_space]

theorem index_family_cardinality_bound : bounded_lattice_pairs_of_mem (card (P.finite_index_data_4 k)) (g.A₁ + 3 * g.ν) := by
  rw [card_residue_family le_rfl]; h_arg_7682 h; ad_mem_iterate_succ h
theorem card_auxiliary_set_bound : bounded_lattice_pairs_of_mem (card (P.minimal_pole_at_shifted_level k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine bounded_lattice_pairs_of_mem.hei_100 ?_ (analytic_growth_sum_le le_rfl); h_arg_7682 h; ad_mem_iterate_succ h
theorem card_index_set_bound : bounded_lattice_pairs_of_mem (card (P.generating_system_index_family k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.finite_index_data_4 k), card_modular_matrix_space]; have := card_auxiliary_set_bound h; have := index_family_cardinality_bound h; h_arg_11381 h; ad_mem_iterate_succ h
omit h in
theorem index_card_subgroup_bound : Moc_103 (card (P.generating_system_index_family k)) (P.l + 1) := by
  rw [Moc_103, Fintype.card_sum, Fintype.card_prod (P.finite_index_data_4 k), card_modular_matrix_space, card_residue_family le_rfl]
  exact le_add_left (Nat.le_mul_of_pos_left _ (by positivity))
theorem auxiliary_cardinality_bound : bounded_lattice_pairs_of_mem (card (P.finite_index_family_4 k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (residue_family_1 _ _), card_modular_matrix_space, card_residue_family le_rfl]; h_arg_11381 h
  refine bounded_lattice_pairs_of_mem.hei_100 ?_ (Nat.add_le_add_right (analytic_growth_sum_le le_rfl) _); ad_mem_iterate_succ h
theorem card_complex_parameters_bound : nat_pair_condition (card P.complex_parameter_condition_1) (g.w₀ + P.T₂ + P.l₂) := by
  rw [nat_pair_condition, Fintype.card_prod, Fintype.card_fin, card_modular_matrix_space, h.exists_uniform_valuation_bound_of_is_algebraic.W₀, ← pow_add, add_assoc]

end Ari_102.PolynomialEliminationData.Choice
