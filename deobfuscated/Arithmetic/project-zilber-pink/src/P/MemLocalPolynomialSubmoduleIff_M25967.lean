import P.WittMonomialEvaluationCondition_M04705
import P.UniversalPolynomialCoeffZero_M79082

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.DifferentialHypotheses ConstantTuple_1.Place_1 ConstantTuple_1.submodule_growth_condition
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section differential_membership_iff
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → witt_vector_ring p}

variable (p dep N y) in
private def lattice_pair_polynomial_space (w : Ari_102.Pri_101.BoundedLatticePairs (SevenIndexConstraint L V)) : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) :=
  (dual_lattice_submodule_1 p dep N y w).map (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype

private theorem mem_local_polynomial_submodule_iff {w : Ari_102.Pri_101.BoundedLatticePairs (SevenIndexConstraint L V)} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep} :
    Q ∈ lattice_pair_polynomial_space p dep N y w ↔ lattice_polynomial_condition p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem submodule_inf_eq_sup_1 (w w' : Ari_102.Pri_101.BoundedLatticePairs (SevenIndexConstraint L V)) :
    lattice_pair_polynomial_space p dep N y (w ⊓ w') = lattice_pair_polynomial_space p dep N y w ⊔ lattice_pair_polynomial_space p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem mem_polynomial_space_of_mem {w : Ari_102.Pri_101.BoundedLatticePairs (SevenIndexConstraint L V)} {l : List (Ari_102.Pri_101.BoundedLatticePairs (SevenIndexConstraint L V))}
    {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep} (h : Q ∈ lattice_pair_polynomial_space p dep N y w) (hl : ∀ x ∈ l, Q ∈ lattice_pair_polynomial_space p dep N y x) :
    Q ∈ lattice_pair_polynomial_space p dep N y (.fold_lattice_pairs w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_local_polynomial_submodule_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_local_polynomial_submodule_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_local_polynomial_submodule_iff.2 ⟨h1, h2, h3⟩

private theorem mem_lattice_pair_space {v : V} {T : Finset L} {θ : ℝ} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep}
    (h : Q ∈ uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) (hQ : Q ∈ weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (y v) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N)) :
    Q ∈ lattice_pair_polynomial_space p dep N y (.atom (.t v T θ)) :=
  mem_local_polynomial_submodule_iff.2 ⟨h, hQ⟩
end differential_membership_iff

private theorem translate_coordinate_variable {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime] (y : WittCoordinateLift p L (PrimeLocalAnalysis.padic_matrix_set_transform p)) (l : L)
    (h : 0 < dep l) : trdeg_of_independent_coordinate_polynomials dep (PrimeLocalAnalysis.padic_matrix_set_transform p) y (X (constant_arity_term l h)) = C ((y l).coeff 0) + X (constant_arity_term l h) := by
  rw [trdeg_of_independent_coordinate_polynomials, ev, aeval_X]
  show ((WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) y + exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) : WittCoordinateLift p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, universal_polynomial_coeff_zero l h]
  rfl

private theorem frobenius_fixed_coeff_zero_pow {p : ℕ} [Fact p.Prime] {w : witt_vector_ring p} (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem polynomial_zero_of_size_bounds [Pol_100] : polynomial_zero_condition := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A ana_102 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < summand_degree ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < summand_degree ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have log_104 : exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p (m + 1) (disjoint_average_norm_dist_bounds p _ _ (X (pl i))) = X (constant_arity_term _ hm0) ^ p ^ m := by
    rw [disjoint_average_norm_dist_bounds, aeval_X, map_pow, universal_polynomial_coeff_zero (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [log_104]
  have matrix_relation_complexity_bound := fun ω j => var_pow_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ω := ω) hm0 rfl j
  have h_loc_11248 := fun ω j => var_pow_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_loc_11248
  have h_loc_3936 : (X (constant_arity_term _ h0) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) ∈ weight_filtration_1 p _ _ 1 k := by
    have := MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (h_loc_11248 1 1)
    rw [pow_one] at this
    exact wef_100 (by simpa using hk) this
  have h_loc_5994 : (X (constant_arity_term _ hm0) ^ p ^ m : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) ∈ weight_filtration_1 p _ _ 1 k := by
    have := MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (matrix_relation_complexity_bound 1 1)
    rw [pow_one] at this
    exact wef_100 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (derivation_pairing ι (m + 1) s k + 1), trdeg_of_independent_coordinate_polynomials (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (constant_arity_term _ hm0) ^ p ^ m - X (constant_arity_term _ h0)) ∈ weighted_polynomial_submodule_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) 1 := fun g => by
    have weighted_irreducibility_bounds : witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : witt_vector_ring p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have pri_110 : witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : witt_vector_ring p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : witt_vector_ring p) = ((g (pl i) : ℕ) : witt_vector_ring p) := map_natCast _ _
    rw [map_sub, map_pow, translate_coordinate_variable, translate_coordinate_variable, weighted_irreducibility_bounds, pri_110, add_pow_char_pow, ← map_pow, frobenius_fixed_coeff_zero_pow hw,
      add_sub_add_left_eq_sub]
    have h1 := MultivariatePolynomials_1.mem_weighted_space_of_strong_bound (matrix_relation_complexity_bound (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) 1)
    have h2 := MultivariatePolynomials_1.mem_weighted_space_of_strong_bound (h_loc_11248 (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, ite_eq_left (by simp [valuation_test_family])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have frame_residual : witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (constant_arity_term _ hm0) ^ p ^ m : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) = U at h_loc_5994 iU ⊢
  generalize (X (constant_arity_term _ h0) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) = π at h_loc_11248 h_loc_3936 iU ⊢
  refine mem_local_polynomial_submodule_iff.1 ?_
  have log_104 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submodule_inf_eq_sup_1, log_104, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_le_5530 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_loc_22810 : π ^ j * (U - π) ^ (E - j) * A ∈ uniform_projective_property p (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
    MultivariatePolynomials_1.mem_weight_filtration_of_lt_1 (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_loc_3936 j) (pow_mem_weight_filtration_4 (Submodule.sub_mem _ h_loc_5994 h_loc_3936) _)) hA) (by
      rw [Nat.cast_sub h_le_5530]
      linarith)
  by_cases hj' : (gg + period_point_functional k s) * N < j
  · refine Submodule.mem_sup_right (mem_lattice_pair_space h_loc_22810 ?_)
    rw [frame_residual, zero_lift_eq_weighted_space, mul_assoc]
    refine MultivariatePolynomials_1.weighted_polynomial_space_mul (MultivariatePolynomials_1.coefficient_bound_nonneg _)
      (MultivariatePolynomials_1.mem_filtration_of_lt (MultivariatePolynomials_1.mem_weighted_space_of_strong_bound (h_loc_11248 _ j)) ?_) _
    rwa [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have eq_zero_of_grid_vanishing : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ lattice_pair_polynomial_space p _ N (witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (valuation_test_family κ i) (2 * period_point_functional k s))) := fun g =>
      mem_lattice_pair_space h_loc_22810 (mul_pow_mul_mem_weight_filtration_1 (MultivariatePolynomials_1.coefficient_bound_nonneg _) (iU g) (by
        rw [Nat.cast_sub h_le_5530]
        linarith) _ _)
    refine Submodule.mem_sup_left (mem_polynomial_space_of_mem (eq_zero_of_grid_vanishing _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact eq_zero_of_grid_vanishing _

end w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
