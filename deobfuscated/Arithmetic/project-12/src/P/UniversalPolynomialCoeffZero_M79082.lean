import P.LocalSqErrorCutoffEstimate_M31250
import P.InitialTermMemWeightFiltration_M31552

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open submodule_growth_condition

namespace Place_1
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def constant_arity_term (l : L) (h : 0 < dep l) : RelationTerm dep := ⟨(l, 0), h⟩

theorem universal_polynomial_coeff_zero (l : L) (h : 0 < dep l) : (exists_universal_support_polynomial p dep K l).coeff 0 = X (constant_arity_term l h) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  exact dif_pos h

theorem valuation_translation_variable (y : L → ℤ) (l : L) (h : 0 < dep l) :
    trdeg_of_independent_coordinate_polynomials dep K (integer_witt_lift p K y) (X (constant_arity_term l h)) = (y l : Pol_101 K dep) + X (constant_arity_term l h) := by
  rw [trdeg_of_independent_coordinate_polynomials, WittCoordinateLift.map_integer_witt_lift, ev_variable]
  show ((integer_witt_lift p (Pol_101 K dep) y + exists_universal_support_polynomial p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, integer_witt_lift_coeff_zero, universal_polynomial_coeff_zero l h]

theorem eval_sub_int_mem {ι : Type} (hω : ∀ l, 0 ≤ ω l) (ψ : MvPolynomial ι ℤ →+* Pol_101 K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K ω 1 := by
  have mul : ∀ {Q : Pol_101 K dep} (R : Pol_101 K dep), Q ∈ weighted_polynomial_submodule_1 p dep K ω 1 → Q * R ∈ weighted_polynomial_submodule_1 p dep K ω 1 := fun R hQ => by
    simpa using mul_mem_weighted_submodule hQ (mem_filtration_iff_support.2 fun a _ => degree_nonneg_of_effective hω a : R ∈ weighted_polynomial_submodule_1 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact Submodule.add_mem _ hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : Pol_101 K dep) =
        (ψ F - ((eval g F : ℤ) : Pol_101 K dep)) * ψ (X l) + (ψ (X l) - (g l : Pol_101 K dep)) * ((eval g F : ℤ) : Pol_101 K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (mul _ hF) (mul _ (h l))

theorem var_pow_mem_weight_filtration {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (constant_arity_term l h) ^ p ^ m) ^ j : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := MultivariatePolynomials_1.weighted_coordinate_mem (p := p) (K := K) (ω := ω) (constant_arity_term l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * exists_monic_division_degree_bound p (constant_arity_term l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact pow_mem_weighted_polynomial_subspace (e ▸ h1) j

theorem mul_pow_mul_mem_weight_filtration_1 [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : WittCoordinateLift p L K} {Q : Pol_101 K dep} (h : trdeg_of_independent_coordinate_polynomials dep K y Q ∈ weighted_polynomial_submodule_1 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : Pol_101 K dep) : R * Q ^ a * R' ∈ weight_filtration_submodule dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine mul_mem_weight_filtration_of_left_mem hω ?_ _
  rw [weight_filtration_submodule, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact MultivariatePolynomials_1.mem_filtration_of_lt (pow_mem_weighted_submodule h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

theorem initial_term_map_int_cast {T : Finset (CompatibleLevelOperators ι κ φ s)} (hT : ∀ l, Sum.inl l ∈ T) (y : CompatibleLevelOperators ι κ φ s → ℤ)
    (F : MvPolynomial ι ℤ) :
    trdeg_of_independent_coordinate_polynomials (summand_degree ι κ φ (m + 1) s) _ (integer_witt_lift p _ y) (exists_map_of_aeval_eq_zero_iff p (m + 1) (disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) ∈ weighted_polynomial_submodule_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) 1 := by
  refine eval_sub_int_mem (MultivariatePolynomials_1.coefficient_bound_nonneg T)
    ((((trdeg_of_independent_coordinate_polynomials (summand_degree ι κ φ (m + 1) s) _ (integer_witt_lift p _ y)).comp ((exists_map_of_aeval_eq_zero_iff p (m + 1)).comp
      (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)))).toRingHom).comp (MvPolynomial.map (Int.castRingHom _))) _
    (fun l => ?_) F
  have h0 : 0 < summand_degree ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p (m + 1) ((exists_universal_support_polynomial p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff 0) =
      X (constant_arity_term _ h0) := by
    rw [universal_polynomial_coeff_zero l (Nat.succ_pos m)]
    exact rename_X _ _
  have spe_100 : ((y (.inl l) : ℤ) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) ^ p ^ m = y (.inl l) :=
    map_intCast (iterateFrobenius (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) p m) _
  show trdeg_of_independent_coordinate_polynomials (summand_degree ι κ φ (m + 1) s) _ (integer_witt_lift p _ y) (exists_map_of_aeval_eq_zero_iff p (m + 1) (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, disjoint_average_norm_dist_bounds, aeval_X, map_pow, map_pow, e2, valuation_translation_variable, Nat.add_sub_cancel, add_pow_char_pow, spe_100,
    add_sub_cancel_left]
  have := MultivariatePolynomials_1.mem_weighted_space_of_strong_bound (var_pow_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ω := coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) h0 rfl 1)
  rwa [pow_one, Nat.cast_one, one_mul, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, if_pos (hT l)] at this
end Place_1
open Place_1

theorem polynomial_elimination_bound_holds : lattice_compatibility_of_initial_term_power := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds _ z ρ u p _ N y' hu _ _ hy i f gg E A ana_102 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have symplectic_phase_eq : ∀ v l, integer_constraint_entry (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ summand_degree ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold summand_degree; split <;> omega))
  have matrix_relation_complexity_bound := (mixed_polynomial_estimate ι κ φ (m + 1) s k (fun _ => 0) u p integer_ring_criterion_of_saturation (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : CompatibleLevelOperators ι κ φ s → ℤ => initial_term_map_int_cast (p := p) (m := m) (T := valuation_test_family (ι := ι) (φ := φ) κ i)
    (fun l => by simp [valuation_test_family]) y (u i f)
  generalize exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p (m + 1) (disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at matrix_relation_complexity_bound iU ⊢
  have h0 : 0 < summand_degree ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have h_loc_13174 := fun y => valuation_translation_variable (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) y _ h0
  have h_loc_11248 := fun ω j => var_pow_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_loc_11248
  generalize (X (constant_arity_term _ h0) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) = π at h_loc_13174 h_loc_11248
  have h_loc_3936 : π ∈ weight_filtration_1 p _ _ 1 k := by
    have := MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (h_loc_11248 1 1)
    rw [pow_one] at this
    exact wef_100 (by simpa using hk) this
  refine mem_weighted_polynomial_submodule_iff.1 ?_
  have log_104 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [weighted_submodule_sup, log_104, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_le_5530 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_loc_22810 : π ^ j * (U - π) ^ (E - j) * A ∈ uniform_projective_property p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
    MultivariatePolynomials_1.mem_weight_filtration_of_lt_1 (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_loc_3936 j) (pow_mem_weight_filtration_4 (Submodule.sub_mem _ matrix_relation_complexity_bound h_loc_3936) _)) hA) (by
      rw [Nat.cast_sub h_le_5530]
      linarith)
  by_cases hj' : (gg + period_point_functional k s) * N < j
  · refine Submodule.mem_sup_right (mem_weighted_polynomial_submodule_iff.2 ⟨h_loc_22810, h1f p _ _ _ _ _ _ (fun l _ => symplectic_phase_eq (.inl ()) l) subset_rfl ?_⟩)
    have e : integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_constraint_entry (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, zero_lift_eq_weighted_space, mul_assoc]
    refine MultivariatePolynomials_1.weighted_polynomial_space_mul (MultivariatePolynomials_1.coefficient_bound_nonneg _)
      (MultivariatePolynomials_1.mem_filtration_of_lt (MultivariatePolynomials_1.mem_weighted_space_of_strong_bound (h_loc_11248 _ j)) ?_) _
    rwa [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : CompatibleLevelOperators ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ weight_filtration_submodule (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y)
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (2 * period_point_functional k s * N) := fun y e => by
      have h1 := MultivariatePolynomials_1.mem_weighted_space_of_strong_bound (h_loc_11248 (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, if_pos (by simp [valuation_test_family])] at h1
      refine mul_pow_mul_mem_weight_filtration_1 (MultivariatePolynomials_1.coefficient_bound_nonneg _) ?_ ?_ _ _
      · rw [map_sub, h_loc_13174, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub h_le_5530]
        linarith
    have eq_zero_of_grid_vanishing : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ weighted_polynomial_submodule_of_lattice_pairs p (summand_degree ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (valuation_test_family κ i) (2 * period_point_functional k s))) := fun g =>
      mem_weighted_polynomial_submodule_iff.2 ⟨h_loc_22810, h1f p _ _ _ _ _ _ (fun l _ => symplectic_phase_eq (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [integer_constraint_entry]))⟩
    refine Submodule.mem_sup_left (mem_weighted_submodule_fold (eq_zero_of_grid_vanishing _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact eq_zero_of_grid_vanishing g

end w_arith.ConstantTuple_1
