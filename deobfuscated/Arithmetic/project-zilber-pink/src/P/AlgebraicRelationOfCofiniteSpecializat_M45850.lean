module
public import P.AtomConstraintEqInf_M36679
public import P.ExistsNonzeroHomogeneousAuxiliary_M29992
public import P.ExistsPolynomialSpecialization_M91836

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101
open MvPolynomial PolynomialElimination_2
open scoped NNReal

def algebraic_relation_of_cofinite_specializations (m r₀ B l s κ : ℕ) (residue_mass theta_sign_exponent : ℝ≥0) (t : ℝ) : subgroup_set_condition where
  n := m + 1
  r₀ := r₀
  B := B
  θ := t / (20 * (m + 1))
  g e := t * ((e - 1) * l - (s + 2) * e)
  residue_mass := residue_mass
  theta_sign_exponent := theta_sign_exponent
  γ₁ := t * ((residue_mass + theta_sign_exponent) * (l + s) + 1)
  g₂ := t * (2 * κ + 4 - 1 / 2)
  γ₂ := t * (3 / 5 * (3 * κ + 5))
  normalized_coordinate_ratio := (t / (20 * (m + 1)) / 2) ^ Fintype.card (PolynomialElimination_2.RelationTerm (seven_component_weight (m + 1)))

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {N : ℝ}

theorem congruence_pairing_eq_zero {x y : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift (ZMod (p ^ (m + 1)))))}
    (h : x.eval (constraint_submodule_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) N) ≤ y.eval (constraint_submodule_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) N)) : prime_residue_parameter p (m + 1) N x y = 0 := by
  rw [prime_residue_parameter, subspace_distance_eq_zero_of_le h, zero_div]

theorem witt_lift_of_coordinate_congruence {K : Type} [Field K] [CharP K p] {d B : ℕ} {Ξ : (Fin d → ℤ) → WittCoordinateLift ℤ} {T : Finset (Fin 7)} {θ θ' : ℝ}
    {y : WittCoordinateLift (ZMod (p ^ (m + 1)))} {z : Fin d → ℤ} (hy : ∀ l, y l = (Ξ z l : ZMod (p ^ (m + 1))))
    (h : ∀ Q ∈ weight_filtration_1 p (seven_component_weight (m + 1)) K 1 N, (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      Q ∈ weight_filtration_submodule _ K (integer_witt_lift p K (Ξ ω)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N)) → Q ∈ weight_filtration_submodule _ K (integer_witt_lift p K (Ξ z)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ' * N)) :
    (BoundedLatticePairs.atom (SevenIndexConstraint.t y T θ')).eval (constraint_submodule_1 p K (m + 1) N) ≤
      (up _ (BoundedLatticePairs.fold_lattice_pairs (.atom (.t (Ξ 0) T θ)) ((eq_zero_of_grid_vanishing d B).map fun ω => .atom (.t (Ξ ω) T θ)))).eval
        (constraint_submodule_1 p K (m + 1) N) := by
  rw [eval_lift_eq, dehomogenization_bound_antitone]
  intro Q hQ
  have hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ weight_filtration_submodule _ K (integer_witt_lift p K (Ξ ω)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N) ⊓ uniform_projective_property p _ K N := by
    intro ω hb
    have := (fold_constraint_mem_iff.1 hQ).2 _ (List.mem_map.2 ⟨ω, mem_grid_of_bounds hb, rfl⟩)
    rwa [BoundedLatticePairs.eval_atom_1, constraint_submodule_2, polynomial_submodule_eq_inf] at this
  have hO := (hω 0 fun _ => ⟨le_rfl, Int.natCast_nonneg B⟩).2
  rw [BoundedLatticePairs.eval_atom_1, constraint_submodule_1, polynomial_submodule_eq_inf, seven_component_filtration_eq fun l _ => hy l]
  exact ⟨h Q (projective_weight_le_filtration hO) fun ω hb => (hω ω hb).1, hO⟩

theorem not_dvd_of_is_unit_mod_prime_pow {z : ℤ} (h : IsUnit (z : ZMod (p ^ (m + 1)))) : ¬ (p : ℤ) ∣ z := by
  intro hz
  have h1 := h.map (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p))
  rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 hz] at h1
  exact not_isUnit_zero h1

theorem exists_auxiliary_parameters {l κ δ T₁ : ℕ} {T : ℝ} (pol_110 : 1 ≤ T₁) (hδ : δ ≤ κ) (hT : T₁ * (l + 1) + 20 ≤ T) :
    20 ≤ T ∧ ∃ k G G' : ℕ, (k : ℝ) * T₁ ≤ T ∧ (T - k * T₁) * l ≤ T ∧ δ * k ≤ G' ∧ δ * k + G ≤ 2 * G' ∧
      (2 * κ + 4) * T ≤ G ∧ 2 * (G' : ℝ) ≤ (3 * κ + 4) * T + 3 := by
  have h1 : (1 : ℝ) ≤ T₁ := by exact_mod_cast pol_110
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h_loc_10344 : (δ : ℝ) ≤ κ := by exact_mod_cast hδ
  have h_loc_19907 : 20 ≤ T := by nlinarith
  have hq : 0 ≤ T / T₁ := div_nonneg (by linarith) (by linarith)
  set k := ⌊T / T₁⌋₊
  set G := ⌈(2 * κ + 4) * T⌉₊
  have val_151 : (k : ℝ) * T₁ ≤ T := (le_div_iff₀ (by linarith)).1 (Nat.floor_le hq)
  have valuation_condition_of_analytic_hypotheses : T < (k + 1) * T₁ := (div_lt_iff₀ (by linarith)).1 (Nat.lt_floor_add_one _)
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_mem_1543 : (k : ℝ) ≤ T := by nlinarith
  have continuous_matrix_eq : (2 * κ + 4) * T ≤ G := Nat.le_ceil _
  have differential_eq : (G : ℝ) < (2 * κ + 4) * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdk : (δ : ℝ) * k ≤ κ * T := mul_le_mul h_loc_10344 h_mem_1543 matrix_comparison_of_local_data (Nat.cast_nonneg κ)
  have h_le_5510 : δ * k ≤ G := by
    have : ((δ * k : ℕ) : ℝ) ≤ G := by push_cast; nlinarith
    exact_mod_cast this
  refine ⟨h_loc_19907, k, G, (δ * k + G + 1) / 2, val_151, ?_, by omega, by omega, continuous_matrix_eq, ?_⟩
  · have : (T - k * T₁) * l ≤ T₁ * l := mul_le_mul_of_nonneg_right (by linarith) hl
    nlinarith
  · have h2 : 2 * ((δ * k + G + 1) / 2) ≤ δ * k + G + 1 := Nat.mul_div_le _ _
    have h3 : ((2 * ((δ * k + G + 1) / 2) : ℕ) : ℝ) ≤ ((δ * k + G + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    nlinarith

theorem auxiliary_degree_estimate_1 {r₀ B₀ l s κ : ℕ} {residue_mass theta_sign_exponent : ℝ≥0} {t : ℝ} (ha : residue_mass ≤ 3 / 5) (hb : theta_sign_exponent ≤ 3 / 5) (ht : 0 < t)
    (hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = 1)
    (hN : (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20 ≤ t * N) (hN' : (Fintype.card (PolynomialElimination_2.RelationTerm (seven_component_weight (m + 1))) : ℝ) ≤ N)
    {h : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)} {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (hc : disjoint_average_norm_dist_bounds p _ _ h ∈ perturbed_joint_filtration p (PrimeLocalAnalysis.padic_matrix_set_transform p) m (r₀ ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (x y : ZMod (p ^ (m + 1))) (hy : IsUnit y) (hxy : IsUnit (x + y)) :
    (algebraic_relation_of_cofinite_specializations m r₀ B₀ l (s + 1) κ residue_mass theta_sign_exponent t).normalized_coordinate_ratio ≤ prime_residue_parameter p (m + 1) N
      (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ (algebraic_relation_of_cofinite_specializations m r₀ B₀ l (s + 1) κ residue_mass theta_sign_exponent t).θ))
      (up _ (algebraic_relation_of_cofinite_specializations m r₀ B₀ l (s + 1) κ residue_mass theta_sign_exponent t).k₂) := by
  set c := algebraic_relation_of_cofinite_specializations m r₀ B₀ l (s + 1) κ residue_mass theta_sign_exponent t
  obtain ⟨hu, k, G, G', val_151, valuation_condition_of_analytic_hypotheses, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference, hG, hG'⟩ :=
    exists_auxiliary_parameters (T₁ := 8 * (m + 1) ^ 2) (Nat.one_le_iff_ne_zero.2 (by positivity)) hδ hN
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have lie_103 : 0 < N := by nlinarith
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have hw : 0 < c.θ * N := mul_pos hθ lie_103
  have h_le_4186 : 20 * ((m + 1) * (c.θ * N)) = t * N := by
    show 20 * ((m + 1) * (t / (20 * (m + 1)) * N)) = t * N
    field_simp
  have hw1 : c.θ * N ≤ (m + 1) * (c.θ * N) := by nlinarith
  have hKN : t * N * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = N := by
    rw [mul_comm t N, mul_assoc, hK, mul_one]
  have h_loc_24255 : disjoint_average_norm_dist_bounds p _ _ (h ^ k) ∈ perturbed_joint_filtration p (PrimeLocalAnalysis.padic_matrix_set_transform p) m (r₀ ^ 2) l (t * N) (s + 1) (δ * k : ℕ) := by
    have := pow_mem_perturbed_filtration hc k
    rw [← map_pow] at this
    refine perturbed_filtration_mono (joint_weight_filtration_step hl (Nat.cast_nonneg s) (by positivity) val_151 valuation_condition_of_analytic_hypotheses) (le_of_eq (by push_cast; ring)) this
  have key : ∀ Q ∈ weight_filtration p (seven_component_weight (m + 1)) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (c.θ * N),
      assemble_coefficient_data p _ m G' * Q ∈ homogeneous_dehomogenization_bound p _ _ N (c.k₂.eval (constraint_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) m N)) := fun Q hQ =>
    perturbed_filtration_estimate c (pow_ne_zero k h0) (hh.pow k) exists_normalized_moment_derivative has_deriv_at_linear_mul_difference h_loc_24255 hw.le ha hb (by positivity)
      (fun e he _ => by
        have lie_bracket_eq_zero_of_ne : (1 : ℝ) ≤ e := by exact_mod_cast he
        have h2 : (m + 1) * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := le_mul_of_one_le_left (by positivity) lie_bracket_eq_zero_of_ne
        have h3 : e * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := mul_le_mul_of_nonneg_left hw1 (by positivity)
        show (t * ((e - 1) * l - ((s + 1 : ℕ) + 2) * e) + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤ _
        push_cast
        nlinarith)
      (by
        show (residue_mass + theta_sign_exponent : ℝ) * (t * N * (l + (s + 1))) + 4 * (c.θ * N) < t * ((residue_mass + theta_sign_exponent) * (l + (s + 1 : ℕ)) + 1) * N
        push_cast
        nlinarith)
      (by
        simp only [show c.r₀ = r₀ from rfl]
        push_cast at hKN ⊢
        nlinarith)
      (by
        show (t * (2 * κ + 4 - 1 / 2) + 2 * c.θ) * N + 3 * (c.θ * N) < G
        nlinarith)
      (by
        show 3 / 5 * (2 * (G' : ℝ)) + c.θ * N ≤ t * (3 / 5 * (3 * κ + 5)) * N
        nlinarith) hQ
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hF : ev _ _ (exists_bounded_int_eval_ne_zero p (PrimeLocalAnalysis.padic_matrix_set_transform p) ![x, y, x, y, 0, 0, 0]) (assemble_coefficient_data p _ m G') ≠ 0 :=
    eval_witt_lift_ne_zero G' (not_dvd_of_is_unit_mod_prime_pow (m := m) (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_zero] using hy)) (not_dvd_of_is_unit_mod_prime_pow (m := m) (by simpa only [Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hxy))
  have hpos : (0 : ℝ) < Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p (seven_component_weight (m + 1)) (PrimeLocalAnalysis.padic_matrix_set_transform p) N) := by
    have hfin : {a : Mat_100 (seven_component_weight (m + 1)) | finrank_adjoin_le_card_of_galois_labels p 1 a < N}.Finite :=
      (finite_bounded_adjoint_span (p := p) (dep := seven_component_weight (m + 1)) N).subset fun a (h : finrank_adjoin_le_card_of_galois_labels p 1 a < N) => le_of_lt h
    have h0 : (0 : Mat_100 (seven_component_weight (m + 1))) ∈ {a : Mat_100 (seven_component_weight (m + 1)) | finrank_adjoin_le_card_of_galois_labels p 1 a < N} := by
      show Finsupp.weight _ 0 < N
      rw [map_zero]
      exact lie_103
    rw [Subspace.dual_finrank_eq, finrank_weight_filtration_eq_card]
    exact Nat.cast_pos.2 ((Set.ncard_pos hfin).2 ⟨0, h0⟩)
  have hr := finrank_le_of_mul_mem hF key
  rw [prime_residue_parameter, eval_lift_eq, BoundedLatticePairs.eval_atom_1, le_div_iff₀ hpos]
  exact (volume_lower_bound_of_card_le hθ lie_103 hN').trans hr

theorem hypersurface_bound_of_jacobian : prime_residue_condition_12 prime_residue_parameter := by
  obtain ⟨s₀, hs₀⟩ := exists_nonzero_homogeneous_auxiliary
  refine ⟨2 * s₀ + 3, fun r₀ L residue_mass theta_sign_exponent _ ha _ hb => ?_⟩
  have ha' : (residue_mass : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (theta_sign_exponent : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hs : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg s₀
  obtain ⟨m, κ, h_loc_16015⟩ := hs₀ ⌈L⌉₊
  have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set l := ⌈L⌉₊
  have hden : (0 : ℝ) < 2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6 := by positivity
  set t : ℝ := 1 / (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6)
  have ht : 0 < t := one_div_pos.2 hden
  have hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6) = 1 := one_div_mul_cancel hden.ne'
  set M := ⌈20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t⌉₊
  obtain ⟨B₁, hB₁⟩ := linear_combination_of_unit_det 3 (m + 1) M
  obtain ⟨B₂, hB₂⟩ := linear_combination_of_unit_det 2 (m + 1) M
  set c := algebraic_relation_of_cofinite_specializations m r₀ (max B₁ B₂) l (s₀ + 1) κ residue_mass theta_sign_exponent t
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have h_loc_4760 : ((r₀ ^ 2 + 1 : ℕ) : ℝ) ≤ M * c.θ := by
    push_cast
    have hM : 20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t ≤ (M : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ ht] at hM
    show _ ≤ (M : ℝ) * (t / (20 * (m + 1)))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    push_cast at hM
    linarith
  set SiegelGeometryCoreHypotheses : ℝ := (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20
  refine ⟨c, t, l, SiegelGeometryCoreHypotheses / t + Fintype.card (PolynomialElimination_2.RelationTerm (seven_component_weight (m + 1))), (max B₁ B₂ + r₀ ^ 2 + κ + 1 : ℕ),
    rfl, rfl, rfl, Nat.succ_pos m, ht, Nat.le_ceil L, hθ, by show 0 < (c.θ / 2) ^ _; positivity, fun e he _ => ?_,
    by show 0 ≤ t * _; positivity, ?_, by show 0 ≤ t * _; positivity, ?_, fun p _ N hp hN _ => ?_⟩
  · have lie_bracket_eq_zero_of_ne : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    show t * ((e - 1) * l - (2 * s₀ + 3) * e) ≤ t * ((e - 1) * l - ((s₀ + 1 : ℕ) + 2) * e)
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * ((residue_mass + theta_sign_exponent) * (l + (s₀ + 1 : ℕ)) + 1) ≤ t * ((residue_mass + theta_sign_exponent) * l + (2 * s₀ + 3))
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * (3 / 5 * (3 * κ + 5)) < t * (2 * κ + 4 - 1 / 2)
    exact mul_lt_mul_of_pos_left (by linarith) ht
  have hp' : max B₁ B₂ + r₀ ^ 2 + κ + 1 ≤ p := by exact_mod_cast hp
  have h_le_6741 : 0 < SiegelGeometryCoreHypotheses := by positivity
  have hN' : (Fintype.card (PolynomialElimination_2.RelationTerm (seven_component_weight (m + 1))) : ℝ) ≤ N := by
    have := div_pos h_le_6741 ht
    linarith
  have lie_103 : 0 < N := by
    have := div_pos h_le_6741 ht
    have := (Nat.cast_nonneg (Fintype.card (PolynomialElimination_2.RelationTerm (seven_component_weight (m + 1)))) : (0 : ℝ) ≤ _)
    linarith
  have h_loc_18819 : SiegelGeometryCoreHypotheses ≤ t * N := by
    have : SiegelGeometryCoreHypotheses / t ≤ N := by linarith
    rw [div_le_iff₀ ht] at this
    linarith
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h_le_4186 : 0 < c.θ * N := mul_pos hθ lie_103
  have com_102 : ∀ {d : ℕ} (z : Fin d → ZMod (p ^ (m + 1))), (fun i => (((z i).val : ℤ) : ZMod (p ^ (m + 1)))) = z :=
    fun z => funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun z z' T T' θ' hT hz _ => congruence_pairing_eq_zero ?_, fun z z' T T' θ' hT hz _ => congruence_pairing_eq_zero ?_,
    fun q hq z => congruence_pairing_eq_zero ?_, fun v z => congruence_pairing_eq_zero ?_, fun x y hy hxy => ?_⟩
  · exact constraint_submodule_le hT hz
  · exact constraint_submodule_le_sup hT hz
  · have he : q.2 ≤ r₀ ^ 2 := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2).2
    rw [subgroup_set_condition.a]
    refine witt_lift_of_coordinate_congruence (Ξ := sig q.1 q.2) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => sig q.1 q.2 w l) (com_102 z)).symm.trans (sig_int_cast _ _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 3 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₁) → Q ∈ weight_filtration_submodule _ _
        (integer_witt_lift p _ fun l => eval ω (sig q.1 q.2 X l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero tendsto_of_flat_valuation_transfer) (4 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [eval_sig_variables, show 4 * c.θ * N + c.θ * N = 5 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_left B₁ B₂)⟩
    have := hB₁ p (by omega) _ (Fin 7) (seven_component_weight (m + 1)) (fun l => sig q.1 q.2 X l) (r₀ ^ 2 + 1) tendsto_of_flat_valuation_transfer N (c.θ * N)
      (4 * c.θ * N) Q (seven_component_weight_bound m) (fun l => (total_degree_sig_le _ _ l).trans (by omega)) h_le_4186
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_loc_4760 lie_103.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [eval_sig_variables] at this
  · rw [subgroup_set_condition.d]
    refine witt_lift_of_coordinate_congruence (Ξ := pair_coordinate_lift v) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => pair_coordinate_lift v w l) (com_102 z)).symm.trans (pair_coordinate_int_cast _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 2 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₂) → Q ∈ weight_filtration_submodule _ _
        (integer_witt_lift p _ fun l => eval ω (pair_coordinate_lift v X l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) (2 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [eval_pair_coordinate_lift, show 2 * c.θ * N + c.θ * N = 3 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_right B₁ B₂)⟩
    have := hB₂ p (by omega) _ (Fin 7) (seven_component_weight (m + 1)) (fun l => pair_coordinate_lift v X l) 1 Finset.univ N (c.θ * N)
      (2 * c.θ * N) Q (seven_component_weight_bound m) (total_degree_pair_coordinate_le v) h_le_4186
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((by simp : ((1 : ℕ) : ℝ) ≤ ((r₀ ^ 2 + 1 : ℕ) : ℝ)).trans h_loc_4760) lie_103.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [eval_pair_coordinate_lift] at this
  · obtain ⟨h, δ, h0, hh, hδ, hc⟩ := h_loc_16015 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (r₀ ^ 2) (by omega) (by omega)
    exact auxiliary_degree_estimate_1 ha hb ht hK h_loc_18819 hN' h0 hh hδ hc x y hy hxy

end Ari_102.Pri_101
