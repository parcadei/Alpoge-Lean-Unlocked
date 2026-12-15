import P.CoordinatePairWeight_M72494
import P.WeightedProductBound_M11445

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.PrimeResidues_2

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

private theorem torus_unit_smul_eq_self {n : Sig_100 Ω} {y : Ω.F} (h : n.weighted_witt_matrix_condition y) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) : unit_action_hom (n.tor p D t) • y = y :=
  uni_112 fun a => Sig_100.sta_104 (h a) _

theorem weight_condition_map_of_integral_eigenvalues {M : Fin_101.{0} (padic_matrix_set_transform p)} {φ : Ω.toint_102.Hom M.toint_102} (h : Fin_101.is_measure_preserving φ) (D : ℕ) (x : witt_vector_ring p) (y : Ω.F) :
    induced_element_map h (unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D x) • y) = unit_action_hom (lie_weight_condition_of_integral_eigenvalues (fun z => (X.energy_gap_le_perturbed_norm_sq z).map h) D x) • induced_element_map h y := by
  rw [induced_map_units_smul]
  congr 2
  rw [lie_weight_condition_of_integral_eigenvalues, lie_weight_condition_of_integral_eigenvalues, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => map_residue_unit X.energy_gap_le_perturbed_norm_sq D h _ _)

private theorem teichmuller_neg_one_1 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : padic_matrix_set_transform p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : padic_matrix_set_transform p) * WittVector.teichmuller p (-1 : padic_matrix_set_transform p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : padic_matrix_set_transform p) - 1) * (WittVector.teichmuller p (-1 : padic_matrix_set_transform p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : witt_vector_ring p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : padic_matrix_set_transform p) = 0 := by linear_combination -c
    have neg_eq_of_pairing_le_neg_two : ((2 : ℕ) : padic_matrix_set_transform p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (padic_matrix_set_transform p) p] at neg_eq_of_pairing_le_neg_two
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 neg_eq_of_pairing_le_neg_two)
  · exact eq_neg_of_add_eq_zero_left h

theorem teichmuller_neg (hp : p ≠ 2) (t : padic_matrix_set_transform p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, teichmuller_neg_one_1 hp, neg_one_mul]

theorem padic_level_add_pow_prime_pow (D k : ℕ) (t : padic_matrix_set_transform p) : pam_100 (D + k) t ^ p ^ k = pam_100 D t := by
  apply (iterateFrobeniusEquiv (padic_matrix_set_transform p) p D).injective
  rw [pam_100, pam_100, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply, iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem padic_level_pow_prime_pow (D : ℕ) (t : padic_matrix_set_transform p) : pam_100 D t ^ p ^ D = t := by
  rw [pam_100, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem residue_unit_level_compatibility (D : ℕ) (t : padic_matrix_set_transform p) :
    lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (WittVector.teichmuller p (pam_100 (D + m) t)) = residue_unit X.energy_gap_le_perturbed_norm_sq D 1 (pam_100 D t) := by
  rw [lie_weight_condition_of_integral_eigenvalues, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel, Nat.sub_zero,
      padic_level_add_pow_prime_pow]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), residue_unit_zero]

theorem residue_unit_smul_zeta (D : ℕ) (τ : padic_matrix_set_transform p) :
    X.exists_uniform_valuation_bound_of_is_algebraic D [((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1), -τ)] =
      unit_action_hom (residue_unit X.energy_gap_le_perturbed_norm_sq D 1 τ) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) := by
  rw [EquivariantPrimeFamily.unit_action_inverse_product, one_mul, EquivariantPrimeFamily.exists_uniform_valuation_bound_of_is_algebraic, EquivariantPrimeFamily.exists_simultaneous_valuation_decomposition]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem phase_action_on_generators (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    X.exists_uniform_valuation_bound_of_is_algebraic D [(lie_preservation_equations 1, (t : padic_matrix_set_transform p))] = unit_action_hom ((X.padic_value_prime_zpow 0).tor p D t)⁻¹ • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + lie_preservation_equations 1)) := by
  have hk : (X.padic_value_prime_zpow 0).weighted_witt_matrix_condition (X.padic_value_prime_zpow 0).up := (X.weighted_matrix_conditions _ _).1
  rw [EquivariantPrimeFamily.exists_uniform_valuation_bound_of_is_algebraic, EquivariantPrimeFamily.exists_simultaneous_valuation_decomposition]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [EquivariantPrimeFamily.recursive_weight_bound, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.padic_value_prime_zpow_up, torus_unit_smul_eq_self hk, X.padic_value_prime_zpow_up, X.smul_zeta_eq _ (.inl (Submodule.fg_span_singleton _)), linearized_chart_equivariant, transvection_apply_1]
  congr 3
  simp

private theorem prime_pow_dvd_val_sub {k : ℕ} {x y z : ZMod (p ^ k)} (h : x - y - z = 0) :
    (p : witt_vector_ring p) ^ k ∣ (x.val : witt_vector_ring p) - y.val - z.val := by
  have hz : (((x.val : ℤ) - y.val - z.val : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    simpa only [ZMod.natCast_val, ZMod.cast_id', id] using h
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).1 hz
  refine ⟨(c : witt_vector_ring p), ?_⟩
  have e := congrArg (Int.cast : ℤ → witt_vector_ring p) hc
  push_cast at e
  exact e

theorem assemble_single_padic_term (hp : p ≠ 2) (t : padic_matrix_set_transform p) :
    (assemble_padic_terms [((2⁻¹ : ZMod (p ^ (m + 1))) • (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), t), (-((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1), -t)]).SubmodulePreorder
      (m + 1) (assemble_padic_terms [((lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have eventually_distance_bound_of_rationality : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 eventually_distance_bound_of_rationality).isUnit
  intro l
  simp only [assemble_padic_terms, assemble_polynomial_family, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
    teichmuller_neg hp, neg_mul]
  have d := prime_pow_dvd_val_sub (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1) : weighted_polynomial_submodule_of_lattice_pairs p m) l) (z := (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem chart_inf_eq_bot_of_separating_coordinate {u v : weighted_polynomial_submodule_of_lattice_pairs p m} {i : ℕ} (hu : u i = 1) (wed_100 : v i = 0) : map_aeval_eq_zero_of_ker_le u ⊓ map_aeval_eq_zero_of_ker_le v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, wed_100, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]

private theorem chart_map_add {u v : weighted_polynomial_submodule_of_lattice_pairs p m} {i : ℕ} (hu : u i = 1) (wed_100 : v i = 0) :
    X.ζ (map_aeval_eq_zero_of_ker_le u ⊔ map_aeval_eq_zero_of_ker_le v) = X.ζ (map_aeval_eq_zero_of_ker_le u) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le v) := by
  rw [X.exists_bihomogeneous_coordinates.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    chart_inf_eq_bot_of_separating_coordinate hu wed_100, X.exists_bihomogeneous_coordinates.bot, box_zero_eq_top]

theorem bounded_lattice_coordinates {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    PrimeResidueMatrices.projective_residue_value X a b s = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a + s • lie_preservation_equations b)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations b)) := by
  rw [PrimeResidueMatrices.projective_residue_value, normalized_coordinate_ratio, pow_zero, one_smul, zero_add, pow_one, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact chart_map_add X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem projective_residue_value_decomposition {a b : ℕ} (h : a ≠ b) : PrimeResidueMatrices.weighted_product_bound X a b ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
    PrimeResidueMatrices.projective_residue_value X a b 0 ⊞₂ (PrimeResidueMatrices.matrix_entries_linear X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_map_basis_pair (p := p) (m := m) h
  have fib := X.exists_bihomogeneous_coordinates.residue_condition_1 g 0
  rw [PrimeResidueMatrices.fiber_residue_eq_coordinate_ratio h₀ h₁, PrimeResidueMatrices.fiber_residue_eq_coordinate_ratio h₀ h₁, h₀, h₁, ZMod.val_zero, Nat.cast_zero, binary_sum_comm,
    ← PrimeResidueMatrices.linear_span_pair_image X h] at fib
  have zero : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : padic_matrix_set_transform p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (padic_matrix_set_transform p)))
  rwa [zero] at fib

theorem projective_residue_zero : PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
    X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1)) := by
  have e := (PrimeResidueMatrices.matrix_entries_linear X 0 1).adj_100.presentation_support_restriction (PrimeResidueMatrices.divisor_comap_weighted_matrix X zero_ne_one _)
    (PrimeResidueMatrices.projective_residue_weighted_matrix X zero_ne_one 0) ((PrimeResidueMatrices.product_bound_eq_shifted_sum X zero_ne_one _).symm.trans (projective_residue_value_decomposition X zero_ne_one))
  rw [e, bounded_lattice_coordinates X zero_ne_one, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem normalized_coordinate_ratio_swap : (normalized_coordinate_ratio 0 0 1 1 : WeightedIrreducibilityBounds p m) = normalized_coordinate_ratio 0 1 0 1 := by
  have key : ∀ a b : ℕ, (normalized_coordinate_ratio 0 a b 1 : WeightedIrreducibilityBounds p m) ≤ normalized_coordinate_ratio 0 b a 1 := fun a b => by
    simp only [normalized_coordinate_ratio, pow_zero, one_smul, zero_add, pow_one]
    have e : (lie_preservation_equations a + lie_preservation_equations b : weighted_polynomial_submodule_of_lattice_pairs p m) = lie_preservation_equations b + lie_preservation_equations a := add_comm _ _
    have hm : (p • lie_preservation_equations b : weighted_polynomial_submodule_of_lattice_pairs p m) = p • (lie_preservation_equations b + lie_preservation_equations a) + -(p • lie_preservation_equations a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)

private theorem comparison_maps_swap : PrimeResidueMatrices.projective_residue_value X 0 1 1 = PrimeResidueMatrices.projective_residue_value X 1 0 1 := by
  rw [PrimeResidueMatrices.projective_residue_value, PrimeResidueMatrices.projective_residue_value, normalized_coordinate_ratio_swap]

private theorem product_bound_at_zero : PrimeResidueMatrices.weighted_product_bound X 0 1 ∞ = PrimeResidueMatrices.weighted_product_bound X 1 0 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  classical
  let γ : GL (Fin 2) (padic_matrix_set_transform p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = (1 : padic_matrix_set_transform p) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (padic_matrix_set_transform p)) = (0 : padic_matrix_set_transform p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (projective_residue_finset p).image (γ • ·) = projective_residue_finset p := by
    simp only [projective_residue_finset, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [PrimeResidueMatrices.weighted_product_bound, PrimeResidueMatrices.weighted_product_bound, PrimeResidueMatrices.exists_closed_set_dimension_bound, PrimeResidueMatrices.exists_closed_set_dimension_bound,
    ← finite_point_modification_smul p _ (theta_triple_profile _ _ _) ∞ γ, nodes, e]
  refine finite_point_modification_congr p _ _ _ _ (PrimeResidueMatrices.forall_projective_residues.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, PrimeResidueMatrices.interpolant_infty, PrimeResidueMatrices.interpolant_zero]
  · rw [inv_smul_eq_iff.2 e₁.symm, PrimeResidueMatrices.interpolant_one, PrimeResidueMatrices.interpolant_one, comparison_maps_swap]
  · rw [inv_smul_eq_iff.2 e₀.symm, PrimeResidueMatrices.interpolant_zero, PrimeResidueMatrices.interpolant_infty]

theorem zeta_linearized_decomposition : PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0)) := by
  have wed_100 : PrimeResidueMatrices.matrix_entries_linear X 1 0 = PrimeResidueMatrices.matrix_entries_linear X 0 1 := by
    simp only [PrimeResidueMatrices.matrix_entries_linear, PrimeResidueMatrices.kronecker_mul_vec_apply_1, add_comm]
  have keep := PrimeResidueMatrices.projective_residue_weighted_matrix X one_ne_zero 0
  have ope_100 := projective_residue_value_decomposition X one_ne_zero
  rw [wed_100] at keep ope_100
  have e := (PrimeResidueMatrices.matrix_entries_linear X 0 1).adj_100.presentation_support_restriction (PrimeResidueMatrices.divisor_comap_weighted_matrix X zero_ne_one _) keep
    ((PrimeResidueMatrices.product_bound_eq_shifted_sum X zero_ne_one _).symm.trans ((product_bound_at_zero X).trans ope_100))
  rw [e, bounded_lattice_coordinates X one_ne_zero, zero_smul, add_zero]

private theorem torus_inverse_smul_eq_self {n : Sig_100 Ω} {y : Ω.F} (h : n.weighted_witt_matrix_condition y) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    unit_action_hom (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, torus_unit_smul_eq_self h]

theorem zeta_add_prime_multiple (hp : p ≠ 2) (hX : submodule_prime_residue_condition X) (t : (padic_matrix_set_transform p)ˣ) :
    filtration_converges_at_prime p (fun D => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (WittVector.teichmuller p (pam_100 (D + m) (t : padic_matrix_set_transform p)))) •
        X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1))) (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (t : padic_matrix_set_transform p)) := by
  have h_loc_22556 : (X.padic_value_prime_zpow 0).weighted_witt_matrix_condition (X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1))) := by
    rw [← X.transport_zero]
    exact X.weighted_matrix_condition_of_transport 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff_1.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), (t : padic_matrix_set_transform p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1), -(t : padic_matrix_set_transform p))] [((lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), (t : padic_matrix_set_transform p))] (by simp) (by simp)
    (assemble_single_padic_term hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have mab_100 := torus_translate_measure_bound (PrimeResidueMatrices.singleton_measure_eq_zero X 0) (PrimeResidueMatrices.comap_one_eq_residue X zero_ne_one) D (transform_padic_unit D t)
  have e : ((transform_padic_unit D t : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) = pam_100 D t := rfl
  have hR : unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (transform_padic_unit D t))⁻¹ • PrimeResidueMatrices.projective_residue_value X 0 1 1 =
      X.exists_uniform_valuation_bound_of_is_algebraic D [((lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), ((transform_padic_unit D t : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p))] ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1)) := by
    rw [bounded_lattice_coordinates X zero_ne_one, one_smul, lattice_automorphism_subgroup.smul_metric_cone_box, torus_inverse_smul_eq_self h_loc_22556, phase_action_on_generators]
  rw [e, padic_level_pow_prime_pow, hR] at mab_100
  have hw : X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D [((2⁻¹ : ZMod (p ^ (m + 1))) • (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), (t : padic_matrix_set_transform p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1), -(t : padic_matrix_set_transform p))]) =
      unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (WittVector.teichmuller p (pam_100 (D + m) (t : padic_matrix_set_transform p)))) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) := by
    rw [residue_unit_level_compatibility, ← residue_unit_smul_zeta]
    simp [transform_weighted_pairs, pam_100]
  rw [hw] at hD
  have key := (hD.box (SquareCornerBounds.exists_root_reflection_matrix (X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1))) le_rfl)).trans mab_100.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.PrimeResidues_2
