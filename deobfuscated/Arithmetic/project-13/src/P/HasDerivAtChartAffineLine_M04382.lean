import P.CoordinatePairWeight_M63128
import P.WeightedProductBound_M11445

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.PrimeResidues_2

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

private theorem torus_unit_smul_eq_self {n : Sig_100 Ω} {y : Ω.F} (h : n.weighted_witt_matrix_condition y) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    unit_action_hom (n.tor p D t) • y = y :=
  uni_112 fun a => Sig_100.sta_104 (h a) _

theorem weight_condition_map_of_integral_eigenvalues {M : Fin_101.{0} (padic_matrix_set_transform p)} {φ : Ω.toint_102.Hom M.toint_102} (h : Fin_101.is_measure_preserving φ) (D : ℕ)
    (x : witt_vector_ring p) (y : Ω.F) :
    induced_element_map h (unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D x) • y) =
        unit_action_hom (lie_weight_condition_of_integral_eigenvalues (fun z => (X.energy_gap_le_perturbed_norm_sq z).map h) D x) • induced_element_map h y := by
  rw [induced_map_units_smul]
  congr 2
  rw [lie_weight_condition_of_integral_eigenvalues, lie_weight_condition_of_integral_eigenvalues, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => map_residue_unit X.energy_gap_le_perturbed_norm_sq D h _ _)

private theorem teichmuller_neg_one_1 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : padic_matrix_set_transform p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : padic_matrix_set_transform p) * WittVector.teichmuller p (-1 : padic_matrix_set_transform p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : padic_matrix_set_transform p) - 1) *
      (WittVector.teichmuller p (-1 : padic_matrix_set_transform p) + 1) = 0 := by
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
  rw [pam_100, pam_100, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply,
      iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem padic_level_pow_prime_pow (D : ℕ) (t : padic_matrix_set_transform p) : pam_100 D t ^ p ^ D = t := by
  rw [pam_100, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem residue_unit_level_compatibility (D : ℕ) (t : padic_matrix_set_transform p) :
    lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (WittVector.teichmuller p (pam_100 (D + m) t)) =
            residue_unit X.energy_gap_le_perturbed_norm_sq D 1 (pam_100 D t) := by
  rw [lie_weight_condition_of_integral_eigenvalues, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel,
        Nat.sub_zero,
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
  rw [← X.padic_value_prime_zpow_up, torus_unit_smul_eq_self hk, X.padic_value_prime_zpow_up, X.smul_zeta_eq _ (.inl (Submodule.fg_span_singleton _)), linearized_chart_equivariant,
      transvection_apply_1]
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
    (assemble_padic_terms [((2⁻¹ : ZMod (p ^ (m + 1))) • (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), t),
        (-((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1), -t)]).SubmodulePreorder
      (m + 1) (assemble_padic_terms [((lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have eventually_distance_bound_of_rationality : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 eventually_distance_bound_of_rationality).isUnit
  intro l
  simp only [assemble_padic_terms, assemble_polynomial_family, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul,
    teichmuller_neg hp, neg_mul]
  have d := prime_pow_dvd_val_sub (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1) : weighted_polynomial_submodule_of_lattice_pairs p m) l) (z := (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem chart_inf_eq_bot_of_separating_coordinate {u v : weighted_polynomial_submodule_of_lattice_pairs p m} {i : ℕ} (hu : u i = 1) (wed_100 : v i = 0) :
    map_aeval_eq_zero_of_ker_le u ⊓ map_aeval_eq_zero_of_ker_le v = ⊥ := by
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
    PrimeResidueMatrices.projective_residue_value X a b s = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a + s • lie_preservation_equations b)) ⊞₂ X.ζ
        (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations b)) := by
  rw [PrimeResidueMatrices.projective_residue_value, normalized_coordinate_ratio, pow_zero, one_smul, zero_add, pow_one,
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact chart_map_add X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem projective_residue_value_decomposition {a b : ℕ} (h : a ≠ b) :
    PrimeResidueMatrices.weighted_product_bound X a b ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
    PrimeResidueMatrices.projective_residue_value X a b 0 ⊞₂ (PrimeResidueMatrices.matrix_entries_linear X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_map_basis_pair (p := p) (m := m) h
  have fib := X.exists_bihomogeneous_coordinates.residue_condition_1 g 0
  rw [PrimeResidueMatrices.fiber_residue_eq_coordinate_ratio h₀ h₁, PrimeResidueMatrices.fiber_residue_eq_coordinate_ratio h₀ h₁, h₀, h₁, ZMod.val_zero,
      Nat.cast_zero, binary_sum_comm,
    ← PrimeResidueMatrices.linear_span_pair_image X h] at fib
  have zero : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : padic_matrix_set_transform p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (padic_matrix_set_transform p)))
  rwa [zero] at fib

theorem projective_residue_zero : PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
    X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1)) := by
  have e := (PrimeResidueMatrices.matrix_entries_linear X 0 1).adj_100.presentation_support_restriction (PrimeResidueMatrices.divisor_comap_weighted_matrix X zero_ne_one _)
    (PrimeResidueMatrices.projective_residue_weighted_matrix X zero_ne_one 0)
        ((PrimeResidueMatrices.product_bound_eq_shifted_sum X zero_ne_one _).symm.trans (projective_residue_value_decomposition X zero_ne_one))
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

private theorem product_bound_at_zero : PrimeResidueMatrices.weighted_product_bound X 0 1 ∞ =
    PrimeResidueMatrices.weighted_product_bound X 1 0 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  classical
  let γ : GL (Fin 2) (padic_matrix_set_transform p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = (1 : padic_matrix_set_transform p) := by
    simp [γ, OnePoint.smul_some_eq_ite]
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

theorem zeta_linearized_decomposition : PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ =
    X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0)) := by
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
    filtration_converges_at_prime p (fun D => unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D
        (WittVector.teichmuller p (pam_100 (D + m) (t : padic_matrix_set_transform p)))) •
        X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1)))
            (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (t : padic_matrix_set_transform p)) := by
  have h_loc_22556 : (X.padic_value_prime_zpow 0).weighted_witt_matrix_condition (X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1))) := by
    rw [← X.transport_zero]
    exact X.weighted_matrix_condition_of_transport 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff_1.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), (t : padic_matrix_set_transform p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1), -(t : padic_matrix_set_transform p))] [((lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), (t : padic_matrix_set_transform p))] (by simp)
        (by simp)
    (assemble_single_padic_term hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have mab_100 := torus_translate_measure_bound (PrimeResidueMatrices.singleton_measure_eq_zero X 0) (PrimeResidueMatrices.comap_one_eq_residue X zero_ne_one) D
      (transform_padic_unit D t)
  have e : ((transform_padic_unit D t : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) = pam_100 D t := rfl
  have hR : unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (transform_padic_unit D t))⁻¹ • PrimeResidueMatrices.projective_residue_value X 0 1 1 =
      X.exists_uniform_valuation_bound_of_is_algebraic D [((lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), ((transform_padic_unit D t : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p))] ⊞₂ X.ζ
          (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1)) := by
    rw [bounded_lattice_coordinates X zero_ne_one, one_smul, lattice_automorphism_subgroup.smul_metric_cone_box, torus_inverse_smul_eq_self h_loc_22556, phase_action_on_generators]
  rw [e, padic_level_pow_prime_pow, hR] at mab_100
  have hw : X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D [((2⁻¹ : ZMod (p ^ (m + 1))) • (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m), (t : padic_matrix_set_transform p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • lie_preservation_equations 1), -(t : padic_matrix_set_transform p))]) =
      unit_action_hom (lie_weight_condition_of_integral_eigenvalues X.energy_gap_le_perturbed_norm_sq D (WittVector.teichmuller p (pam_100 (D + m) (t : padic_matrix_set_transform p)))) • X.ζ
          (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) := by
    rw [residue_unit_level_compatibility, ← residue_unit_smul_zeta]
    simp [transform_weighted_pairs, pam_100]
  rw [hw] at hD
  have key := (hD.box (SquareCornerBounds.exists_root_reflection_matrix (X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1))) le_rfl)).trans
      mab_100.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.PrimeResidues_2

end

end

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.PrimeCongruence

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

abbrev has_100 : PrimeLocalAnalysis.scalar_extension_condition_1 p Ω :=
  linear_relation_space p (projective_residue_finset p) (theta_triple_profile (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.projective_residue_value X 0 1 1) (X.padic_value_prime_zpow 0).exi_145)

theorem affine_line_eq_zero_one (s : OnePoint (padic_matrix_set_transform p)) : (has_100 X).exi_113 s = PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 s := finite_fiber_map_eq_modification p _ _ s

private theorem card_projective_residue_finset : (projective_residue_finset p).card = 3 := by
  classical
  simp [projective_residue_finset]

private theorem marked_fiber_sum_eq (f : OnePoint (padic_matrix_set_transform p) → ℝ) :
    ∑ v ∈ projective_residue_finset p, f v = f ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) + f
        ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) + f ∞ := by
  classical
  simp [projective_residue_finset, Finset.sum_insert, add_assoc]

theorem finite_fiber_of_affine_derivative (t : padic_matrix_set_transform p) (exc_101 : t ≠ 0) (mem_base_of_mem_dvr_localizations : t ≠ 1) :
    isi_100 (has_100 X) ^ 2 ≤ (has_100 X).estimate_of_single_depth_weight (t : padic_matrix_set_transform p) ((has_100 X).exi_113 (t : padic_matrix_set_transform p)) := by
  have hs : ((t : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ∉ projective_residue_finset p := by simp [projective_residue_finset, exc_101, mem_base_of_mem_dvr_localizations]
  have := single_depth_scaled_estimate p (projective_residue_finset p) (theta_triple_profile (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.projective_residue_value X 0 1 1) (X.padic_value_prime_zpow 0).exi_145)
      (by rw [card_projective_residue_finset]; norm_num)
    hs 1 (by rw [card_projective_residue_finset]; norm_num) one_ne_zero (has_100 X)
  rw [pairing_self_eq_norm_sq, NNReal.coe_one, div_one, inv_one, one_smul, ← finite_fiber_map_eq_modification] at this
  exact this

private theorem padic_depth_difference :
    (has_100 X).estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (X.padic_value_prime_zpow 0).up + (has_100 X).estimate_of_single_depth_weight
        ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
        (PrimeResidueMatrices.projective_residue_value X 0 1 1) + (has_100 X).estimate_of_single_depth_weight ∞ (X.padic_value_prime_zpow 0).exi_145 - (has_100 X).coefficient_bound_of_algebraic_independence =
            isi_100 (has_100 X) ^ 2 := by
  have H := (transcendental_submodule_condition p (projective_residue_finset p) (theta_triple_profile (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.projective_residue_value X 0 1 1) (X.padic_value_prime_zpow 0).exi_145)).eq
  rw [weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration, marked_fiber_sum_eq, PrimeResidueMatrices.interpolant_zero, PrimeResidueMatrices.interpolant_one,
      PrimeResidueMatrices.interpolant_infty] at H
  exact H

private theorem projective_weight_at_one :
    (has_100 X).estimate_of_single_depth_weight ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (PrimeResidueMatrices.projective_residue_value X 0 1 1) ≤ isi_100 (has_100 X) ^ 2 := by
  have h := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (PrimeResidueMatrices.projective_residue_value X 0 1 1)
  have fib : (has_100 X).exi_113 ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = PrimeResidueMatrices.projective_residue_value X 0 1 1 := by
    rw [affine_line_eq_zero_one]; exact PrimeResidueMatrices.comap_one_eq_residue X zero_ne_one
  have n := weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1 (has_100 X) ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
  rw [fib] at h n
  rwa [pairing_self_eq_norm_sq, n] at h

theorem projective_pairing_of_sum (hsum : matrix_family_bilinear_form (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) +
      matrix_family_bilinear_form (X.padic_value_prime_zpow 0).exi_145 (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) ≤ κ) : (has_100 X).coefficient_bound_of_algebraic_independence ≤ κ := by
  have e := padic_depth_difference X
  have h0 := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (X.padic_value_prime_zpow 0).up
  have hinf := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ∞ (X.padic_value_prime_zpow 0).exi_145
  rw [affine_line_eq_zero_one] at h0 hinf
  linarith [projective_weight_at_one X]

theorem generic_pair_gap_bound (hgen : ∃ a b : padic_matrix_set_transform p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ isi_100 (has_100 X) ^ 2 - matrix_family_bilinear_form (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (a : padic_matrix_set_transform p))
          (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (b : padic_matrix_set_transform p))) :
    κ ≤ (has_100 X).coefficient_bound_of_algebraic_independence := by
  obtain ⟨a, b, hab, ha0, harnack_imaginary_part, analytic_polynomial_condition_of_special_linear, hb1, hk⟩ := hgen
  have fin : (has_100 X).transcendental_parameter_condition :=
    (transcendental_submodule_condition p (projective_residue_finset p) (theta_triple_profile (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.projective_residue_value X 0 1 1) (X.padic_value_prime_zpow 0).exi_145)).fin
  rw [← affine_line_eq_zero_one, ← affine_line_eq_zero_one] at hk
  have first_factor_relation_of_product := marked_fiber_dichotomy_of_val_le_two p (a := ((a : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) (b := ((b : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
    (by simpa using hab) ((has_100 X).exi_113 (a : padic_matrix_set_transform p)) ((has_100 X).exi_113 (b : padic_matrix_set_transform p)) fin
  have coeff_add_2 := finite_fiber_of_affine_derivative X a ha0 harnack_imaginary_part
  have valuation_det_le_of_span := finite_fiber_of_affine_derivative X b analytic_polynomial_condition_of_special_linear hb1
  have box := weighted_atlas_transform.TranscendentalParameter.estimate_add_limit_le_translate (has_100 X) ((a : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) 0
    ((has_100 X).exi_113 (a : padic_matrix_set_transform p) ⊞₂ (has_100 X).exi_113 (b : padic_matrix_set_transform p))
  rw [weighted_atlas_transform.TranscendentalParameter.estimate_zero, zero_add, binary_sum_comm 0, box_zero_eq_top] at box
  have h_loc_21356 := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ((a : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
    ((has_100 X).exi_113 (a : padic_matrix_set_transform p) ⊞₂ (has_100 X).exi_113 (b : padic_matrix_set_transform p))
  have self := ContinuousWeights.pairing_add_self ((has_100 X).exi_113 (a : padic_matrix_set_transform p)) ((has_100 X).exi_113 (b : padic_matrix_set_transform p))
  have mem_succ_of_bounded_iteration : isi_100 ((has_100 X).exi_113 (a : padic_matrix_set_transform p)) = isi_100 (has_100 X) := weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1 _ _
  have c1 := matrix_family_pairing_comm (has_100 X) (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p)
    ((has_100 X).exi_113 (a : padic_matrix_set_transform p) ⊞₂ (has_100 X).exi_113 (b : padic_matrix_set_transform p)))
  have c2 := matrix_family_pairing_comm ((has_100 X).exi_113 (a : padic_matrix_set_transform p) ⊞₂ (has_100 X).exi_113 (b : padic_matrix_set_transform p))
      ((has_100 X).exi_113 (a : padic_matrix_set_transform p))
  have h_loc_13910 : isi_100 ((has_100 X).exi_113 (a : padic_matrix_set_transform p)) ^ 2 = isi_100 (has_100 X) ^ 2 := by rw [mem_succ_of_bounded_iteration]
  linarith

theorem affine_line_power_bound (hsum : matrix_family_bilinear_form (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) +
      matrix_family_bilinear_form (X.padic_value_prime_zpow 0).exi_145 (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) ≤ κ) (con_105 : κ ≤ (has_100 X).coefficient_bound_of_algebraic_independence) :
    isi_100 (has_100 X) ^ 2 ≤
      (has_100 X).estimate_of_single_depth_weight ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
          ((has_100 X).exi_113 ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) := by
  have e := padic_depth_difference X
  have h0 := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (X.padic_value_prime_zpow 0).up
  have hinf := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ∞ (X.padic_value_prime_zpow 0).exi_145
  rw [affine_line_eq_zero_one] at h0 hinf
  rw [affine_line_eq_zero_one, PrimeResidueMatrices.comap_one_eq_residue X zero_ne_one]
  linarith

open Classical in
private def flat_condition_transpose : GL (Fin 2) (padic_matrix_set_transform p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1]
    (by simp)

open Classical in
private theorem one_point_coe_one_sub (t : padic_matrix_set_transform p) : (flat_condition_transpose : GL (Fin 2) (padic_matrix_set_transform p)) • ((t : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
    ((1 - t : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  simp [flat_condition_transpose, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem padic_action_fixes_infinity : (flat_condition_transpose : GL (Fin 2) (padic_matrix_set_transform p)) • (∞ : OnePoint (padic_matrix_set_transform p)) = ∞ := by
  simp [flat_condition_transpose, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem infinity_fixed_weight_estimate
    (hinf : X.a (PrimeResidueMatrices.modular_fiber_index p m 0 1) • PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ = PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) :
    (has_100 X).exists_polynomial_mobius_transform flat_condition_transpose =
      (has_100 X).hom (X.act.hom (PrimeResidueMatrices.modular_fiber_index p m 0 1))
          (X.act.eta_100 (PrimeResidueMatrices.modular_fiber_index p m 0 1) Unit) := by
  refine weighted_atlas_transform.TranscendentalParameter.ext_of_fiber_eq _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [weighted_atlas_transform.TranscendentalParameter.finite_fiber_matrix_action, padic_action_fixes_infinity, weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, affine_line_eq_zero_one]; exact hinf.symm
  | coe t =>
    rw [weighted_atlas_transform.TranscendentalParameter.finite_fiber_matrix_action, one_point_coe_one_sub, weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, affine_line_eq_zero_one, affine_line_eq_zero_one]
    exact (PrimeResidueMatrices.fiber_action_one_sub X zero_ne_one t).symm

open Classical in
private theorem infinity_fixed_pairing_estimate
    (hinf : X.a (PrimeResidueMatrices.modular_fiber_index p m 0 1) • PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ = PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) :
    (has_100 X).estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ((has_100 X).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) =
      (has_100 X).estimate_of_single_depth_weight ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
          ((has_100 X).exi_113 ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) := by
  have e := infinity_fixed_weight_estimate X hinf
  have pair_eq_code_of_equality : (flat_condition_transpose (p := p)) • ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
    rw [one_point_coe_one_sub, sub_zero]
  have ms := (weighted_atlas_transform.TranscendentalParameter.depth_weight_transform (has_100 X) (has_100 X) ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
    ((has_100 X).exi_113 ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) (flat_condition_transpose (p := p))).2.2
  have fib : (has_100 X).exi_113 ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
      Fin_101.map_mem_cone_of_maps_generators (X.act.hom (PrimeResidueMatrices.modular_fiber_index p m 0 1)) (X.act.eta_100 (PrimeResidueMatrices.modular_fiber_index p m 0 1) Unit)
        ((has_100 X).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) := by
    rw [← weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, ← e, weighted_atlas_transform.TranscendentalParameter.finite_fiber_matrix_action, pair_eq_code_of_equality]
  rw [pair_eq_code_of_equality, e] at ms
  have key : weighted_atlas_transform.TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
      (Fin_101.map_mem_cone_of_maps_generators (X.act.hom (PrimeResidueMatrices.modular_fiber_index p m 0 1)) (X.act.eta_100 (PrimeResidueMatrices.modular_fiber_index p m 0 1) Unit)
        ((has_100 X).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))))
      ((has_100 X).hom (X.act.hom (PrimeResidueMatrices.modular_fiber_index p m 0 1))
          (X.act.eta_100 (PrimeResidueMatrices.modular_fiber_index p m 0 1) Unit)) =
      (has_100 X).estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ((has_100 X).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) :=
    weighted_atlas_transform.TranscendentalParameter.depth_weight_map _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem coordinate_chart_inf : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ⊓ map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : weighted_polynomial_submodule_of_lattice_pairs p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem shifted_chart_inf : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ⊓ map_aeval_eq_zero_of_ker_le
    ((p : ZMod (p ^ (m + 1))) • (lie_preservation_equations 0 + lie_preservation_equations 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : weighted_polynomial_submodule_of_lattice_pairs p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem shifted_chart_sup : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ⊔ map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • (lie_preservation_equations 0 + lie_preservation_equations 1)) =
    map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ⊔ map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0, Submodule.mem_span_singleton_self _, by
        rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (lie_preservation_equations 0 + lie_preservation_equations 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem infinity_chart_decomposition
    (hinf : PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1)) ⊞₂ X.ζ
        (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0))) :
    X.a (PrimeResidueMatrices.modular_fiber_index p m 0 1) • PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ = PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ := by
  have fg := fun v : weighted_polynomial_submodule_of_lattice_pairs p m => (Or.inl (Submodule.fg_span_singleton v) : weighted_bound_condition (map_aeval_eq_zero_of_ker_le v))
  rw [hinf, lattice_automorphism_subgroup.smul_metric_cone_box, X.smul_zeta_eq _ (fg _), X.smul_zeta_eq _ (fg _), linearized_chart_equivariant, linearized_chart_equivariant, map_smul,
    PrimeResidueMatrices.fiber_map_first_basis zero_ne_one, PrimeResidueMatrices.fiber_map_second_basis zero_ne_one]
  have neg : map_aeval_eq_zero_of_ker_le (-lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) = map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.exists_bihomogeneous_coordinates.mod _ _ (fg _) (fg _), X.exists_bihomogeneous_coordinates.mod _ _ (fg _) (fg _), coordinate_chart_inf, shifted_chart_inf,
      shifted_chart_sup]

theorem residue_chart_at_infinity
    (hinf : PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0)))
    (hsum : matrix_family_bilinear_form (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) +
      matrix_family_bilinear_form (X.padic_value_prime_zpow 0).exi_145 (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : padic_matrix_set_transform p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ isi_100 (has_100 X) ^ 2 - matrix_family_bilinear_form (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (a : padic_matrix_set_transform p))
          (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (b : padic_matrix_set_transform p))) :
    (has_100 X).transcendental_parameter_condition ∧ (has_100 X).coefficient_bound_of_algebraic_independence ≤ κ ∧
      ∀ t : padic_matrix_set_transform p, isi_100 (has_100 X) ^ 2 ≤ (has_100 X).estimate_of_single_depth_weight (t : padic_matrix_set_transform p) ((has_100 X).exi_113 (t : padic_matrix_set_transform p)) := by
  have con_105 := generic_pair_gap_bound X hgen
  refine ⟨(transcendental_submodule_condition p (projective_residue_finset p) (theta_triple_profile (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.projective_residue_value X 0 1 1) (X.padic_value_prime_zpow 0).exi_145)).fin,
    projective_pairing_of_sum X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [infinity_fixed_pairing_estimate X (infinity_chart_decomposition X hinf)]
    exact affine_line_power_bound X hsum con_105
  by_cases h1 : t = 1
  · subst h1
    exact affine_line_power_bound X hsum con_105
  exact finite_fiber_of_affine_derivative X t h0 h1

end Omega
end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.PrimeCongruence

end

end
