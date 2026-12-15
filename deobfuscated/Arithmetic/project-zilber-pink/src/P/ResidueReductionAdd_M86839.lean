import Mathlib
import P.DistLeOfRareResidueError_M16618
set_option autoImplicit false

noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma product_coefficient_relation_eq_one (z : ℤ) : eval_product_coeff_relation z = 1 := by
  rw [eval_product_coeff_relation, show 2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ) = z * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

private lemma phase_pow_eq_one_2 (t : ℝ) (q : ℕ) : eval_product_coeff_relation t ^ q = eval_product_coeff_relation (q * t) := by
  rw [eval_product_coeff_relation, eval_product_coeff_relation, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma norm_q_param_1 (t : ℝ) : ‖eval_product_coeff_relation t‖ = 1 := by
  rw [eval_product_coeff_relation, show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] in
private lemma quadratic_value_smul_eq_sq_mul (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    exists_bounded_radical_certificate E J (c • x) = c ^ 2 * exists_bounded_radical_certificate E J x := by
  simp only [exists_bounded_radical_certificate, exists_integral_adjoint_separator, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ι] in
private lemma theta_add_up_to_scalar (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    ∃ ζ : ℂ, ζ ^ (2 * N ^ 2) = 1 ∧ PeriodUniformization E (exists_fraction_of_adjoin_eq N a) θ (exists_fraction_of_adjoin_eq N b) = ζ * θ (exists_fraction_of_adjoin_eq N (a + b)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfr : ∀ c : ι → ℤ, exists_fraction_of_adjoin_eq N c = (1 / (N : ℝ)) • mixed_monomial_coordinate c := by
    intro c; funext i; simp only [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate, Pi.smul_apply, smul_eq_mul]; ring
  have hint : mixed_monomial_coordinate a ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ mixed_monomial_coordinate b = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    simp [mixed_monomial_coordinate, dotProduct, mulVec, Int.cast_sum, Int.cast_mul]
  have hom : exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N a) (exists_fraction_of_adjoin_eq N b) = (1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    rw [exists_integral_adjoint_separator, hfr, hfr, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hint, smul_eq_mul,
      smul_eq_mul]
    ring
  refine ⟨eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N a) (exists_fraction_of_adjoin_eq N b) / 2), ?_, ?_⟩
  · rw [phase_pow_eq_one_2, hom, show ((2 * N ^ 2 : ℕ) : ℝ) * ((1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) / 2) =
      ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) by push_cast; field_simp, product_coefficient_relation_eq_one]
  · rw [PeriodUniformization, add_comm (exists_fraction_of_adjoin_eq N b)]
    congr 2
    funext i
    simp only [exists_fraction_of_adjoin_eq, Pi.add_apply]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma norm_period_uniformization_le_1 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ}
    (hD : BoundedArithmeticTheta k θ η) (y x : ι → ℝ) : ‖PeriodUniformization E y θ x‖ ≤ Real.exp η := by
  rw [PeriodUniformization, norm_mul, norm_q_param_1, one_mul]
  exact hD.sup _

omit [DecidableEq ι] in
private lemma theta_uniformization_pair {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : BoundedArithmeticTheta k θ η) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    IsIntegral ℤ (PeriodUniformization E (exists_fraction_of_adjoin_eq N a) θ (exists_fraction_of_adjoin_eq N b)) := by
  obtain ⟨ζ, hζ, he⟩ := theta_add_up_to_scalar E θ hN a b
  rw [he]
  refine IsIntegral.mul (IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_) (hD.int N _ hN)
  rw [hζ]
  exact isIntegral_one

omit [DecidableEq ι] in
private lemma norm_rational_period_value_le {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : BoundedArithmeticTheta k θ η) {N : ℕ} (hN : 0 < N) (σ : ℂ ≃+* ℂ) (a b : ι → ℤ) :
    ‖σ (PeriodUniformization E (exists_fraction_of_adjoin_eq N a) θ (exists_fraction_of_adjoin_eq N b))‖ ≤ Real.exp η := by
  obtain ⟨ζ, hζ, he⟩ := theta_add_up_to_scalar E θ hN a b
  have h1 : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) (by positivity)
  rw [he, map_mul, norm_mul, h1, one_mul]
  exact hD.conj σ N _ hN

private lemma finrank_le_of_fixed_automorphisms (k K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsGalois ℚ K] (h_le_8571 : k ≤ K) (H : Subgroup (K ≃ₐ[ℚ] K))
    (hH : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, (x : ℂ) ∈ k → σ x = x) → σ ∈ H) :
    Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card H := by
  have := AlgEquiv.fintype ℚ K
  set k' : IntermediateField ℚ K := IntermediateField.restrict h_le_8571
  have hk' : Module.finrank ℚ k' = Module.finrank ℚ k :=
    (IntermediateField.restrictAlgEquiv h_le_8571).toLinearEquiv.finrank_eq.symm
  have hfix : k'.fixingSubgroup ≤ H := fun σ hσ =>
    hH σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict h_le_8571 x).mpr hx⟩
  rw [← Module.finrank_mul_finrank ℚ k' K, hk', ← IsGalois.card_fixingSubgroup_eq_finrank k']
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hfix)

private lemma bounded_theta_linear_combination (hA1 : uniform_lie_comparison) (complex_derivative_eq : root_pairing_trichotomy_2) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ} (h_loc_2794 : EvenAutomorphicFunctionConditions E J θ) (hD : BoundedArithmeticTheta k θ η)
    {r : ℕ} (Y : Fin r → ι → ℝ) (ξ : Fin r → ℂ) (p w : ι → ℝ) (hw : 0 < exists_bounded_radical_certificate E J w)
    (h0 : ∀ j : ℤ, ∑ i, ξ i * PeriodUniformization E (Y i) θ (p + (j : ℝ) • w) = 0) (t : ℝ) :
    ‖∑ i, ξ i * PeriodUniformization E (Y i) θ (p + t • w)‖ ≤
      3 * Real.exp (-1 / (90 * exists_bounded_radical_certificate E J w)) * (Real.exp η * ∑ i, ‖ξ i‖) := by
  obtain ⟨-, h_loc_8922, hsum⟩ := hA1 ι E J
  have hf : DifferentiablePointGerm E J fun x => ∑ i, ξ i * PeriodUniformization E (Y i) θ x :=
    hsum r ξ (fun i => PeriodUniformization E (Y i) θ) fun i => h_loc_8922 (Y i) θ h_loc_2794.integral_of_derivation_valuation_bounds
  have hβ : ∀ x, ‖∑ i, ξ i * PeriodUniformization E (Y i) θ x‖ ≤ Real.exp η * ∑ i, ‖ξ i‖ := by
    intro x
    calc ‖∑ i, ξ i * PeriodUniformization E (Y i) θ x‖ ≤ ∑ i, ‖ξ i * PeriodUniformization E (Y i) θ x‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖ξ i‖ * Real.exp η := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_period_uniformization_le_1 hD _ _) (norm_nonneg _)
      _ = Real.exp η * ∑ i, ‖ξ i‖ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
  calc ‖∑ i, ξ i * PeriodUniformization E (Y i) θ (p + t • w)‖
      ≤ 3 * (Real.exp η * ∑ i, ‖ξ i‖) * Real.exp (-1 / (90 * exists_bounded_radical_certificate E J w)) :=
        complex_derivative_eq ι E J (fun x => ∑ i, ξ i * PeriodUniformization E (Y i) θ x) _ p w hf hβ hw h0 t
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
private lemma residue_reduction_add (N : ℕ) (a b : ι → ℤ) : dist_le_of_rare_residue_error N (a + b) = dist_le_of_rare_residue_error N a + dist_le_of_rare_residue_error N b := by
  funext i; simp [dist_le_of_rare_residue_error]

omit [Fintype ι] [DecidableEq ι] in
private lemma lattice_map_zsmul (N : ℕ) (z : ℤ) (a : ι → ℤ) : dist_le_of_rare_residue_error N (z • a) = z • dist_le_of_rare_residue_error N a := by
  funext i; simp [dist_le_of_rare_residue_error]

omit [Fintype ι] [DecidableEq ι] in
private lemma projection_integer_smul (N c : ℕ) (a : ι → ℤ) : dist_le_of_rare_residue_error N (c • a) = c • dist_le_of_rare_residue_error N a := by
  funext i; simp [dist_le_of_rare_residue_error]

omit [Fintype ι] [DecidableEq ι] in
private lemma residue_eval_relation (N : ℕ) [NeZero (2 * N ^ 2)] (q : ι → ZMod (2 * N ^ 2)) :
    dist_le_of_rare_residue_error N (fun i => ((q i).val : ℤ)) = q := by
  funext i; simp [dist_le_of_rare_residue_error]

theorem common_zeros_bound_of_relations : uniform_lie_comparison → root_pairing_trichotomy_2 → differential_field_condition_1 → exists_dvd_of_box_dimension → automorphic_period_and_dual_lattice_laws → differential_extension_condition_2 → differential_subfield_condition → card_common_zeros_le_of_not_dvd := by
  intro hA1 complex_derivative_eq matrix_submodule_bound integral_finset submodule_geometry_condition analytic_continuity_24 residue_submodule_spec_1 ι _ _ E J θ k _ η L N' M ω y h_loc_2794 hD hN' hL hω h_loc_968 h_loc_22745 hM
    hy hineq n
  obtain ⟨h_loc_7879, hshift, h_loc_16134⟩ := submodule_geometry_condition ι E J θ h_loc_2794
  obtain ⟨N, h_loc_22791⟩ : ∃ N : ℕ, N = 2 ^ (n + 1) * M * N' := ⟨_, rfl⟩
  have hN : 0 < N := by rw [h_loc_22791]; positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨m, h_arg_5314⟩ : ∃ m : ℕ, m = 2 ^ (n + 1) * N' := ⟨_, rfl⟩
  have h_loc_23544 : Even N := ⟨2 ^ n * M * N', by rw [h_loc_22791]; ring⟩
  have h_loc_19003 : (N : ℝ) = 2 ^ (n + 1) * M * N' := by rw [h_loc_22791]; push_cast; ring
  have h_loc_23855 : (m : ℝ) = 2 ^ (n + 1) * N' := by rw [h_arg_5314]; push_cast; ring
  have h_loc_3178 : (0 : ℝ) < M := by exact_mod_cast hM
  have h_loc_25195 : (0 : ℝ) < N' := by exact_mod_cast hN'
  set V : Set ℂ := Set.range (fun norm_bound_operator_action : (ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) =>
    projective_residue_value E θ N norm_bound_operator_action.1 norm_bound_operator_action.2) ∪ {eval_product_coeff_relation (1 / (2 * N ^ 2))} with hV
  have h_finite_43 : V.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  have h_mem_1161 : ∀ x ∈ V, IsIntegral ℚ x := by
    rintro x (⟨⟨a, b⟩, rfl⟩ | hx)
    · exact (theta_uniformization_pair (E := E) hD hN _ _).tower_top
    · rw [Set.mem_singleton_iff.mp hx]
      refine IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_
      have h1 : ((2 * N ^ 2 : ℕ) : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) = ((1 : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [phase_pow_eq_one_2, h1, product_coefficient_relation_eq_one]
      exact isIntegral_one
  obtain ⟨K, h_arg_11310, h_arg_10970, h_le_8571, hVK, ring_hom_ext_of_surjective_mod⟩ := integral_finset k V h_finite_43 h_mem_1161
  have := h_arg_11310
  have := h_arg_10970
  have h_loc_21328 : ∀ a b, projective_residue_value E θ N a b ∈ K := fun a b => hVK (Or.inl ⟨(a, b), rfl⟩)
  have h_mem_2125 : eval_product_coeff_relation (1 / (2 * N ^ 2)) ∈ K := hVK (Or.inr rfl)
  obtain ⟨𝒢, h_arg_637, h𝒢⟩ := analytic_continuity_24 ι E J θ k K η N m L h_loc_21328 h_loc_2794 hD hN h_loc_23544 h_le_8571 h_mem_2125 ring_hom_ext_of_surjective_mod h_loc_22745
  let _ : DistribMulAction ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))
      (ι → ZMod (2 * N ^ 2)) := LinearEquiv.applyDistribMulAction
  let _ : DistribMulAction 𝒢 (ι → ZMod (2 * N ^ 2)) :=
    DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp 𝒢.subtype)
  let modular_matrix_intermediate_field_condition : (ι → ℤ) →+ (ι → ZMod (2 * N ^ 2)) :=
    { toFun := fun a => dist_le_of_rare_residue_error N (m • a)
      map_zero' := by funext i; simp [dist_le_of_rare_residue_error]
      map_add' := fun a b => by rw [smul_add, residue_reduction_add] }
  let S₀ : AddSubgroup (ι → ZMod (2 * N ^ 2)) := L.map modular_matrix_intermediate_field_condition
  let w : ι → ZMod (2 * N ^ 2) := dist_le_of_rare_residue_error N ((2 * N') • ω)
  let Φ : (ι → ZMod (2 * N ^ 2)) → (ι → ZMod (2 * N ^ 2)) → K := fun a b => ⟨projective_residue_value E θ N a b, h_loc_21328 a b⟩
  have hΦ : ∀ a c : ι → ℤ, (Φ (dist_le_of_rare_residue_error N a) (dist_le_of_rare_residue_error N c) : ℂ) = PeriodUniformization E (exists_fraction_of_adjoin_eq N a) θ (exists_fraction_of_adjoin_eq N c) :=
    fun a c => h_loc_7879 N hN a c
  choose b hb using fun i => h_loc_16134 L N' (y i) hN' hL (hy i)
  let y' : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2) :=
    fun i => dist_le_of_rare_residue_error N ((2 ^ (n + 1) * M) • b i)
  have hy' : ∀ i c, (Φ (y' i) (dist_le_of_rare_residue_error N c) : ℂ) = PeriodUniformization E (y i) θ (exists_fraction_of_adjoin_eq N c) := by
    intro i c
    rw [hΦ, hb i]
    congr 1
    funext l
    simp only [exists_fraction_of_adjoin_eq, Pi.smul_apply, nsmul_eq_mul]
    rw [h_loc_19003]; push_cast; field_simp
  let ω' : ι → ℝ := (1 / M : ℝ) • mixed_monomial_coordinate ω
  have h_loc_10146 : 0 < exists_bounded_radical_certificate E J ω' := by
    rw [quadratic_value_smul_eq_sq_mul]
    refine mul_pos (by positivity) (h_loc_2794.cont_diff_and_polynomial_of_linear_generators.pos _ fun h => h_loc_968 ?_)
    funext l; simpa [mixed_monomial_coordinate] using congr_fun h l
  let ε : ℝ := 3 * Real.exp (-1 / (90 * exists_bounded_radical_certificate E J ω'))
  have hstab : ∀ γ : 𝒢, ∀ x ∈ S₀, γ • x ∈ S₀ := by
    rintro γ x ⟨a, ha, rfl⟩
    obtain ⟨a', ha', he⟩ := (h𝒢 γ γ.2).1 a ha
    exact ⟨a', ha', he.symm⟩
  have hw : 2 ^ n • w ∈ S₀ := by
    refine ⟨ω, hω, ?_⟩
    show dist_le_of_rare_residue_error N (m • ω) = 2 ^ n • dist_le_of_rare_residue_error N ((2 * N') • ω)
    rw [projection_integer_smul, projection_integer_smul, smul_smul, h_arg_5314]
    congr 1; ring
  have exists_weighted_homogeneous_monic_relation : Module.finrank ℚ K ≤
      Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp 𝒢.subtype).range := by
    refine finrank_le_of_fixed_automorphisms k K h_le_8571 _ fun σ hσ => ?_
    obtain ⟨u, hu⟩ := h_arg_637 σ hσ
    exact ⟨⟨(σ, u), hu⟩, rfl⟩
  have hint : ∀ a b, IsIntegral ℤ (Φ a b) := by
    intro a b
    have h := theta_uniformization_pair (E := E) hD hN (fun l => ((a l).val : ℤ)) (fun l => ((b l).val : ℤ))
    exact (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp h
  have hconj : ∀ (σ : K ≃ₐ[ℚ] K) a b, ‖(σ (Φ a b) : ℂ)‖ ≤ Real.exp η := by
    intro σ a b
    obtain ⟨σ', hσ'⟩ := ring_hom_ext_of_surjective_mod σ
    rw [← hσ']
    exact norm_rational_period_value_le hD hN σ' _ _
  have h_loc_19729 : ∀ (γ : 𝒢) a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : ℂ), ‖c‖ = 1 ∧
      ∀ b, (((MonoidHom.fst _ _).comp 𝒢.subtype) γ (Φ a b) : ℂ) = c * Φ a' (γ • b) :=
    fun γ a => (h𝒢 γ γ.2).2 a
  have house_zero_2 : ∀ (a : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2))
      (ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ) (q : ι → ZMod (2 * N ^ 2)) (j : ℤ),
      (∀ x ∈ S₀, ∑ i, ξ i * Φ (a i) (q + x) = 0) →
        ‖∑ i, ξ i * Φ (a i) (q + j • w)‖ ≤ ε * (Real.exp η * ∑ i, ‖ξ i‖) := by
    intro a ξ q j h
    have key : ∀ c : ι → ℤ, ∑ i, ξ i * (Φ (a i) (q + dist_le_of_rare_residue_error N c) : ℂ) =
        ∑ i, ξ i * PeriodUniformization E (exists_fraction_of_adjoin_eq N fun l => ((a i l).val : ℤ)) θ (exists_fraction_of_adjoin_eq N ((fun l => ((q l).val : ℤ)) + c)) := by
      intro c
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hΦ, residue_reduction_add, residue_eval_relation, residue_eval_relation]
    have h0 : ∀ j' : ℤ, ∑ i, ξ i * PeriodUniformization E (exists_fraction_of_adjoin_eq N fun l => ((a i l).val : ℤ)) θ
        (exists_fraction_of_adjoin_eq N (fun l => ((q l).val : ℤ)) + (j' : ℝ) • ω') = 0 := by
      intro j'
      have := h (dist_le_of_rare_residue_error N (m • (j' • ω))) ⟨j' • ω, zsmul_mem hω j', rfl⟩
      rw [key] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      funext l
      simp only [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; simp only [h_loc_19003, h_loc_23855]; field_simp
    have hbound := bounded_theta_linear_combination hA1 complex_derivative_eq h_loc_2794 hD (fun i => exists_fraction_of_adjoin_eq N fun l => ((a i l).val : ℤ)) ξ
      (exists_fraction_of_adjoin_eq N fun l => ((q l).val : ℤ)) ω' h_loc_10146 h0 ((j : ℝ) / 2 ^ n)
    have hq : q + j • w = q + dist_le_of_rare_residue_error N ((j * (2 * N' : ℕ)) • ω) := by
      show q + j • dist_le_of_rare_residue_error N ((2 * N') • ω) = _
      rw [lattice_map_zsmul, projection_integer_smul, ← natCast_zsmul, ← mul_smul]
    have exists_ad_nilpotent_eigenvector_of_row_pairings : exists_fraction_of_adjoin_eq N ((fun l => ((q l).val : ℤ)) + (j * (2 * N' : ℕ)) • ω) =
        exists_fraction_of_adjoin_eq N (fun l => ((q l).val : ℤ)) + ((j : ℝ) / 2 ^ n) • ω' := by
      funext l
      simp only [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; simp only [h_loc_19003]; field_simp; ring
    rw [hq, key, exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact hbound
  have hP : ∃ P : Finset (ι → ZMod (2 * N ^ 2)), P.card ≤ M ^ Fintype.card ι ∧ ∀ x ∈ S₀,
      ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y' i) x : ℂ) = c * Φ (y' i) p := by
    obtain ⟨P₀, h_arg_1117, hP₀⟩ := (residue_submodule_spec_1 ι).1 L M hM
    refine ⟨P₀.image modular_matrix_intermediate_field_condition, Finset.card_image_le.trans h_arg_1117, ?_⟩
    rintro x ⟨a, ha, rfl⟩
    obtain ⟨p, hp, b', hb', rfl⟩ := hP₀ a ha
    obtain ⟨c, hc⟩ := hshift L (exists_fraction_of_adjoin_eq N (m • p)) b' hb'
    refine ⟨modular_matrix_intermediate_field_condition p, Finset.mem_image_of_mem _ hp, c, fun i => ?_⟩
    show (Φ (y' i) (dist_le_of_rare_residue_error N (m • (p + M • b'))) : ℂ) = c * Φ (y' i) (dist_le_of_rare_residue_error N (m • p))
    rw [hy', hy', ← hc (y i) (hy i)]
    congr 1
    funext l
    simp only [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast; simp only [h_loc_19003, h_loc_23855]; field_simp
  have exh_100 : 2 * ((2 ^ Fintype.card ι : ℕ) : ℝ) * (Module.finrank ℚ k : ℝ) *
      Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) < -Real.log ε := by
    have hs : 0 < exists_bounded_radical_certificate E J (mixed_monomial_coordinate ω) := by
      have h := h_loc_10146
      rw [quadratic_value_smul_eq_sq_mul] at h
      exact pos_of_mul_pos_right h (by positivity)
    have e1 : Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) =
        Real.log (2 * (M : ℝ) ^ Fintype.card ι + 1) + η := by
      rw [Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_exp]
      push_cast
      ring
    have e2 : -Real.log ε = (M : ℝ) ^ 2 / (90 * exists_bounded_radical_certificate E J (mixed_monomial_coordinate ω)) - Real.log 3 := by
      show -Real.log (3 * Real.exp (-1 / (90 * exists_bounded_radical_certificate E J ((1 / M : ℝ) • mixed_monomial_coordinate ω)))) = _
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, quadratic_value_smul_eq_sq_mul]
      field_simp
      ring
    rw [e1, e2]
    push_cast
    linarith
  have : Finite (K ≃ₐ[ℚ] K) := by
    have := AlgEquiv.fintype ℚ K
    infer_instance
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective (fun e => (e : (ι → ZMod (2 * N ^ 2)) → ι → ZMod (2 * N ^ 2)))
      fun _ _ h => LinearEquiv.ext (congr_fun h)
  obtain ⟨ξ, h_ne_zero_246, hξ⟩ := matrix_submodule_bound K (ι → ZMod (2 * N ^ 2)) 𝒢 (ι → ZMod (2 * N ^ 2))
    ((MonoidHom.fst _ _).comp 𝒢.subtype) S₀ w n (2 ^ Fintype.card ι) (Module.finrank ℚ k)
    (M ^ Fintype.card ι) Φ (Real.exp η) ε y' hstab hw ((residue_submodule_spec_1 ι).2 N hN) exists_weighted_homogeneous_monic_relation
    (Real.one_le_exp hD.nonneg) (by positivity) hint hconj h_loc_19729 house_zero_2 hP exh_100
  refine ⟨ξ, h_ne_zero_246, fun j a ha => ?_⟩
  have h := hξ (modular_matrix_intermediate_field_condition (M • a)) ⟨M • a, nsmul_mem ha M, rfl⟩ (j * M)
  have hx : modular_matrix_intermediate_field_condition (M • a) + (j * M) • w = dist_le_of_rare_residue_error N (m • M • a + (j * M * (2 * N' : ℕ)) • ω) := by
    show dist_le_of_rare_residue_error N (m • M • a) + (j * M) • dist_le_of_rare_residue_error N ((2 * N') • ω) = _
    rw [residue_reduction_add]
    congr 1
    rw [lattice_map_zsmul, projection_integer_smul, ← natCast_zsmul, ← mul_smul]
  rw [hx] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy']
  congr 2
  funext l
  simp only [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  push_cast; simp only [h_loc_19003, h_loc_23855]; field_simp; ring

end MatrixSubmoduleGeometry
