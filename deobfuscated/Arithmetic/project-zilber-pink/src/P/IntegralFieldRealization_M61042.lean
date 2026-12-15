import P.EqZeroOfOrthogonalBrackets_M56325
import P.ContDiffAndPolynomialOfLinearGenerator_M12430
import P.ExistsMaximalIdealOfValuation_M94415
import P.DifferentialHeightData_M07810

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex finite_scale_index.L finite_scale_index.BinaryPolynomial_1 Polynomial
open scoped Kronecker
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem map_mod_principal_compatibility {n : ℕ} (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {K : Type} [Field K] [CharZero K]
    (f : Matrix ι ι ℚ →ₐ[ℚ] Matrix κ κ ℚ) (f' : Matrix ι ι K →ₐ[K] Matrix κ κ K) (h : ∀ x, map_mod_principal K (f x) = f' (map_mod_principal K x))
    (x : complex_coordinate_condition n K) : matrix_lattice_of_coprime_level (f.toLinearMap ∘ₗ ρ) K x = f' (matrix_lattice_of_coprime_level ρ K x) := by
  simp only [matrix_lattice_of_coprime_level, Fintype.linearCombination_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (h _)
theorem free_algebra_lift_comp {X A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : X → A)
    (p : FreeAlgebra ℂ X) : FreeAlgebra.lift ℂ (fun x => f (g x)) p = f (FreeAlgebra.lift ℂ g p) :=
  AlgHom.congr_fun (FreeAlgebra.hom_ext (g := f.comp (FreeAlgebra.lift ℂ g)) (funext fun x => by simp)) p
abbrev valuation_bound_mapped_linear_sum (K : Type) [CommRing K] := det_linear_evaluations_eq_det_mul_det (Equiv.refl (ι × Fin 2)) K
theorem homogeneous_span_bound_of_nullstellensatz : ∃ i : Matrix (ι × Fin 2) (ι × Fin 2) ℚ, i * i = -1 ∧ iᵀ = -i ∧
    (∀ (K : Type) [Field K] [CharZero K] x, map_mod_principal K i * valuation_bound_mapped_linear_sum K x = valuation_bound_mapped_linear_sum K x * map_mod_principal K i) ∧
    ∀ (c : ℂ) x, (1 + c • map_mod_principal ℂ i) * valuation_bound_mapped_linear_sum ℂ x = 0 → x = 0 := by
  have q : ∀ (K : Type) [Field K] [CharZero K], map_mod_principal K ((1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0]) =
      (1 : Matrix ι ι K) ⊗ₖ map_mod_principal K !![0, -1; 1, 0] := fun K _ _ => by
    ext a b; by_cases h : a.1 = b.1 <;> simp [one_apply, h]
  have n : ∀ w : Matrix (Fin 2) (Fin 2) ℚ, (1 : Matrix ι ι ℚ) ⊗ₖ (-w) = -((1 : Matrix ι ι ℚ) ⊗ₖ w) := fun w => by ext; simp
  have d : ∀ (K : Type) [Field K] (x : Matrix ι ι K), valuation_bound_mapped_linear_sum K x = x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) := fun _ _ _ => rfl
  refine ⟨(1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0], ?_, ?_, fun K _ _ x => ?_, fun c x h => ?_⟩
  · rw [← mul_kronecker_mul, mul_one, ← one_kronecker_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [trace_ad_mul_ad_eq_dot_product, transpose_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [q, d, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  · rw [add_mul, one_mul, smul_mul_assoc, q, d, ← mul_kronecker_mul, one_mul, mul_one] at h
    ext a b
    simpa using congrFun (congrFun h (a, 0)) (b, 0)
end
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n}
structure IntegralFieldRealization (y : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
    (i S : Matrix ι ι ℚ) (J : Matrix ι ι ℝ) : Prop where
  inu_100 : D.ultrafilter_bounded U y
  inj : Set.InjOn ρ U
  exists_integral_commutator_expansion : ∀ x ∈ U, (ρ x)ᵀ * S + S * ρ x = 0 ∧ i * ρ x = ρ x * i ∧ ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  im : i * i = -1 ∧ iᵀ * S + S * i = 0
  complex_of_rooted_direction_system : J * J = -1 ∧ (-(map_mod_principal ℝ S * J)).PosDef ∧ ∀ x ∈ derivation_residue_set U, J * matrix_lattice_of_coprime_level ρ ℝ x - matrix_lattice_of_coprime_level ρ ℝ x * J = (2 : ℝ) • matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ y *ᵥ x)
  un : ∀ m (σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ), is_subalgebra_orbit_image y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • map_mod_principal ℂ i) *
    FreeAlgebra.lift ℂ (fun x : U => map_mod_principal ℂ (ρ x)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x))) p = 0
  mem : ∀ a ∈ derivation_residue_set U, y - a ∈ derivation_residue_set (D.exists_common_valuation_denominator U) → J ∈ Algebra.adjoin ℝ {matrix_lattice_of_coprime_level ρ ℝ a, map_mod_principal ℝ i}
theorem IntegralFieldRealization.exists_period_isogeny_data {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i S : Matrix ι ι ℚ}
    {J : Matrix ι ι ℝ} (h : IntegralFieldRealization y U ρ i S J) {G : ℕ} (E : NaturalMatrixEmbedding S G) :
    ∃ τ, SiegelGeometry.complex_of_rooted_direction_system τ = E.Ψ ℝ J ∧ PeriodIsogenyData y U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) τ (E.Ψ ℚ i) := by
  obtain ⟨τ, t1, t2⟩ := field_range_le_of_ratios_generate (by rw [← map_mul, h.complex_of_rooted_direction_system.1, map_neg, map_one]) (E.pos J h.complex_of_rooted_direction_system.2.1)
  have x := map_mod_principal_compatibility ρ _ _ (E.map ℝ)
  refine ⟨τ, t2, ⟨h.inu_100, t1, fun a b c d e => h.inj b d (E.inj ℚ e), fun a b => ⟨E.sp _ (h.exists_integral_commutator_expansion a b).1, fun c d => ?_⟩,
    matrix_lattice_of_coprime_level _ ℝ, matrix_extension_rat_cast _ ℝ, fun a b => ?_⟩, ⟨?_, E.sp _ h.im.2, fun a b => ?_⟩, fun m σ s ε p z => h.un m σ s ε p (E.inj ℂ ?_),
    fun a b c => ?_⟩
  · change E.Ψ ℚ _ = E.Ψ ℚ _ * E.Ψ ℚ _ - E.Ψ ℚ _ * E.Ψ ℚ _
    rw [(h.exists_integral_commutator_expansion a b).2.2 c d, map_sub, map_mul, map_mul]
  · rw [x, x, t2, ← map_mul, ← map_mul, ← map_sub, h.complex_of_rooted_direction_system.2.2 a b, map_smul]
  · rw [← map_mul, h.im.1, map_neg, map_one]
  · exact (map_mul _ _ _).symm.trans ((congrArg _ (h.exists_integral_commutator_expansion a b).2.1).trans (map_mul _ _ _))
  · rw [map_zero, map_mul, map_add, map_one, map_smul, ← free_algebra_lift_comp, ← z]
    simp only [← E.map]; rfl
  · rw [t2, show BinaryPolynomial_1.ext _ ℝ a = _ from x a, show SiegelGeometry.toR _ = _ from E.map ℝ i, ← Set.image_pair, ← AlgHom.map_adjoin]
    exact ⟨J, h.mem a b c, rfl⟩

theorem pre (w : polynomial_valuation_condition_2) (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) {𝔢 : RootCorootAxioms D.n} (h : padic_operator_condition y U 𝔢) : ∃ m ≤ (D.n + 1) ^ D.n,
    ∃ ρ, ∃ i S S' : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℚ, ∃ J, satisfies_polynomial_system_1 S ∧ Sᵀ = -S ∧ S' * S = 1 ∧ IntegralFieldRealization y U ρ i S J := by
  obtain ⟨-, t, -, -, m₀, σ₀, s₀, i₀⟩ := h
  obtain ⟨m, hm, ρ, v₀, s, c, u⟩ := exists_etale_algebra_of_polynomials (fun _ => analytic_matrix_data.ProjectiveCoordinates.fixed_of_rational_approximation a2) t
  have weighted_polynomial_degree : Set.InjOn (matrix_lattice_of_coprime_level ρ ℂ) (exists_uniform_bound_of_small_sq_integral U) := fun x a z b e => i₀ a b (by
    obtain ⟨f, k⟩ := u _ σ₀ s₀
    rw [← k x a, ← k z b]; exact congrArg f (Subtype.ext e))
  have d := ((lie_normalizer_reduction_1 D U y).2 t).2.1
  obtain ⟨H, p, hH⟩ := gram_form_eq_quadratic_of_sum t.1 d s weighted_polynomial_degree w c
  have ce : ∀ a, y - a ∈ derivation_residue_set (D.exists_common_valuation_denominator U) → ∀ x ∈ derivation_residue_set U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x := fun a b x e => by
    have := mem_centralizer_iff_ad_mul_vec_eq_zero.1 b x e
    rwa [ad_mul_vec_eq_neg_swap, neg_eq_zero, ad_sub_1, sub_mulVec, sub_eq_zero, eq_comm] at this
  obtain ⟨a, a1, a0⟩ := (count_le_succ_height_mul_pi D U y t.1).2.2.1
  obtain ⟨r, hr⟩ := adjoint_compatibility_of_pos_def t.1 d s weighted_polynomial_degree p hH a1 (ce a a0)
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := hr _ rfl
  obtain ⟨i, ist_101, ite_101, ite_102, fou_104⟩ := homogeneous_span_bound_of_nullstellensatz (ι := Fin m)
  have mollify_support_and_fderiv : ∀ (K : Type) [Field K] [CharZero K] (x : transform_compatible m ℚ), map_mod_principal K (valuation_bound_mapped_linear_sum ℚ x) = valuation_bound_mapped_linear_sum K (map_mod_principal K x) := fun K _ _ =>
    map_coordinate_derivative_equivariant _ _ Rat.cast_zero
  have real_coordinates := map_mod_principal_compatibility ρ _ _ (mollify_support_and_fderiv ℝ)
  have map_mul_epsilon_eq : valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ a * aeval (matrix_lattice_of_coprime_level ρ ℝ a * matrix_lattice_of_coprime_level ρ ℝ a) r) = valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ a) * aeval (valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ a) * valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ a)) r := by
    rw [map_mul, ← aeval_algHom_apply, map_mul]
  have jacobian_matrix_identity := fun x (k : x * matrix_lattice_of_coprime_level ρ ℝ a = matrix_lattice_of_coprime_level ρ ℝ a * x) => commute_odd_polynomial k r
  generalize matrix_lattice_of_coprime_level ρ ℝ a * aeval (matrix_lattice_of_coprime_level ρ ℝ a * matrix_lattice_of_coprime_level ρ ℝ a) r = j at derivation_coordinate_eq_sum deriv_eq_sub_base_value map_mul_epsilon_eq jacobian_matrix_identity
  obtain ⟨J, blo_104⟩ : ∃ J, J = valuation_bound_mapped_linear_sum ℝ j + (1 + valuation_bound_mapped_linear_sum ℝ j * valuation_bound_mapped_linear_sum ℝ j) * map_mod_principal ℝ i := ⟨_, rfl⟩
  have sq : J * J = -1 := blo_104 ▸ corrected_complex_structure_sq (ite_102 ℝ j) (by simpa only [map_mul, map_neg] using congrArg (valuation_bound_mapped_linear_sum ℝ) derivation_coordinate_eq_sum)
    (by rw [← map_mod_principal_mul, ist_101, ← map_rat_matrix_one ℝ]; exact Matrix.map_neg _ Rat.cast_neg _)
  have b : ∀ x ∈ derivation_residue_set U, J * valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ x) - valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ x) * J = (2 : ℝ) • valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ y *ᵥ x)) ∧
      valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ (affine_map_intertwines D.L y *ᵥ x)) * J = J * valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ x) := fun x e => by
    have e1 := ad_mem_of_mem_derivation_residue t.1.2.2 x e
    have e2 := ad_mem_of_mem_derivation_residue t.1.2.2 _ e1
    have spe_100 := ad_sq_eq_neg t.1.1 (x := ad D.L ℝ y *ᵥ x) ⟨x, rfl⟩
    obtain ⟨f1, f2⟩ := deriv_eq_sub_base_value _ ⟨e1, x, rfl⟩
    obtain ⟨map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := deriv_eq_sub_base_value _ ⟨e2, _, rfl⟩
    rw [spe_100, map_neg] at map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine
    have bracket_eq_zero_of_fixed := jacobian_matrix_identity _ (eq_comm.1 (sub_eq_zero.1 (by
      rw [← representation_bracket_eq_commutator s a1 (add_mem e e2), ce a a0 _ (add_mem e e2), mulVec_add, spe_100, add_neg_cancel, map_zero])))
    have := commutator_eq_twice_1 (j := valuation_bound_mapped_linear_sum ℝ j) (K := valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ (x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (Y := valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ y *ᵥ x)))
      (Z := valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (by rw [← map_mul, bracket_eq_zero_of_fixed, map_mul]) (ite_102 ℝ _) (ite_102 ℝ _) (by rw [← map_mul, f1])
      (by rw [← map_mul, f2, map_neg]) (by rw [← map_mul, map_ring_bifiltration_exp_mul_exp, map_neg]) (by rw [← map_mul, lie_bracket_matrix_intertwine, neg_neg])
    rwa [← blo_104, ← map_sub, ← map_sub, add_sub_cancel_right, ← two_smul ℝ, ← map_add, ← map_add, add_assoc, ← two_smul ℝ,
      ← affine_action_eq_add_double_ad] at this
  have h_loc_12339 : (map_mod_principal ℝ i)ᵀ = -map_mod_principal ℝ i := (congrArg (map_mod_principal ℝ) ite_101).trans (Matrix.map_neg _ Rat.cast_neg _)
  have h_loc_25182 : map_mod_principal ℝ i * J = J * map_mod_principal ℝ i := by
    have := ite_102 ℝ j
    rw [blo_104]; linear_combination (norm := noncomm_ring) this + (this * valuation_bound_mapped_linear_sum ℝ j + valuation_bound_mapped_linear_sum ℝ j * this) * map_mod_principal ℝ i
  obtain ⟨S, S', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351⟩ := cont_diff_and_polynomial_of_linear_generators (insert i (valuation_bound_mapped_linear_sum ℚ '' (ρ '' U))) (block_embedding_pos_def _ p) sq
    (blo_104 ▸ corrected_matrix_skew_adjoint (by
      rw [transpose_reindex_1, ← map_mul, ← map_mul, hH a a1, affine_action_eq_add_double_ad, ← ce a a0 a a1, ad_mul_vec_self_1, mulVec_zero, smul_zero, add_zero, map_neg,
        neg_add_cancel]) (by rw [h_loc_12339, neg_mul, ite_102, neg_add_cancel]) (ite_102 ℝ _) r map_mul_epsilon_eq)
    (by
      rintro _ (rfl | ⟨_, ⟨x, e, rfl⟩, rfl⟩)
      · rw [h_loc_12339, neg_mul, ← mul_assoc, ite_102, mul_assoc, h_loc_25182, mul_assoc, neg_add_cancel]
      · rw [mollify_support_and_fderiv, map_mod_principal, ← rational_lattice_map_cast, ← mul_assoc, transpose_reindex_1, ← map_mul, hH _ (rational_cast_mem_real_span e), map_neg, map_mul, neg_mul, mul_assoc,
          (b _ (rational_cast_mem_real_span e)).2, mul_assoc, neg_add_cancel])
    fun S k => by
      have k' : ∀ g ∈ insert i (valuation_bound_mapped_linear_sum ℚ '' (ρ '' U)), (map_mod_principal ℝ g)ᵀ * map_mod_principal ℝ S + map_mod_principal ℝ S * map_mod_principal ℝ g = 0 := fun g e => by
        have := congrArg (Rat.castHom ℝ).mapMatrix (k g e)
        rwa [map_add, map_mul, map_mul, map_zero] at this
      refine blo_104 ▸ corrected_matrix_skew_adjoint ?_ (k' i (.inl rfl)) (ite_102 ℝ _) r map_mul_epsilon_eq
      rw [← real_coordinates]
      exact (mul_vec_mem_of_generators (W := LinearMap.ker ((LinearMap.mulRight ℝ (map_mod_principal ℝ S) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap +
        LinearMap.mulLeft ℝ (map_mod_principal ℝ S)) ∘ₗ matrix_lattice_of_coprime_level _ ℝ))).2 (fun x e => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, rational_lattice_map_cast]; exact k' _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩)) a1
  have real_coordinate : Function.Injective (map_mod_principal (a := Fin m) (b := Fin m) ℝ) := Matrix.map_injective Rat.cast_injective
  refine ⟨m, hm, (valuation_bound_mapped_linear_sum ℚ).toLinearMap ∘ₗ ρ, i, S, S', J, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, t, fun x e z f o => ?_,
    fun x e => ⟨four_tuple_coordinates _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩), ite_102 ℚ _, fun z f => ?_⟩, ⟨ist_101, four_tuple_coordinates _ (.inl rfl)⟩,
    ⟨sq, h_loc_6351, fun x e => by rw [real_coordinates, real_coordinates, (b x e).1]⟩, fun m' σ o ε q k => ?_, fun a' e f => ?_⟩
  · have := weighted_polynomial_degree (block_mem_of_residue.2 (rational_cast_mem_real_span e)) (block_mem_of_residue.2 (rational_cast_mem_real_span f)) (by rw [complex_coordinates_of_rat, complex_coordinates_of_rat, matrix_extension_rat_cast, matrix_extension_rat_cast, block_embedding_injective _ (fun _ => 0) o])
    rw [complex_coordinates_of_rat, complex_coordinates_of_rat] at this
    exact funext fun l => Rat.cast_injective (congrFun this l)
  · change valuation_bound_mapped_linear_sum ℚ (ρ _) = valuation_bound_mapped_linear_sum ℚ (ρ x) * valuation_bound_mapped_linear_sum ℚ (ρ z) - valuation_bound_mapped_linear_sum ℚ (ρ z) * valuation_bound_mapped_linear_sum ℚ (ρ x)
    rw [← map_mul (valuation_bound_mapped_linear_sum ℚ), ← map_mul (valuation_bound_mapped_linear_sum ℚ), ← map_sub]
    have := representation_bracket_eq_commutator s (rational_cast_mem_real_span e) (rational_cast_mem_real_span f)
    rw [real_ad_rat, rational_lattice_map_cast, rational_lattice_map_cast, rational_lattice_map_cast, ← map_mod_principal_mul, ← map_mod_principal_mul, ← Matrix.map_sub _ Rat.cast_sub] at this
    rw [real_coordinate this]
  · obtain ⟨f, l⟩ := u _ σ o
    let g : U → Algebra.adjoin ℂ (matrix_lattice_of_coprime_level ρ ℂ '' exists_uniform_bound_of_small_sq_integral U) := fun x => ⟨_, Algebra.subset_adjoin ⟨_, block_mem_of_residue.2 (rational_cast_mem_real_span x.2), rfl⟩⟩
    have : FreeAlgebra.lift ℂ g q = 0 := Subtype.ext (fou_104 (ε • I) _ (by
      rw [← k, ← Subalgebra.val_apply, ← free_algebra_lift_comp, ← free_algebra_lift_comp]
      congr 3; ext1 x
      exact ((mollify_support_and_fderiv ℂ _).trans (congrArg _ ((congrArg _ (complex_coordinates_of_rat _)).trans (matrix_extension_rat_cast ρ ℂ _)).symm)).symm))
    rw [← map_zero f, ← this, ← free_algebra_lift_comp]
    simp only [g, l _ (block_mem_of_residue.2 (rational_cast_mem_real_span (Subtype.prop _)))]
  · obtain rfl : a' = a := sub_eq_zero.1 (eq_zero_of_orthogonal_brackets t.1 d (sub_mem e a1) fun x k _ _ => by
      rw [ad_skew_adjoint, ad_mul_vec_eq_neg_swap, ad_sub_1, sub_mulVec, ce a a0 x k, ce a' f x k]; simp)
    have h1 := Algebra.subset_adjoin (R := ℝ) (s := {valuation_bound_mapped_linear_sum ℝ (matrix_lattice_of_coprime_level ρ ℝ a'), map_mod_principal ℝ i}) (.inl rfl)
    have h2 := mul_mem h1 (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem h1 h1)) (aeval_mem_adjoin_singleton ℝ _ (p := r)))
    rw [real_coordinates, blo_104, map_mul_epsilon_eq]
    exact add_mem h2 (mul_mem (add_mem (one_mem _) (mul_mem h2 h2)) (Algebra.subset_adjoin (.inr rfl)))

theorem logarithmic_size_estimate (w : polynomial_valuation_condition_2) (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : prime_valuation_condition_2 := fun D => ⟨4 * ((D.n + 1) ^ D.n * 2),
  fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, p⟩ := pre w a2 count_le_succ_height_mul_pi lie_normalizer_reduction_1 h
    obtain ⟨E, -⟩ := exists_map_of_aeval_eq_zero_iff S S' map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le
    obtain ⟨τ, -, u⟩ := p.exists_period_isogeny_data E
    obtain ⟨r, c⟩ := exists_maximal_ideal_of_valuation U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩

end finite_scale_index.ClosedProjectiveEmbedding
