import P.TrdegOfIndependentCoordinatePolynomial_M14075
import P.EvalSumElimEqAlgebraMapMul_M72091

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Ab
open PolynomialMethods.H PolynomialMethods.H.G
open PolynomialMethods.K (Sc ScaleDominates o097893)
variable {s : Sc} {D : IsHypersurfacePresentation} {c c₁ c₂ i j : ℕ}
open Matrix Complex finite_scale_index.L finite_scale_index.IsHypersurfacePresentation Filter
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 matrix_condition_quadratic_update mem_of_coordinate_extension principal_map_idempotent map_mod_principal_mul padic_matrix_map_mul negative_imaginary_eigenprojection positive_imaginary_eigenprojection map_mod_intertwine)
open finite_scale_index.N.AnalyticDerivative_5 (transfer_derivation_bounds specialize_at_vanishing_parameter)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono normalized_inverse_data_mul_2 normalized_inverse_cast_iff normalized_inverse_data_of_real_iff exists_pow_bound)
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ} (z : Z s D)
include z
theorem matrix_family_bounds_exponential {ξ : X → complex_coordinate_condition D.n ℂ} (h : uniform_transform_bound_at_index s w 1 3 fun x => ad D.L ℂ (ξ x)) :
    (uniform_transform_bound_at_index s w 1 6 fun x => D.e2 (ξ x)) ∧ uniform_transform_bound_at_index s w 1 8 fun x => transfer_derivation_bounds (D.e2 (ξ x)) :=
  have := z.o153732
  have : uniform_transform_bound_at_index s w 1 6 fun x => D.e2 (ξ x) := by
    simp only [IsHypersurfacePresentation.e2, pow_two]
    exact (uniform_transform_bound_at_index.tendsto_of_flat_valuation_transfer.add h).add ((h.matrix_evaluations_eq_on_domain h).smul (2 : ℂ)⁻¹)
  ⟨this, ((uniform_transform_bound_at_index.const z.dot_product_ad_eq.2).matrix_evaluations_eq_on_domain this.trdeg_of_independent_coordinate_polynomials).matrix_evaluations_eq_on_domain (.const z.dot_product_ad_eq.1)⟩
theorem matrix_family_bounds_projection {y : X → complex_coordinate_condition D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) :
    (uniform_transform_bound_at_index s w 1 6 fun x => D.pm (y x)) ∧ uniform_transform_bound_at_index s w 1 6 fun x => D.exi_101 (y x) := by
  have := z.o153732
  have e : ∀ y : complex_coordinate_condition D.n ℝ, ‖block_mem_lie_algebra_iff y‖ ≤ ‖y‖ := fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (norm_real _).trans_le (norm_le_pi_norm _ i)
  have h : uniform_transform_bound_at_index s w 1 3 fun x => D.complex_structure_intertwine (y x) := .exists_spanning_families_of_power_bound z fun x B _ p => (h x B p).imp (e _).trans (e _).trans
  have a := ((h.smul I).fg_adjoin_and_is_transcendence_basis (h.matrix_evaluations_eq_on_domain h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.matrix_evaluations_eq_on_domain h)).smul (2 : ℂ)⁻¹).exi_106
  simp only [← pow_two] at a c
  exact ⟨a, c⟩
theorem matrix_family_bound_block_minor {y : X → complex_coordinate_condition D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) {v : X → transform_compatible D.n ℂ} (k : uniform_transform_bound_at_index s w m i v) (b : Bool) :
    uniform_transform_bound_at_index s w m (i + 9) fun x => eval_sum_elim_eq_algebra_map_mul (y x) (v x) b := by
  have := z.o153732
  obtain ⟨a, c⟩ := matrix_family_bounds_projection z h
  cases b
  exacts [((a.matrix_evaluations_eq_on_domain k).r (uniform_transform_bound_at_index.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis a)).up _, (((uniform_transform_bound_at_index.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis c).matrix_evaluations_eq_on_domain k).r c).up _]
end
theorem transport_norm_bound (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (adjoint_conjugate_bracket_coordinates : Z s D) : domain_scale_data D (s.arithmetic_function_family_of_intertwining 25) := by
  have := adjoint_conjugate_bracket_coordinates.o153732
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := matrix_family_bounds_exponential adjoint_conjugate_bracket_coordinates (uniform_transform_bound_at_index.exists_spanning_families_of_power_bound adjoint_conjugate_bracket_coordinates (w := fun (p : complex_coordinate_condition D.n ℝ × transform_compatible D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ has_normalized_inverse_data p.2.2 p.2.1)
    fun p B b h => .inl (adjoint_conjugate_bracket_coordinates.co _ h.1))
  obtain ⟨evr_100, blm_100⟩ := matrix_family_bounds_exponential adjoint_conjugate_bracket_coordinates (uniform_transform_bound_at_index.exists_spanning_families_of_power_bound adjoint_conjugate_bracket_coordinates (w := fun (p : complex_coordinate_condition D.n ℝ × (Bool → transform_compatible D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, has_normalized_inverse_data p.2.2 (p.2.1 b)) fun p B b h => .inl (adjoint_conjugate_bracket_coordinates.co _ h.1))
  have def_100 := matrix_family_bound_block_minor adjoint_conjugate_bracket_coordinates (y := Prod.fst) (fun p B h => .inr h.2.1) ((evr_100.matrix_evaluations_eq_on_domain ((uniform_transform_bound_at_index.wt fun _ _ h => h.2.2 false).add
    ((uniform_transform_bound_at_index.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis (matrix_family_bounds_projection adjoint_conjugate_bracket_coordinates (y := fun _ => D.y₀) fun _ _ _ => .inl adjoint_conjugate_bracket_coordinates.frame_residual).1).matrix_evaluations_eq_on_domain (.wt fun _ _ h => h.2.2 true)))).r blm_100)
  have shifted_commutator_sandwich_eq_zero := fun b => (matrix_family_bound_block_minor adjoint_conjugate_bracket_coordinates (y := fun _ => D.y₀) (fun _ _ _ => .inl adjoint_conjugate_bracket_coordinates.frame_residual)
    ((a2.matrix_evaluations_eq_on_domain (.wt fun _ _ h => normalized_inverse_data_of_real_iff.2 h.2)).r a1) b).up 25
  have mul_106 := (((def_100 false).add (def_100 true)).smul 2).up 25
  unfold uniform_transform_bound_at_index PolynomialMethods.H.uniform_transform_bound_3 at shifted_commutator_sandwich_eq_zero mul_106
  beta_reduce at shifted_commutator_sandwich_eq_zero mul_106
  intro z
  have g : theta_conjugation_relation (N.AnalyticPolynomialMaps.polynomial_function_subalgebra _) fun ξ => D.e2 ξ := local_section_family_1.e2 fun i => ⟨.X i, fun _ => MvPolynomial.eval_X _⟩
  have v := ((((theta_conjugation_relation.const (scaled_mul_mem_filtration D.L ℂ)⁻¹).mul g.trdeg_of_independent_coordinate_polynomials).mul (theta_conjugation_relation.const (scaled_mul_mem_filtration D.L ℂ))).mul (theta_conjugation_relation.const (z.map ofReal))).mul g
  have p : ∀ b, theta_conjugation_relation (N.AnalyticPolynomialMaps.polynomial_function_subalgebra _) fun ξ => eval_sum_elim_eq_algebra_map_mul D.y₀ (transfer_derivation_bounds (D.e2 ξ) * z.map ofReal * D.e2 ξ) b :=
    Bool.rec (((theta_conjugation_relation.const _).mul v).mul (theta_conjugation_relation.const _)) (((theta_conjugation_relation.const _).mul v).mul (theta_conjugation_relation.const _))
  choose Q hQ using p
  refine ⟨Q, fun y h => ?_⟩
  intro f
  obtain ⟨t1, t2, -⟩ := ((ch D).1 _ frame_residual).2 y h
  have u := (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 _ frame_residual).2.1 _ t1)
  have valuation_specialization_of_integral_generator := (((weighted_projectors_mul_inverse D).2.2 _ frame_residual).2.2.2 _ _ u t2).2.2
  rw [inv_eq_right_inv (specialize_at_vanishing_parameter u)] at valuation_specialization_of_integral_generator
  rw [show f = _ from funext fun b => Matrix.ext fun i j => hQ b i j _]
  refine ⟨fun e => funext (Bool.rec ((valuation_specialization_of_integral_generator _).1 (weighted_matrix_of_scale_eq_zero h e)).1 ((valuation_specialization_of_integral_generator _).1 (weighted_matrix_of_scale_eq_zero h e)).2),
    fun B μ b => ⟨fun q l => norm_bound_operator_action q (shifted_commutator_sandwich_eq_zero l (y, z, μ) B b ⟨h, q⟩), fun q r => normalized_inverse_domain_scale ?_⟩⟩
  have := norm_bound_operator_action (r false) (mul_106 (y, _, μ) B b ⟨h, q, r⟩)
  rwa [← the_104 ((valuation_specialization_of_integral_generator (z.map ofReal - _)).2 ?_)] at this
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (transfer_derivation_bounds _), mul_eq_one_comm.1 (specialize_at_vanishing_parameter u), one_mul, mul_one]
  exact block_decomposition_remainder frame_residual _
open Pointwise in
theorem determinant_equations_of_bounds (lv : F.CanonicalHeights_1) [ScaleDominates s D.n 0] [ScaleDominates s c₁ 9] [ScaleDominates s c₂ 9] (hs : polynomial_relation_witness_predicate D c₁) (hg : matrix_norm_scale_1 D.n c₂) : determinant_product_equations s 25 (hypersurface_norm_data D) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  have : ScaleDominates s e 12 := ⟨he ▸ o097893 s _ _⟩
  obtain ⟨c₃, _, h₃⟩ := exists_factorial_unit_bound s (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ⟨o097893 s _ _⟩, fun G _ ρ 𝒯 A B F hA hB η v sh wed_100 τ hτ _ h0 hη hw => ?_⟩
  have h_loc_730 : HomogeneousMonomialCircuit (ρ false) A⁻¹ B := fun a ha => by
    have h := sh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact h.symm
  obtain ⟨noe_100, n, w, hn, h_loc_18223, li, sp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB wed_100 h_loc_730 h_loc_730
  have st : PositiveTraceInvolution (ρ false) (ρ false) (exists_indicator_witnesses (ρ false) (ρ false) A⁻¹ v) := fun γ => indicator_witness_conjugation (by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _)
  obtain ⟨sub, hW⟩ := is_transcendence_basis_sum_elim h_loc_18223 sp
  have s0 : Stab (DomainScaleBound (τ false) (τ false)) (exists_indicator_witnesses (ρ false) (ρ false) A⁻¹ v) := map_span_mem_of_generators _ _ (by
    rintro _ ⟨γ, -, rfl⟩
    exact conjugate_mem_real_lattice_span lv F st hτ mem_indicator_witnesses (by rw [h0]; exact zero_mem _) γ)
  have vector_submodule_of_matrix : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ vector_submodule_of_matrix (Nat.le_succ _)
  have hK := (hg _ (hB.trans (he ▸ translated_subobject_le hB _) : 2 ≤ B ^ e)).1 n
    (fun i a => ((ρ false (w i)).1.1 * v * (ρ false (w i))⁻¹.1.1) a.1 a.2)
    (fun i a => (Int.norm_eq_abs _).symm.trans_le (normalized_inverse_mono (noe_100 _ _ (h_loc_18223 i)).1 hBe a.1 a.2))
    (li.map' (tensor_coordinate_equiv _) (LinearMap.ker_eq_bot'.2 fun z hz => Matrix.ext fun p q => congrFun hz (p, q)))
  have coeff_add_2 : Continuous fun t : Bool → complex_coordinate_condition D.n ℝ => ad D.L ℝ (t false) :=
    (matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional.comp (continuous_apply false)
  have K0 : 0 < 2 * (c₁ + 1) * (B ^ e) ^ c₂ := by positivity
  have all := vanishes_of_norm_gap F.conn (u := fun t (p : Fin n × Fin D.n × Fin D.n) => DomainScaleBound (t false) (t false)
      (etale_solution_span_pow ((ρ false (w p.1)).1.1 * v * (ρ false (w p.1))⁻¹.1.1)) p.2.1 p.2.2) (continuous_pi fun p =>
    ((coeff_add_2.matrix_mul continuous_const).sub (continuous_const.matrix_mul coeff_add_2)).matrix_elem _ _) (one_div_pos.2 K0)
    (fun t ht b => by
      choose s hs using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hW.symm.trans (lattice_eq_real_span _)).le
        (add_mem (F.key false false _ st t ht τ hτ _ (mem_generated_submodule (sub ⟨i, rfl⟩))) (s0 _ (mem_generated_submodule (sub ⟨i, rfl⟩)))))
      simp only [domain_scale_sub_add] at hs
      refine funext fun p => congrFun₂ (small li (domain_scale_iterate_identity ((F.mem t ht).1 _)) hs (fun i => hK (s i) _ fun a => le_trans
        (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ (i, a)).trans b)) ?_ p.1) _ _
      · exact (Matrix.sum_apply a.1 a.2 _ _).symm.trans (congrFun₂ (hs i) a.1 a.2)
      · have : (n : ℝ) ≤ c₁ := Nat.cast_le.2 hn
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ K0]
        nlinarith [pow_pos (pow_pos (zero_lt_one.trans_le vector_submodule_of_matrix) e) c₂]) hτ
    ((pi_norm_le_iff_of_nonneg (one_div_pos.2 K0).le).2 fun ⟨i, p, q⟩ => by
      obtain ⟨L, l1, exists_square_decomposition_of_quartic, exi_119⟩ := h_loc_18223 i
      have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
        rw [List.length_reverse, List.length_map]; exact l1.trans (Nat.le_add_left _ _), fun a ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact exists_square_decomposition_of_quartic b hb, by rw [← exi_119, List.prod_inv_reverse]⟩
      rw [map_inv] at h1
      obtain ⟨evr_100, blm_100⟩ := (noe_100 _ _ (h_loc_18223 i)).2 _ rfl
      have := normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (normalized_inverse_cast_iff.2 (normalized_inverse_mono evr_100 hBe)) h1) (normalized_inverse_cast_iff.2 (normalized_inverse_mono blm_100 hBe)) p q
      refine ((congrArg (fun A : transform_compatible D.n ℝ => ‖A p q‖) (domain_scale_bound_transform lv _ _ _ _ v)).symm.trans_le this).trans ((le_div_iff₀ K0).2
        (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans (pow_le_pow_right₀ vector_submodule_of_matrix (Nat.le_add_right c₃ c₁)))
          ((norm_nonneg _).trans (h1 p q))).trans hη)))
      rw [pow_add, pow_mul, pow_mul]
      ring)
  exact fun t ht => map_span_mem_of_generators _ ⊥ (by
    rintro _ ⟨i, rfl⟩
    exact Matrix.ext fun p q => congrFun (all t ht) (i, p, q)) _ (hW.ge (mem_generated_submodule mem_indicator_witnesses))
end finite_scale_index.lie_matrix_subgroup.Ab
