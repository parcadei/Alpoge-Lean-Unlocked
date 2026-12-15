import P.ExistsCombinedThetaData_M85176
import P.FinrankAdjoinLeCardOfGaloisLabels_M71608
import P.ExistsQuarticDuplicationMatrix_M76206

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition
open finite_scale_index finite_scale_index.L Matrix finite_scale_index.polynomial_differential_condition_15.K finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8 Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over TaggedMatrixPreservation)
section
variable {κ κ' : Type} {a a' a'' : κ → ℂ} {b b' c c' : κ' → ℂ}
theorem zero_free_polydisc_iff_ring_bifiltration : HomogeneousEliminationData a a' → HomogeneousEliminationData a' a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem field_range_le_of_ratios_generate : HomogeneousEliminationData a a' → HomogeneousEliminationData a' a'' → HomogeneousEliminationData a a'' := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem exists_factorial_unit_bound (h : HomogeneousEliminationData a a') (n : a ≠ 0) : a' ≠ 0 := let ⟨_, h, e⟩ := h; e ▸ smul_ne_zero h n
theorem homogeneous_elimination_of_weighted_matrix (n : a ≠ 0) (n' : a' ≠ 0) (h : ∀ i j, a i * a' j = a j * a' i) : HomogeneousEliminationData a a' := by
  obtain ⟨i, hi : a i ≠ 0⟩ := Function.ne_iff.1 n
  have e : a' = (a' i / a i) • a := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]; linear_combination h i j
  exact ⟨_, fun z => n' (by rw [e, z, zero_smul]), e⟩
theorem exists_homogeneous_elimination_triple (n : exists_combined_theta_data a b c ≠ 0) (h : HomogeneousEliminationData (exists_combined_theta_data a b c) (exists_combined_theta_data a' b' c')) : HomogeneousEliminationData a a' ∧ HomogeneousEliminationData b b' ∧ HomogeneousEliminationData c c' := by
  obtain ⟨⟨i, j, k⟩, u : a i * (b j * c k) ≠ 0⟩ := Function.ne_iff.1 n
  obtain ⟨t, t0, e⟩ := h
  replace e : ∀ i j k, a' i * (b' j * c' k) = t * (a i * (b j * c k)) := fun i j k => congrFun e (i, j, k)
  have v := (e i j k).trans_ne (mul_ne_zero t0 u)
  simp only [mul_ne_zero_iff] at u v
  obtain ⟨⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩, v1, v2, v3⟩ := And.intro u v
  refine ⟨⟨t * (b j * c k) / (b' j * c' k), by positivity, funext fun l => ?_⟩, ⟨t * (a i * c k) / (a' i * c' k), by positivity,
    funext fun l => ?_⟩, t * (a i * b j) / (a' i * b' j), by positivity, funext fun l => ?_⟩ <;>
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exacts [by linear_combination e l j k, by linear_combination e i l k, by linear_combination e i j l]
variable [Fintype κ] [Fintype κ']
theorem sum_sq_norm_inner_matrix_mul_vec_eq {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ * t ≤ C) : ‖a‖ * t ≤ C := by
  have e : ∀ x : ℝ, x * t = ‖t‖ * x := fun x => by rw [Real.norm_of_nonneg ht, mul_comm]
  rw [e, ← norm_smul]
  exact (pi_norm_le_iff_of_nonneg hC).2 fun i => (norm_smul t (a i)).trans_le (e _ ▸ h i)
theorem norm_product_le_tensor_norm : ‖a‖ * (‖b‖ * ‖c‖) ≤ ‖exists_combined_theta_data a b c‖ := by
  refine sum_sq_norm_inner_matrix_mul_vec_eq (by positivity) (norm_nonneg _) fun i => ?_
  rw [mul_left_comm]
  refine sum_sq_norm_inner_matrix_mul_vec_eq (by positivity) (norm_nonneg _) fun j => ?_
  rw [← mul_assoc, mul_comm]
  refine sum_sq_norm_inner_matrix_mul_vec_eq (by positivity) (norm_nonneg _) fun k => le_of_eq_of_le ?_ (norm_le_pi_norm (exists_combined_theta_data a b c) (i, j, k))
  simp only [exists_combined_theta_data, norm_mul]; ring
theorem tensor_dot_single [DecidableEq κ'] (i : κ') : exists_combined_theta_data a (Pi.single i 1) (Pi.single i 1) ⬝ᵥ exists_combined_theta_data a' b c = (a ⬝ᵥ a') * (b i * c i) := by
  rw [dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => (Finset.sum_eq_single (i, i) (fun p _ h => ?_) (by simp)).trans (by simp [exists_combined_theta_data, mul_assoc])
  obtain h | h := not_and_or.1 (mt Prod.ext_iff.2 h) <;> simp [exists_combined_theta_data, Pi.single_eq_of_ne h]
end
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {α : transform_compatible D.n ℚ} {M M' w w' r Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ}
theorem transcendence_data_of_level_multiple (E : TaggedMatrixPreservation D M w z Δ) (p : 0 < M') (d : M ∣ M') : BoundedTranscendenceData D M' w z :=
  ⟨fun i => orthogonal_decomposition_of_dvd (E.exists_valuation_comparison_family i) d, fun k f h => is_adjoint_weight_basis.analytic_line_restriction.entry_le_of_scaled_matrix (E.int M' k f p h)⟩
theorem bounded_transcendence_combine {κ κ' : Type} [Fintype κ] [Fintype κ'] {a : complex_coordinate_condition D.n ℝ → κ → ℂ} {b c : complex_coordinate_condition D.n ℝ → κ' → ℂ} (p : 0 < w) (ha : BoundedTranscendenceData D M w a)
    (hb : BoundedTranscendenceData D M w' b) (hc : BoundedTranscendenceData D M w' c) : BoundedTranscendenceData D M (w + (w' + w')) fun x => exists_combined_theta_data (a x) (b x) (c x) := by
  refine ⟨fun i => tripotent_decomposition_mul (ha.1 _) (tripotent_decomposition_mul (hb.1 _) (hc.1 _)), fun k f h => ?_⟩
  obtain ⟨⟨C₁, h1⟩, ⟨C₂, h2⟩, C₃, h3⟩ := And.intro (ha.2 _ _ (orthogonal_decomposition_pow h w)) (And.intro (hb.2 _ _ (orthogonal_decomposition_pow h w')) (hc.2 _ _ (orthogonal_decomposition_pow h w')))
  refine ⟨|C₁| * (|C₂| * |C₃|) + 1, fun y hy => le_of_pow_le_pow_left₀ (n := w + (w' + w')) (by omega) (by positivity) ?_⟩
  have u : ∀ {s C t : ℝ}, s ≤ C * t → 0 ≤ t → s ≤ |C| * t := fun h t => h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) t)
  have shifted_commutator_sandwich_eq_zero := u (h1 y hy) (by positivity)
  have mul_106 := u (h2 y hy) (by positivity)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := u (h3 y hy) (by positivity)
  rw [norm_pow] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  rw [mul_pow, ← pow_mul, mul_comm k, pow_add ‖f y‖, pow_add ‖f y‖]
  generalize (w + (w' + w')) * k = n at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  calc _ ≤ |C₁| * ‖a y‖ ^ n * (|C₂| * ‖b y‖ ^ n * (|C₃| * ‖c y‖ ^ n)) := by gcongr
    _ = |C₁| * (|C₂| * |C₃|) * (‖a y‖ * (‖b y‖ * ‖c y‖)) ^ n := by ring
    _ ≤ _ := mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by omega)))
      (pow_le_pow_left₀ (by positivity) norm_product_le_tensor_norm n) (by positivity) (by positivity)
theorem exists_torus_element_of_intertwining {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {p : ℂ → Prop} (h : ¬p 1) {u : V} (e : T u = u)
    (m : u ∈ ⨆ l, ⨆ _ : p l, T.eigenspace l) : u = 0 := by
  have l : (⨆ l, ⨆ _ : p l, T.eigenspace l) ≤ ⨆ l, ⨆ _ : l ≠ 1, T.eigenspace l := biSup_mono fun l a b => h (b ▸ a)
  exact Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep 1) u (Module.End.mem_eigenspace_iff.2 (e.trans (one_smul _ _).symm)) (l m)
theorem complex_adjoint_formula {v : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (vp : v ∈ D.pp y) : D.pm y *ᵥ block_mem_lie_algebra_iff v = (2 : ℂ)⁻¹ • (Complex.I • block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ v) + block_mem_lie_algebra_iff v) := by
  have e : block_mem_lie_algebra_iff (-v) = -block_mem_lie_algebra_iff v := funext fun _ => Complex.ofReal_neg _
  rw [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ← complexify_mul_vec_1, ← complexify_mul_vec_1, ad_sq_eq_neg hy vp, e, sub_neg_eq_add]
theorem commuting_period_relation (gp : polynomial_differentiation_condition_1.prime_power_residue_ring) (N : rational_matrix_point_condition D y α) (hy : y ∈ D.X) (hx : x ∈ D.X) (e : aeval_eq_zero_iff_of_prime_relation α x = x) : x = y := by
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, O, π, -, p1, le⟩ := N
  obtain ⟨v, vp, ex, h⟩ := ((gp D).2.2.2.2 y hy).2.2.1 x hx
  replace h : exists_positive_trace_ratio α *ᵥ v = v := h (exists_positive_trace_ratio α) ((gp D).2.2.1 (exists_positive_trace_ratio α) g2).1 e lift_compatibility_of_intertwining
  have h2 : exists_positive_trace_ratio α *ᵥ ad D.L ℝ y *ᵥ v = ad D.L ℝ y *ᵥ v := by
    rw [mulVec_mulVec, hom_intertwines_ad g1.1.2.2, show exists_positive_trace_ratio α *ᵥ y = y from lift_compatibility_of_intertwining, ← mulVec_mulVec, h]
  have m := le (LinearMap.mem_range_self _ (block_mem_lie_algebra_iff v))
  rw [mulVecLin_apply, complex_adjoint_formula hy vp] at m
  generalize ad D.L ℝ y *ᵥ v = u at h2 m
  have k : ∀ a, exists_positive_trace_ratio α *ᵥ a = a → (analytic_matrix_data.intermediate_field_of_polynomial_hypotheses D α).mulVecLin (block_mem_lie_algebra_iff a) = block_mem_lie_algebra_iff a := fun a h => (complexify_mul_vec_1 (exists_positive_trace_ratio α) a).symm.trans (congrArg block_mem_lie_algebra_iff h)
  have z := exists_torus_element_of_intertwining (fun a => p1.ne (a.symm.trans (map_one _))) (by rw [map_smul, map_add, map_smul, k u h2, k v h]) m
  have v0 : v = 0 := funext fun i => by
    have : Complex.I * (u i : ℂ) + (v i : ℂ) = 0 := congrFun ((smul_eq_zero.1 z).resolve_left (by norm_num)) i
    simpa using congrArg Complex.re this
  rw [ex, v0, ad_zero_2, NormedSpace.exp_zero, one_mulVec]

theorem polynomial_relation_of_matrix_continuity : multivariate_polynomial_property_11 := fun exists_integral_commutator_expansion gp etale_solution_iff derivative_in_chart D M w r z z' Δ M₁ w₁ r₁ z₁ Δ₁ α y hy E E₁ N exists_monic_division_degree_bound dl dependent_pair_germ_bound => by
  classical
  obtain ⟨-, M0, d3, wei_121, -⟩ := E₁.pos
  have derivative_transformed_section := bounded_transcendence_combine wei_121 (transcendence_data_of_level_multiple E₁ M0 dvd_rfl) (transcendence_data_of_level_multiple E M0 exists_monic_division_degree_bound) dl
  obtain ⟨nz, -, polynomial_action_on_eigenvector⟩ := etale_solution_iff D M₁ _ _ _ M0 d3 (by omega) derivative_transformed_section
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, c⟩ := polynomial_differential_condition_15.K.ex exists_integral_commutator_expansion hβ
  have exi_119 : ∀ {M}, 3 ∣ M → D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 3 := fun d =>
    Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  refine ⟨derivative_transformed_section, fun p₁ p bracket_quadratic_form_le q => ?_⟩
  obtain ⟨a, a0, differential_system_pairing⟩ := E₁.exists_nilpotent_stabilizer y hy
  obtain ⟨i, hi : p i ≠ 0⟩ := Function.ne_iff.1 (exists_factorial_unit_bound q (ne_zero_of_order_eq_one E hy))
  have n0 : 0 < ‖(a ⬝ᵥ p₁) * (p i * p i)‖ := norm_pos_iff.2 (mul_ne_zero (by
    obtain ⟨s, s0, rfl⟩ := bracket_quadratic_form_le
    rw [dotProduct_smul]; exact mul_ne_zero s0 a0) (mul_ne_zero hi hi))
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt n0 ‖exists_combined_theta_data p₁ p p‖
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := differential_system_pairing ε ε0
  have U : ∀ᶠ x in 𝓝 y, x ∈ D.X → ∀ γ ∈ D.norm_kronecker_eq_mul 3, aeval_eq_zero_iff_of_prime_relation α x = arithmeticAction_1 γ x → γ = 1 := ((continuous_id.prodMk
    (continuous_const.matrix_mulVec continuous_id : Continuous (aeval_eq_zero_iff_of_prime_relation α))).tendsto' y (y, y) (Prod.ext rfl N.2.2.1)).eventually (derivative_in_chart D y hy)
  have V := mul_106.eventually_forall_of_forall_eventually (x₀ := (p₁, p)) (P := fun q x => x ∈ D.X → HomogeneousEliminationData (z₁ x) q.1 → ∃ γ ∈ D.norm_kronecker_eq_mul M₁,
      arithmeticAction_1 γ x ∈ D.X → ∀ γ' ∈ D.norm_kronecker_eq_mul 3, aeval_eq_zero_iff_of_prime_relation α (arithmeticAction_1 γ x) = arithmeticAction_1 γ' (arithmeticAction_1 γ x) → γ' = 1) fun x hx => by
    by_cases h : HomogeneousEliminationData (z₁ x) p₁
    · obtain ⟨γ, g, e⟩ := E₁.sep x (shifted_commutator_sandwich_eq_zero hx) y hy (field_range_le_of_ratios_generate h (zero_free_polydisc_iff_ring_bifiltration bracket_quadratic_form_le))
      exact (((continuous_const.matrix_mulVec continuous_snd : Continuous fun t : _ × _ => arithmeticAction_1 γ t.2).tendsto' ((p₁, p), x) y e.symm).eventually U).mono
        fun t u _ _ => ⟨γ, g, u⟩
    · obtain ⟨j, l, ne⟩ : ∃ j l, z₁ x j * p₁ l - z₁ x l * p₁ j ≠ 0 := by_contra fun n =>
        h (homogeneous_elimination_of_weighted_matrix (ne_zero_of_order_eq_one E₁ (shifted_commutator_sandwich_eq_zero hx)) (exists_factorial_unit_bound bracket_quadratic_form_le (ne_zero_of_order_eq_one E₁ hy)) fun j l => by_contra fun m => n ⟨j, l, sub_ne_zero.2 m⟩)
      have matrix_reduction_of_auxiliary_bounds : ∀ j l, ContinuousWithinAt (fun t : ((Fin r₁ → ℂ) × (Fin r → ℂ)) × complex_coordinate_condition D.n ℝ => z₁ t.2 j * t.1.1 l) {t | t.2 ∈ D.X} ((p₁, p), x) :=
        fun j l => ContinuousWithinAt.mul (f := fun t : _ × _ => z₁ t.2 j) (g := fun t : ((Fin r₁ → ℂ) × _) × _ => t.1.1 l)
          (ContinuousWithinAt.comp (g := fun x => z₁ x j) (f := Prod.snd) (x := ((p₁, p), x)) (c.continuous_at_gram_of_coordinates (E₁.exists_valuation_comparison_family j).1.1 x (shifted_commutator_sandwich_eq_zero hx))
            continuousWithinAt_snd fun _ => id) (Continuous.continuousWithinAt (by fun_prop))
      refine (eventually_nhdsWithin_iff.1 (((matrix_reduction_of_auxiliary_bounds j l).sub (matrix_reduction_of_auxiliary_bounds l j)).tendsto.eventually_ne ne)).mono fun t u m ⟨s, _, e⟩ => (u m ?_).elim
      change z₁ t.2 j * t.1.1 l - z₁ t.2 l * t.1.1 j = 0
      rw [show t.1.1 = s • z₁ t.2 from e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have W : ∀ᶠ t : (Fin r₁ → ℂ) × (Fin r → ℂ) in 𝓝 (p₁, p), ‖exists_combined_theta_data t.1 t.2 t.2‖ * ε < ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖ :=
    (isOpen_lt (f := fun t : (Fin r₁ → ℂ) × (Fin r → ℂ) => ‖exists_combined_theta_data t.1 t.2 t.2‖ * ε) (g := fun t => ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖)
      (by unfold exists_combined_theta_data; fun_prop) (by fun_prop)).mem_nhds hε
  filter_upwards [V, W] with t v u projective_line_zero_count
  obtain ⟨x, hx, pa⟩ := polynomial_action_on_eigenvector (exists_combined_theta_data a (Pi.single i 1) (Pi.single i 1)) _ ε K shifted_commutator_sandwich_eq_zero mul_106 (fun x hx => by
    rw [tensor_dot_single, norm_mul, norm_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left norm_product_le_tensor_norm ε0.le)
    rw [← mul_assoc ε]
    gcongr
    exacts [ad_mul_vec_eq_inclusion_mul_ad_mul_projection x hx, norm_le_pi_norm _ i, norm_le_pi_norm _ i]) projective_line_zero_count (by rwa [tensor_dot_single, mul_comm ε])
  obtain ⟨γ, g, v⟩ := v x hx (shifted_commutator_sandwich_eq_zero hx) (exists_homogeneous_elimination_triple (nz x (shifted_commutator_sandwich_eq_zero hx)) pa).1
  have m := analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (exi_119 d3 g)) (shifted_commutator_sandwich_eq_zero hx)
  have e : exists_combined_theta_data _ _ _ = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) x ^ _ • exists_combined_theta_data _ _ _ := funext fun o => (derivative_transformed_section.1 o).2 γ g x (shifted_commutator_sandwich_eq_zero hx)
  obtain ⟨evr_100, blm_100, def_100⟩ := exists_homogeneous_elimination_triple (nz _ m) (field_range_le_of_ratios_generate (zero_free_polydisc_iff_ring_bifiltration ⟨_, fun h => nz _ m (by rw [e, h, zero_smul]), e⟩) pa)
  obtain ⟨γ', g', e'⟩ := E.sep _ m _ (N.1.1.2.2.2 _ m) (field_range_le_of_ratios_generate blm_100 (zero_free_polydisc_iff_ring_bifiltration (field_range_le_of_ratios_generate (dependent_pair_germ_bound _ m) def_100)))
  have := commuting_period_relation gp N hy m (by rw [show aeval_eq_zero_iff_of_prime_relation α _ = _ from e', v m γ' (exi_119 E.pos.2.2.1 g') e']; exact (congrArg (· *ᵥ _) matrix_lift_one).trans (one_mulVec _))
  exact this ▸ ⟨evr_100, blm_100⟩

end PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition
