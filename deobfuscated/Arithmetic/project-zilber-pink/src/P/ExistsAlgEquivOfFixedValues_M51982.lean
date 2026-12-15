import P.LocalModelCompatibility_M34731
import P.OrthogonalTripotentDecomposition_M23159
import P.ArithmeticAction_M89826
import P.GradedWittAction_M80413
import P.ExistsAnalyticInverseAdd_M87768
import P.ExistsResidueSpecialization_M30391

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is)
open valuation_polynomial_data_1.CompatibleLevelOperators (local_inclusion_injective eq_of_agree_on_eigenvectors rho_mul_apply ext_apply_inclusion ideal_tuple_condition_action total_degree_mul_le_of_add_le total_degree_pow_le_of_mul_le algebra_map_mem_level_zero recursive_weight_bound_map weight_eq_monomial recursive_coeff_mem_1)
namespace exists_minor_with_bounded_coordinates_1
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ε : m.κ ≃ Fin (C.r 3)} {W : LocalEvaluationField D C s K}
  {ψ : W.F ≃+* T.F} {σ : ℂ ≃+* ℂ} {y y' x x' : complex_coordinate_condition D.n ℝ} {u v : ℕ → transform_compatible D.n ℤ} {M : ℕ} {a b : W.F} {z w : ℂ}
theorem rational_bound_of_scaled_adjoint_pair (m₀ : C.GaloisLevelCompatibility σ y y' u) (mk : C.GaloisLevelCompatibility σ x x' v) (l : ThresholdIndexedPath M) (c : ConjugatePeriodLattice M (v M) (u M)) {L : ℕ} (p : 0 < L) :
    ∃ γ ∈ D.norm_kronecker_eq_mul M, ∃ w, C.GaloisLevelCompatibility σ (arithmeticAction_1 γ x) x' w ∧ ConjugatePeriodLattice L (w L) (u L) := by
  obtain ⟨u', mu, valuation_int_eq_one_of_not_dvd_1⟩ := exi_104 m₀
  obtain ⟨v', mv, exists_uniform_adjoint_residual_bound⟩ := exi_104 mk
  have t := mul_pos l.1 p
  obtain ⟨x₁, w', h_arg_6387, c'⟩ := exists_compatible_conjugate_point mu t (l.2.mul_right L) (C.wf _ _ _ _ mk).2.1
  obtain ⟨γ, lift_compatibility_of_intertwining, rfl, h_loc_7326⟩ := exists_action_and_conjugate_lattices mv h_arg_6387
  obtain ⟨w, monodromy_sup, differential_subsystem_condition⟩ := exi_104 h_arg_6387
  refine ⟨γ, mem_congruence_image_iff.2 ⟨(mem_congruence_image_iff.1 lift_compatibility_of_intertwining).1, local_conjugacy_of_period_lattice.2 ?_⟩, w, monodromy_sup, local_conjugacy_of_period_lattice.2 ?_⟩
  · rw [← mul_one (r M γ.1), ← (exists_uniform_adjoint_residual_bound M l.1).1, ← mul_assoc, ← map_mul, ← local_conjugacy_of_period_lattice.1 (h_loc_7326 M l.1), local_conjugacy_of_period_lattice.1 c,
      local_conjugacy_of_period_lattice.1 (exists_prime_le_of_derivative_det_not_mem h_arg_6387 mu t (dvd_mul_right M L) c'), (valuation_int_eq_one_of_not_dvd_1 M l.1).1, map_one]
  · rw [← mul_one (r L (w L)), ← (valuation_int_eq_one_of_not_dvd_1 L p).1, ← mul_assoc, ← local_conjugacy_of_period_lattice.1 (exists_prime_le_of_derivative_det_not_mem h_arg_6387 mu t (dvd_mul_left L M) c'), (differential_subsystem_condition L p).1, one_mul]
theorem integral_matrix_value_unique (h : W.IntegralMatrixHypotheses y a z) (h' : W.IntegralMatrixHypotheses y a w) : z = w := h.2.choose_spec.symm.trans h'.2.choose_spec
theorem eval_aeval_sum_option (h : W.IntegralMatrixHypotheses y a z) (h' : W.IntegralMatrixHypotheses y b w) : W.IntegralMatrixHypotheses y (a - b) (z - w) := by
  obtain ⟨t, p, rfl⟩ := h
  obtain ⟨-, q, rfl⟩ := h'
  exact ⟨t, sub_mem p q, map_sub (W.ev y) ⟨a, p⟩ ⟨b, q⟩⟩
theorem mem_arithmetic_family_iff : a ∈ W.Ari_100 M ↔ ∀ γ ∈ D.norm_kronecker_eq_mul M, W.π (pairing_condition_of_abs_det_le γ.1) a = a := by
  simp only [LocalEvaluationField.Ari_100, Subring.mem_iInf]
  rfl
theorem mat_inv (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])).symm
theorem lift {Φ : T.R ≃+* T.R} (h : ∀ j f, T.ideal_tuple_condition j f → T.ideal_tuple_condition j (Φ f)) : ∃ Ψ : W.F ≃+* W.F, ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)) := by
  have h' : ∀ j f, T.ideal_tuple_condition j f → T.ideal_tuple_condition j (Φ.symm f) := fun j f d => by
    have := congrArg (·.coeff j) (recursive_weight_bound_map Φ.toRingHom h (Φ.symm f))
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, weight_eq_monomial d, Polynomial.coeff_monomial_same,
      Polynomial.coeff_map] at this
    rw [(RingEquiv.symm_apply_eq _).2 this]
    exact recursive_coeff_mem_1 _ j
  refine exists_residue_specialization (T.φ.comp ψ.toRingHom) (T.ext Φ) (fun a => ?_) fun a => ?_ <;>
    obtain ⟨j, f, g, transfer_definable_iff_from_distinguished_model, dg, e⟩ := (T.mem_range_iff_exists_quotient _).1 ⟨ψ a, rfl⟩
  · obtain ⟨b, q⟩ := (T.mem_range_iff_exists_quotient _).2 ⟨j, _, _, h j f transfer_definable_iff_from_distinguished_model, h j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ (ψ.symm b)) = T.ext Φ (T.φ (ψ a)) by rw [ψ.apply_symm_apply, q, e, map_div₀, ext_apply_inclusion, ext_apply_inclusion]⟩
  · obtain ⟨b, q⟩ := (T.mem_range_iff_exists_quotient _).2 ⟨j, _, _, h' j f transfer_definable_iff_from_distinguished_model, h' j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ a) = T.ext Φ (T.φ (ψ (ψ.symm b))) by
      rw [ψ.apply_symm_apply, q, e, map_div₀, ext_apply_inclusion, ext_apply_inclusion, Φ.apply_symm_apply, Φ.apply_symm_apply]⟩
variable (o) in
def graded_family_equivariance (C : D.LevelIndexedCoordinateFamily) (σ : ℂ ≃+* ℂ) (u : ℕ → transform_compatible D.n ℤ) (Φ : T.R ≃+* T.R) : Prop := ∀ N (A : Subgroup T.G), 0 < N →
  (∀ g, ∀ γ ∈ D.norm_kronecker_eq_mul N, 1 * o.mat g = pairing_condition_of_abs_det_le γ.1 * 1 → g ∈ A) → ∀ x x' v, C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials 1 (o.pr x)) (trdeg_of_independent_coordinate_polynomials 1 (o.pr x')) v →
    ConjugatePeriodLattice (3 * N) (v (3 * N)) (u (3 * N)) → ∃ s : ℂˣ, T.orbit_approximation σ Φ A x (s • x')
variable (tendsto_coeff_sum_smul : LocalModelCompatibility o m ε W ψ)
include tendsto_coeff_sum_smul
theorem prime_level_binary_polynomial_condition (h : a ∈ W.Ari_100 M) {G : T.G} {γ} (g : γ ∈ D.norm_kronecker_eq_mul M) (e : o.mat G = pairing_condition_of_abs_det_le γ.1) :
    T.ext (T.ρ G).toRingEquiv (T.φ (ψ a)) = T.φ (ψ a) := by
  have p := tendsto_coeff_sum_smul.pi G⁻¹ a
  rw [inv_inv, mat_inv, e, matrix_mul_inv_and_inv_mul, mem_arithmetic_family_iff.1 h _ (inv_mem g)] at p
  exact p.symm
variable {Φ : T.R ≃+* T.R} {Ψ : W.F ≃+* W.F} (m₀ : C.GaloisLevelCompatibility σ y y' u) (hd : ∀ j f, T.ideal_tuple_condition j f → T.ideal_tuple_condition j (Φ f)) (mv : graded_family_equivariance o C σ u Φ)
  (hΨ : ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)))
include m₀ hd mv hΨ
theorem exists_alg_equiv_of_fixed_values (l : ThresholdIndexedPath M) (h : a ∈ W.Ari_100 M) : W.RationalAndLocalMatrixData σ M (u M) a (Ψ a) := fun x x' v z mk c ev => by
  obtain ⟨X, rfl⟩ := o.im.1.ge ev.1
  obtain ⟨X', rfl⟩ := o.im.1.ge (C.wf _ _ _ _ mk).2.1
  obtain ⟨j, f, -, g, -, transfer_definable_iff_from_distinguished_model, dg, symmetric_shear_conjugation, e1, e2⟩ := (tendsto_coeff_sum_smul.ev X a z).1 ev
  obtain ⟨A₁, def_101, a1⟩ := T.exists_finite_valuation_neighborhood f
  obtain ⟨A₂, ist_100, a2⟩ := T.exists_finite_valuation_neighborhood g
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := (o.op _).1 ((T.up _ def_101).2.1 _ ist_100)
  obtain ⟨γ, exists_congruent_lift_of_small_coordinates, w, monodromy_sup, bounded_weighted_family_estimate⟩ := rational_bound_of_scaled_adjoint_pair m₀ mk l c (mul_pos three_pos is_compatible_lie_extension)
  obtain ⟨G, hG⟩ := (o.inj.2 _).2 ⟨1, exists_intertwining_congruence_element exists_congruent_lift_of_small_coordinates⟩
  obtain ⟨t, ht⟩ := mv N ((A₁ ⊓ A₂).comap (MulAut.conj G⁻¹).toMonoidHom) is_compatible_lie_extension (fun h δ mollify_support_and_fderiv e => by
    obtain ⟨δ', h_loc_9589, e'⟩ := exists_conjugate_of_deeper_level (M := N) (exists_intertwining_congruence_element exists_congruent_lift_of_small_coordinates) (δ := δ) (by rwa [one_pow, mul_one])
    rw [one_mul, mul_one] at e
    exact hN (G⁻¹ * h * G⁻¹⁻¹) δ' h_loc_9589 (by rw [inv_inv, map_mul, map_mul, e', mat_inv, hG, e])) (G • X) X' w
      (by rwa [trace_one_ne_zero_of_finite_extension, trace_one_ne_zero_of_finite_extension, o.eqv, hG, matrix_action_eq_arithmetic_action]) bounded_weighted_family_estimate
  have k : ∀ f, (∀ h ∈ A₁ ⊓ A₂, T.ρ h f = f) → T.ev (t • X') (Φ (T.ρ G f)) = σ (T.ev X f) := fun f hf => (ht _ fun h q => by
    conv_rhs => rw [← hf (G⁻¹ * h * G⁻¹⁻¹) q, ← rho_mul_apply, inv_inv, mul_assoc, mul_inv_cancel_left, rho_mul_apply]).trans (by rw [T.eval_smul_transform])
  have bot : ∀ f, f ∈ T.exists_base_coordinates_of_galois_stable_line ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  rw [(o.im.2 X' (t • X')).2 ⟨t, rfl⟩]
  refine (tendsto_coeff_sum_smul.ev _ _ _).2 ⟨j, Φ (T.ρ G f), bot _, Φ (T.ρ G g), bot _, hd _ _ (ideal_tuple_condition_action transfer_definable_iff_from_distinguished_model), hd _ _ (ideal_tuple_condition_action dg), ?_, ?_, ?_⟩
  · rw [k g fun h q => a2 h q.2]
    exact (map_ne_zero σ).2 symmetric_shear_conjugation
  · have := congrArg (T.ext (T.ρ G).toRingEquiv) e1
    rw [map_mul, prime_level_binary_polynomial_condition tendsto_coeff_sum_smul h exists_congruent_lift_of_small_coordinates hG, ext_apply_inclusion, ext_apply_inclusion] at this
    rw [hΨ, ← ext_apply_inclusion, ← ext_apply_inclusion, ← map_mul]
    exact congrArg _ this
  · rw [k g fun h q => a2 h q.2, k f fun h q => a1 h q.1, ← map_mul, e2]
omit m₀ hd mv hΨ
theorem orthogonal_relation_expansion (exists_rational_intertwiner_of_weight_vanishing : integer_exponent_data.analytic_differential_condition_101) (l : ThresholdIndexedPath M) (h : a ∈ W.Ari_100 M) : ∃ A : Finset Alg_100, ∀ {σ : ℂ ≃+* ℂ} {y y' u Φ} {Ψ : W.F ≃+* W.F},
    (∀ c ∈ A, σ c = c) → σ (C.ζ M) = C.ζ M → C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) 1 → (∀ j f, T.ideal_tuple_condition j f → T.ideal_tuple_condition j (Φ f)) → graded_family_equivariance o C σ u Φ →
      (∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a))) → Ψ a = a := by
  classical
  obtain ⟨j, f₀, g₀, transfer_definable_iff_from_distinguished_model, dg, e⟩ := (T.mem_range_iff_exists_quotient _).1 ⟨ψ a, rfl⟩
  obtain rfl | symmetric_shear_conjugation := eq_or_ne g₀ 0
  · rw [map_zero, div_zero, map_eq_zero, map_eq_zero] at e
    exact ⟨∅, fun _ _ _ _ _ _ _ => by rw [e, map_zero]⟩
  let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D.norm_kronecker_eq_mul M, 1 * o.mat g = pairing_condition_of_abs_det_le γ.1 * 1}, fun ⟨γ, p, q⟩ ⟨δ, p', q'⟩ => ⟨γ * δ, mul_mem p p', by
    rw [one_mul, mul_one] at *
    rw [map_mul, q, q', matrix_cast_mul_1]⟩⟩, 1, one_mem _, by rw [map_one, Units.val_one, det_bound_one]⟩, fun ⟨γ, p, q⟩ => ⟨γ⁻¹, inv_mem p, by
    rw [one_mul, mul_one] at *
    rw [mat_inv, q, matrix_mul_inv_and_inv_mul]⟩⟩
  obtain ⟨w, wt⟩ := (C.base M l.1 l.2).1.full
  obtain ⟨b, c, evr_100, blm_100⟩ := exists_rational_intertwiner_of_weight_vanishing T D D o 1 C 3 m M w ⟨1, orbit_approximation_even_scale⟩ three_pos dvd_rfl tendsto_coeff_sum_smul.is.1 l.1 l.2 wt A fun _ => Iff.rfl
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero wt.1.ne'
  obtain ⟨ι, _, G, ⟨i₀, hi⟩, n⟩ := m.norm (Polynomial.C g₀)
  have n0 := n 0
  simp only [Polynomial.map_C, ← map_prod, Polynomial.coeff_C_zero, Polynomial.C_inj, RingHom.coe_coe] at n0 hi
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hi] at n0
  have dp : ∀ t : Finset ι, ∃ J, T.ideal_tuple_condition J (∏ i ∈ t, T.ρ (G i) g₀) := fun t => Finset.prod_induction _ (fun f => ∃ J, T.ideal_tuple_condition J f)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, total_degree_mul_le_of_add_le p q⟩) ⟨0, map_one (algebraMap valuation_polynomial_data_1.Alg_100 T.R) ▸ algebra_map_mem_level_zero 1⟩ fun _ _ => ⟨j, ideal_tuple_condition_action dg⟩
  obtain ⟨J, is_homogeneous_det_1⟩ := dp (Finset.univ.erase i₀)
  have h0 : ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero_iff _ (T.ρ _).injective).2 symmetric_shear_conjugation
  generalize ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ = h₁ at n0 is_homogeneous_det_1 h0
  have exists_continuous_polynomial_divided_difference : ∀ f, T.ideal_tuple_condition j f → T.ideal_tuple_condition (w.succ * (j + J)) (f * h₁ * (g₀ * h₁) ^ w) := fun f p =>
    (show j + J + (j + J) * w = w.succ * (j + J) by rw [Nat.succ_eq_add_one]; ring) ▸ total_degree_mul_le_of_add_le (total_degree_mul_le_of_add_le p is_homogeneous_det_1) (total_degree_pow_le_of_mul_le (total_degree_mul_le_of_add_le dg is_homogeneous_det_1) w)
  have e2 : T.φ (ψ a) * T.ι (g₀ * h₁ * (g₀ * h₁) ^ w) = T.ι (f₀ * h₁ * (g₀ * h₁) ^ w) := by
    rw [e, mul_assoc g₀, mul_assoc f₀, map_mul, map_mul _ f₀, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_injective).2 symmetric_shear_conjugation)]
  have g2 : g₀ * h₁ * (g₀ * h₁) ^ w ≠ 0 := mul_ne_zero (mul_ne_zero symmetric_shear_conjugation h0) (pow_ne_zero _ (mul_ne_zero symmetric_shear_conjugation h0))
  have fg : g₀ * h₁ * (g₀ * h₁) ^ w ∈ T.exists_base_coordinates_of_galois_stable_line A := fun g ⟨γ, p, q⟩ => by
    rw [map_mul, map_pow, n0 g ((tendsto_coeff_sum_smul.is.1.norm_kronecker_eq_mul g).2 ⟨γ, generated_le_of_subset l.2 p, q⟩)]
  have d1 := exists_continuous_polynomial_divided_difference f₀ transfer_definable_iff_from_distinguished_model
  have d2 := exists_continuous_polynomial_divided_difference g₀ dg
  generalize g₀ * h₁ * (g₀ * h₁) ^ w = g at e2 g2 fg d2
  generalize f₀ * h₁ * (g₀ * h₁) ^ w = f at e2 d1
  have admissible_weight_valuation_bound_1 : f ∈ T.exists_base_coordinates_of_galois_stable_line A := fun t ⟨γ, p, q⟩ => local_inclusion_injective (by
    have := congrArg (T.ext (T.ρ t).toRingEquiv) e2
    rw [map_mul, prime_level_binary_polynomial_condition tendsto_coeff_sum_smul h p ((one_mul _).symm.trans (q.trans (mul_one _))), ext_apply_inclusion, ext_apply_inclusion] at this
    exact this.symm.trans ((congrArg (fun r => T.φ (ψ a) * T.ι r) (fg t ⟨γ, p, q⟩)).trans e2))
  obtain ⟨P, p1, p2⟩ := blm_100 _ f admissible_weight_valuation_bound_1 d1
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := blm_100 _ g fg d2
  refine ⟨P.coeffs ∪ Q.coeffs, fun {σ y y' u Φ Ψ} hA hz m₀ c1 hd mv hΨ => ψ.injective (T.φ.injective ?_)⟩
  have key : Φ f * g = f * Φ g := eq_of_agree_on_eigenvectors fun X' => by
    obtain ⟨u', mu, -⟩ := exi_104 m₀
    obtain ⟨x₁, v', h_mem_2556, -⟩ := exists_compatible_conjugate_point mu three_pos dvd_rfl (o.im.1.le ⟨X', rfl⟩)
    obtain ⟨v₁, h_mem_1244, -⟩ := exi_104 h_mem_2556
    have matrix_submodule_bound_combined := mul_pos three_pos l.1
    obtain ⟨γ, -, v, mk, commuting_span_involution_bound⟩ := rational_bound_of_scaled_adjoint_pair m₀ h_mem_1244 ⟨three_pos, dvd_rfl⟩
      (conjugate_period_lattice_trans (C.wf _ _ _ _ h_mem_1244).2.2.1 (is_symm_congr (C.wf _ _ _ _ m₀).2.2.1)) matrix_submodule_bound_combined
    obtain ⟨X, hX⟩ := o.im.1.ge (C.wf _ _ _ _ mk).1
    rw [← hX] at mk
    obtain ⟨t, ht⟩ := mv M A l.1 (fun g γ p q => ⟨γ, p, q⟩) X X' v (by rwa [trace_one_ne_zero_of_finite_extension, trace_one_ne_zero_of_finite_extension]) commuting_span_involution_bound
    obtain ⟨-, -, ρ, family_projection_1, hρ⟩ := (C.ex M σ l.1 l.2 hz).2 _ _ _ mk (conjugate_period_lattice_trans (exists_prime_le_of_derivative_det_not_mem mk m₀ matrix_submodule_bound_combined (dvd_mul_left M 3) commuting_span_involution_bound) c1)
    have q : ∀ I, σ (T.ev X (b I)) = σ (c X) / (c X' * ρ ^ T.k) * T.ev X' (b I) := fun I => by
      have := ((evr_100 I).2.2 X').1
      rw [((evr_100 I).2.2 X).2, ((evr_100 I).2.2 X').2, trace_one_ne_zero_of_finite_extension, trace_one_ne_zero_of_finite_extension, hρ]
      simp only [map_mul, map_prod, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      field_simp
    have shifted_commutator_sandwich_eq_zero := (hd _ _ d1 t X').symm.trans ((ht f admissible_weight_valuation_bound_1).trans (p2 ▸ homogeneous_eval_embedding_comparison p1 σ (fun a m => hA a (Finset.mem_union_left _ m)) _ _ b _ q))
    have mul_106 := (hd _ _ d2 t X').symm.trans ((ht g fg).trans (definable_formula_exists_arrays ▸ homogeneous_eval_embedding_comparison bracket_quadratic_form_le σ (fun a m => hA a (Finset.mem_union_right _ m)) _ _ b _ q))
    rw [map_mul, map_mul]
    exact mul_left_cancel₀ (pow_ne_zero (w.succ * (j + J)) t.ne_zero) (by linear_combination T.ev X' g * shifted_commutator_sandwich_eq_zero - T.ev X' f * mul_106)
  have spe_100 := congrArg (T.ext Φ) e2
  have finite_prime_condition_of_max_valuation_diff := congrArg T.ι key
  rw [map_mul, ext_apply_inclusion, ext_apply_inclusion, ← hΨ] at spe_100
  rw [map_mul, map_mul, ← spe_100, ← e2, mul_right_comm] at finite_prime_condition_of_max_valuation_diff
  exact mul_right_cancel₀ ((map_ne_zero_iff _ local_inclusion_injective).2 g2) (mul_right_cancel₀ ((map_ne_zero_iff _ local_inclusion_injective).2 ((map_ne_zero_iff _ Φ.injective).2 g2)) finite_prime_condition_of_max_valuation_diff)
end exists_minor_with_bounded_coordinates_1
end finite_scale_index.extended_lie_algebra
