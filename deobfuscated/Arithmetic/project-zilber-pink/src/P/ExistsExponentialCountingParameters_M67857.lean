import P.ExistsBoundedRationalWitness_M26497
import P.IsIntegralOfPrimeLocalTests_M52667
import P.DifferentialGeneratingSystem_M06210

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.F.adjoint_translation_formula
open finite_scale_index finite_scale_index.IsHypersurfacePresentation
variable {a b k t x κ : ℕ}

theorem term_le_fibre_bound (k x : ℕ) : x ≤ exists_ring_maps_with_nilpotent_images k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem refinement_add (j k x : ℕ) : exists_ring_maps_with_nilpotent_images (j + k) x = exists_ring_maps_with_nilpotent_images k (exists_ring_maps_with_nilpotent_images j x) := k.rec rfl fun _ h => congrArg (2 ^ ·) h
theorem valuation_refinement_mono_1 (k : ℕ) (l : a ≤ b) : exists_ring_maps_with_nilpotent_images k a ≤ exists_ring_maps_with_nilpotent_images k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem norm_word_sum_le (l : k ≤ t) (h : a ≤ b) : exists_ring_maps_with_nilpotent_images k a ≤ exists_ring_maps_with_nilpotent_images t b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  exact (valuation_refinement_mono_1 k h).trans ((term_le_fibre_bound j _).trans_eq (refinement_add ..).symm)
theorem add_two_pow_le_pow (h : 4 ≤ t) (l : k ≤ t) : t ^ k ≤ exists_ring_maps_with_nilpotent_images 2 t := by
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans ((pow_mul ..).ge.trans
    (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ l).trans ?_)))
  clear l
  change _ ≤ 2 ^ t
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t u v => rw [pow_succ]; nlinarith
theorem exists_exponential_counting_parameters (n δ e : ℕ) (h : 16 ≤ b) (l : 8 * b ≤ κ) (l' : a < κ) :
    (a + 1) * (exists_ring_maps_with_nilpotent_images 3 b * (exists_auxiliary_polynomial_degree_bound n b (a * δ + 1) (16 * b * e) + 1)) ^ 8 ≤ characteristic_locus n κ δ e := by
  unfold exists_auxiliary_polynomial_degree_bound characteristic_locus
  have u : a * δ + 1 + 16 * b * e + b ≤ (δ + e + κ) ^ 3 := by
    have := Nat.mul_le_mul_right δ l'.le
    have := Nat.mul_le_mul_right e l
    have : 2 * (δ + e + κ) ^ 2 ≤ (δ + e + κ) ^ 3 := by rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have k : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have v := (norm_word_sum_le (le_refl (n ^ 2 + 60)) (u.trans (add_two_pow_le_pow (by omega) (by omega)))).trans_eq (refinement_add ..).symm
  have w : exists_ring_maps_with_nilpotent_images 3 b ≤ exists_ring_maps_with_nilpotent_images (2 + (n ^ 2 + 60)) x := norm_word_sum_le (by omega) (by omega)
  have z := term_le_fibre_bound (2 + (n ^ 2 + 60)) x
  refine le_trans ?_ (((add_two_pow_le_pow (k := 25) (by omega) (by omega)).trans_eq (refinement_add (2 + (n ^ 2 + 60)) 2 x).symm).trans (norm_word_sum_le (by omega) le_rfl))
  generalize exists_ring_maps_with_nilpotent_images (2 + (n ^ 2 + 60)) x = y at *
  exact (Nat.mul_le_mul (by omega : _ ≤ y) (Nat.pow_le_pow_left (Nat.mul_le_mul w ((Nat.succ_le_succ v).trans
    (by nlinarith : y + 1 ≤ y * y))) 8)).trans_eq (by ring)
variable {n r M : ℕ} {L : IntegralLieBracket n} {J : Fin n → ℝ} {θ : Fin r → DifferentialGeneratingSystem L J → ℂ} {ζ : ℂ}
theorem projective_image_criterion_mono (h : ProjectiveImageCriterion L J θ M a ζ) (l : a ≤ b) : ProjectiveImageCriterion L J θ M b ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, PolynomialExpressionBound a P → PolynomialExpressionBound b P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem derivation_scalar_integrality_mono {C} (h : derivation_scalar_integrality L J θ M ζ C a) (p : 0 < a) (l : a ≤ b) : derivation_scalar_integrality L J θ M ζ C b := fun Γ u v V w =>
  ⟨(h Γ u v V w).1, fun δ d e K e0 k z c => let ⟨a1, a2, a3⟩ := (h Γ u v V w).2 δ d e K e0 k z c
    ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
      rw [← Nat.cast_mul]
      rcases (C δ 1 * d).eq_zero_or_pos with y | y
      · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
      · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩⟩
theorem fin (sp : field_matrix_condition) (fr : projective_image_growth_condition_1) {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {θ : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ} (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M)
    (z : (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ}) (local_congruence_of_intertwining : ProjectiveImageCriterion D.L D.y₀ θ M t ζ) (w : CompatibleLevelOperators D ((S.C D).θ M) θ ζ a)
    (d : ModularDivisibilityData D M ((S.C D).θ M) b (exists_auxiliary_polynomial_degree_bound D.n b)) (c : arithmetic_analytic_bound_1 D M ((S.C D).θ M) b) (h : 16 ≤ b) (q : (S.C D).r M ≤ b) (l : 8 * b ≤ κ)
    (l' : a < κ) : derivation_scalar_integrality D.L D.y₀ θ M ζ (characteristic_locus D.n κ) κ := by
  refine derivation_scalar_integrality_mono (derivation_integrality_change_bound w (fr D M _ _ _ M0 lie_word_functional_list ((S.C D).base M M0 lie_word_functional_list).1 ζ b _ ?_ (sp S D M M0 lie_word_functional_list ζ z) d c h
    ((Fintype.card_fin _).trans_le q)) fun δ e => exists_exponential_counting_parameters _ δ e h l l') (by omega) l
  obtain ⟨P, p0, -, p⟩ := local_congruence_of_intertwining.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

theorem intermediate_field_matrix_condition_10 : intermediate_field_matrix_condition_13 := fun sp fr complex_of_rooted_direction_system dyadic_quadratic_valuation_bound ⟨S, h⟩ iterated_directional_deriv n L J M _ m _ M0 lie_word_functional_list _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : IsHypersurfacePresentation, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 lie_word_functional_list
  have s₀ := sp S D M M0 lie_word_functional_list _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', local_congruence_of_intertwining, t⟩ := dyadic_quadratic_valuation_bound D M _ _ _ M0 lie_word_functional_list B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨b₀, c⟩ := complex_of_rooted_direction_system S h D M M0 lie_word_functional_list
  obtain ⟨b₁, d⟩ := iterated_directional_deriv D (S.C D) M M0 lie_word_functional_list
  obtain ⟨b, hb⟩ : ∃ b, 16 + b₀ + b₁ + R + a + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  exact ⟨8 * b, r, θ, ζ, projective_image_criterion_mono local_congruence_of_intertwining (by omega), fin sp fr M0 lie_word_functional_list z' local_congruence_of_intertwining t (d b (by omega)) (c b (by omega)) (by omega) (by omega)
    le_rfl (by omega)⟩

theorem valuation_specialization_of_integral_generator {F : ℕ → ℕ} (g : GradedFractionGenerators F) (h : ∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 18 R) (s : ℕ) : 8 * F (F (s + 65536)) ≤ exists_integral_lift_of_integer s := by
  have b : ContainsSpecialLinear_1 (s + 65536) := le_add_self
  have evr_100 : ContainsSpecialLinear_1 (F (s + 65536)) := b.trans (PolynomialMethods.J.id_le_prime_power_window g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := PolynomialMethods.J.geometric_bound_le_ack (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) (evr_100.trans (PolynomialMethods.J.id_le_prime_power_window g _)) (le_trans (by decide) (evr_100.trans (PolynomialMethods.J.id_le_prime_power_window g _))) le_rfl).trans
    ((ack_mono_left _ (show 6 ≤ 18 by decide)).trans ((k ((h _ evr_100).trans (k ((h _ b).trans (k u))))).trans (PolynomialMethods.J.valuation_matrix_aeval 20 (by omega))))
theorem adjoin_eq_top_of_generators : rational_witness_intermediate_field_matrix_cond := fun sp fr mv F ok scaled_det_eq_of_mem_span => by
  suffices h : box_parametrization_principle fun {n} L J M s => ∃ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J → ℂ), ∃ ζ, ProjectiveImageCriterion L J θ M (exists_integral_lift_of_integer s) ζ ∧
      derivation_scalar_integrality L J θ M ζ (characteristic_locus n (exists_integral_lift_of_integer (exists_integral_lift_of_integer s))) (exists_integral_lift_of_integer (exists_integral_lift_of_integer s)) from
    ⟨h, fun n L J M s a b c d e => let ⟨r, θ, ζ, u, _⟩ := h n L J M s a b c d e; ⟨r, θ, ζ, u⟩⟩
  intro n L J M s m cont_diff_at_smul_fderiv_apply M0 lie_word_functional_list l
  have g := ok.transfer_invariant_valuation_predicate.1.toGradedFractionGenerators
  have b : ContainsSpecialLinear_1 (s + 65536) := le_add_self
  have r := PolynomialMethods.J.id_le_prime_power_window g
  have exists_bounded_lie_data_of_finite_index : ∀ {x}, s ≤ x → projective_point_field_condition L x := fun o => ⟨cont_diff_at_smul_fderiv_apply.1.trans o, fun a j k => (cont_diff_at_smul_fderiv_apply.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ok.frame_residual n L _ b (exists_bounded_lie_data_of_finite_index le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : IsHypersurfacePresentation, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ derivation_coordinate_eq_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : HeightGrowthBounds D (F (s + 65536)) := ⟨b.trans (r _), exists_bounded_lie_data_of_finite_index (le_self_add.trans (r _)), deriv_eq_sub_base_value⟩
  have l : Ari_100 M (F (s + 65536)) := ⟨M0, lie_word_functional_list, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, not_countable_image_ball⟩ := exists_explicit_unit_ratio_bounds ok.dyadic_quadratic_valuation_bound
  obtain ⟨a, a1, q, θ, ζ, z, local_congruence_of_intertwining, t⟩ := scaled_det_eq_of_mem_span D _ M _ sd (not_countable_image_ball D) l
  have k := valuation_specialization_of_integral_generator g ok.transfer_invariant_valuation_predicate.2 s
  have k' := le_integral_lift (exists_integral_lift_of_integer s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := (mv _ _ J m _ derivation_coordinate_eq_sum).2 M (exists_integral_lift_of_integer s) q θ ζ _ _ (projective_image_criterion_mono local_congruence_of_intertwining (by omega)) (fin sp fr M0 lie_word_functional_list z local_congruence_of_intertwining t (ok.exists_limit_polynomial_system D _ M _ sd (not_countable_image_ball D) l)
    (ok.complex_of_rooted_direction_system D _ M _ sd (not_countable_image_ball D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.transfer_invariant_valuation_predicate.1.pair_eq_code_of_equality _)) (k.trans k') (by omega))
  exact ⟨q, θ', ζ, u⟩

end PolynomialMethods.F.adjoint_translation_formula
