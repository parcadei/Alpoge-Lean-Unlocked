import P.PairingConditionOfAbsDetLe_M09322

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H.X
open MvPolynomial W V K
open PolynomialDifferentials_4 (AnalyticActionHypotheses)
open SiegelGeometry.F (Alg_100)

abbrev auxiliary_matrix_minor {e : ℕ} (B : ℝ) (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  BoundedArithmeticTheta (Set.univ : Set Unit) B k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
abbrev complex_scalar_tuple_condition {e : ℕ} (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  Int (Set.univ : Set Unit) Alg_100 k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def PolynomialListBounds (e : ℕ) (c : ℝ) : Prop := ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t → complex_scalar_tuple_condition k a t →
  (∀ O, polynomial_differentiation_condition_1.valuation_comparison_at_level t O → a ∈ O) → hol_101 t 2 (Real.exp B) a → auxiliary_matrix_minor (B + c * k) k a t
def FinitelyGeneratedRelAlgClosedBase (c : ℕ) : Prop := ∀ (κ : Type) (t : κ → ℂ) (x : Fin 2 → ℂ) Q f, (∀ i, ArithmeticProjectorData Q t (x i)) → ArithmeticProjectorData Q x f → ArithmeticProjectorData ((Q + 2) ^ c) t f
variable {c₃ h_loc_8047 r r' Q Q' Q₂ w w' ν μ : ℕ} {B a₁ a₂ c₄ : ℝ} {d d' : ℂ}
theorem exists_quartic_duplication_matrix {e e' m m' : ℕ} (h : e' = e) (pt : CentralFixedElement e c₃) (cl : PolynomialListBounds e c₄) (rk : FinitelyGeneratedRelAlgClosedBase h_loc_8047) {t : Fin e' → ℂ} {x : Fin e → ℂ} {δ} {b : Fin r → ℂ}
    {F : Subfield ℂ} {E : IntermediateField F ℂ} {q} {u G G' K A : ℂ} (du : Dual t δ) (hF : F = exists_adic_lifting_threshold t ⊔ .closure (.range b))
    (hb : ∀ i, ArithmeticProjectorData Q t (b i)) (fd : FiniteDimensional F E) (ga : IsGalois F E) (exists_monic_division_degree_bound : Module.finrank F E ∣ ν)
    (hx : ∀ j, x j ∈ E ∧ specialize_integer_variables x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) (hu : u ∈ E)
    (eta_100 : RationalMatrixFamilyBounds q x B w (d * (u / G))) (d0 : d ≠ 0 ∧ BoundedAlgebraicInteger B d) (h_loc_19278 : d' ≠ 0 ∧ BoundedAlgebraicInteger B d') (bounded_relation_complexity_comp : auxiliary_matrix_minor B m (d * G) x) (h_le_29 : auxiliary_matrix_minor B m' (d' * G') t)
    (K0 : K ≠ 0) (hK : K = ((Matrix.of fun i j => δ i (x (Fin.cast h j))).det ^ w / G) ^ w' * G' ^ w) (entry_condition : 0 < Q₂)
    (r1 : ∀ j y, y = K * (Fin.cons 1 x : Fin (e + 1) → ℂ) j → IsIntegral (exists_adic_lifting_threshold t) y → ArithmeticProjectorData Q₂ t y)
    (hμ : μ = (ν * Q.factorial ^ (r + 1)) ^ (e * w)) (x1 : base_point_free_map_condition a₁ μ) (deformed_anticommutator : base_point_free_map_condition a₂ ((Q + (Q₂ + 2) ^ h_loc_8047 + 2) ^ (c₃ * w)))
    (hA : A = (μ * d) ^ w' * d' ^ w * (K * u ^ w')) (r2 : IsIntegral (exists_adic_lifting_threshold t) A → complex_scalar_tuple_condition w A t) :
    auxiliary_matrix_minor (w' * (a₁ + (B + a₂)) + w * B + c₄ * w) w A t := by
  subst h
  replace hK : K = ((Matrix.of fun i j => δ i (x j)).det ^ w / G) ^ w' * G' ^ w := hK
  have residue_parameter_endomorphism := fun j => lifting_threshold_le_chain_bound (coordinate_mem_lifting_set (t := t) j)
  have FS : F ≤ ChainMatrixConditions t := hF ▸ sup_le lifting_threshold_le_chain_bound (Subfield.closure_le.2 (Set.range_subset_iff.2 fun i =>
    let ⟨_, a, _, c, z⟩ := hb i; mem_of_polynomial_relation a (fun m => (c m).2) residue_parameter_endomorphism z))
  have MultivariatePolynomialRelations : ∀ y ∈ E, y ∈ ChainMatrixConditions t := fun y k => mem_of_integral_over_subfield FS ((IsIntegral.of_finite F (⟨y, k⟩ : E)).map E.val)
  have row_state_condition := fun j => MultivariatePolynomialRelations _ (hx j).1
  have weighted_characteristic_integral : (Matrix.of fun i j => δ i (x j)).det ∈ ChainMatrixConditions t := by
    rw [Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ =>
      IntegralDerivations.trace_span_of_paired_scalars _ (fun a k => ⟨lifting_threshold_le_chain_bound k, lifting_threshold_le_chain_bound (IntegralDerivations.derivation_preserves_adic_set du _ a k)⟩) (row_state_condition j) (mem_chain_matrix_conditions_iff_integral.1 (row_state_condition j)))
  have local_section_transform_1 : K ∈ ChainMatrixConditions t := hK ▸ mul_mem (pow_mem (div_mem (pow_mem weighted_characteristic_integral _)
    (mem_of_algebraic_coordinates bounded_relation_complexity_comp (Set.mem_univ ()) d0 (Fin.cases (one_mem _) row_state_condition))) _) (pow_mem (mem_of_algebraic_coordinates h_le_29 (Set.mem_univ ()) h_loc_19278 (Fin.cases (one_mem _) residue_parameter_endomorphism)) _)
  obtain ⟨p1, p2⟩ := pt r Q _ w ν B t x δ b F E q _ du hF hb fd ga exists_monic_division_degree_bound (fun j => ⟨(hx j).1, rk _ t ![K * x j, K] Q₂ _ (Fin.forall_fin_two.2
    ⟨r1 j.succ _ rfl (mem_chain_matrix_conditions_iff_integral.1 (mul_mem local_section_transform_1 (row_state_condition j))), r1 0 _ (mul_one K).symm (mem_chain_matrix_conditions_iff_integral.1 local_section_transform_1)⟩) (projector_data_of_eval_ratio 0 1 K0 (by simp) entry_condition), (hx j).2⟩) eta_100
  have i := r2 (mem_chain_matrix_conditions_iff_integral.1 (hA ▸ mul_mem (mul_mem (pow_mem (mul_mem (natCast_mem _ _) (algebraic_mem_chain (pairing_condition_of_abs_det_le d0.2.1))) _) (pow_mem (algebraic_mem_chain (pairing_condition_of_abs_det_le h_loc_19278.2.1)) _))
    (mul_mem local_section_transform_1 (pow_mem (MultivariatePolynomialRelations _ hu) _))))
  rw [← hμ] at p1
  have eA : A = (μ * (d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w)) ^ w' * (d' * G') ^ w := by rw [hA, hK]; ring
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := theta_bound_apply h_le_29 (Set.mem_univ ())
  have h_mem_716 : ∀ O, polynomial_differentiation_condition_1.valuation_comparison_at_level t O → ∀ j, 1 * t j ∈ O := fun O o j => by
    simpa using (IntegralDerivations.gaussian_twist_jet o (X j) 1).2 fun μ => by rw [coeff_X]; split_ifs <;> simp
  generalize d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w = g at *
  refine cl t w _ A ((JacobianMeasure.algebraic_independent_of_adjoin_eq_top du).restrictScalars (algebraMap ℚ Alg_100).injective) i (fun O o => eA ▸ mul_mem (pow_mem (p1 O o) _)
    (pow_mem (by simpa using l1 O 1 (Fin.cases (by simp) (h_mem_716 O o))) _)) fun σ => (p2 σ).imp fun S => And.imp_right fun k φ a b c => ?_
  have shifted_commutator_sandwich_eq_zero : ‖φ g‖ ≤ Real.exp (B + a₂) := (k φ a b c).trans (by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast deformed_anticommutator.2) (Real.exp_pos _).le)
  have mul_106 : ‖φ (d' * G')‖ ≤ Real.exp B := (exists_square_decomposition_of_quartic φ).trans (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 (Fin.cases (by simp) fun j => (norm_le_pi_norm (φ ∘ t) j).trans b))))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := x1.2
  rw [eA, map_mul, map_pow, map_pow, map_mul φ (μ : ℂ), map_natCast, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast, Real.exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_add]
  gcongr

theorem minor_of_normalized_quotient {A : Type} {Y : Set A} {e k : ℕ} {G : A → ℂ} {s : A → Fin (e + 1) → ℂ} {y} (h : BoundedArithmeticTheta Y B k (fun y => d * G y) s) (m : y ∈ Y)
    (n : s y 0 ≠ 0) : auxiliary_matrix_minor B k (d * (G y / s y 0 ^ k)) (prepend_two_weights (s y)) :=
  bounded_theta_of_proportional h m (s y 0)⁻¹ (by ring) fun j => (cons_normalized_weights_apply n j).trans (div_eq_inv_mul _ _)
theorem analytic_growth_estimate_1 {e e' k : ℕ} (h : e' = e) (pt : CentralFixedElement e c₃) (cl : PolynomialListBounds e c₄) (rk : FinitelyGeneratedRelAlgClosedBase h_loc_8047) {z : Fin r → ℂ} {z' : Fin r' → ℂ}
    {A : Fin (e + 1) → Fin r → ℂ} {A' : Fin (e' + 1) → Fin r' → ℂ} {s s'} (a : ∀ j i, A j i ∈ Alg_100) (a' : ∀ j i, A' j i ∈ Alg_100)
    (u : ∀ j, s j = ∑ i, A j i * z i) (u' : ∀ j, s' j = ∑ i, A' j i * z' i) (s0 : s 0 ≠ 0) (h_loc_22890 : s' 0 ≠ 0) {J W W' l l' : ℂ}
    (ξ : Fin e' → Derivation ℚ ℂ ℂ) (complex_block_matrix : J ≠ 0) (symmetric_shear_conjugation : l * W ^ w ≠ 0) (h_loc_15360 : l' * W' ^ (k + 1) ≠ 0)
    (v : det_scaled_evaluations_eq_smul (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => ξ a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (v' : det_scaled_evaluations_eq_smul s' (fun j a => ξ a (s' j)) = W') (co : ∃ E : IntermediateField (exists_fraction_of_adjoin_eq z') ℂ, FiniteDimensional (exists_fraction_of_adjoin_eq z') E ∧ IsGalois (exists_fraction_of_adjoin_eq z') E ∧
      Module.finrank (exists_fraction_of_adjoin_eq z') E ∣ ν ∧ exists_fraction_of_adjoin_eq z ≤ E.toSubfield) (hb : ∀ i, ArithmeticProjectorData Q' (prepend_two_weights s') (z' i / s' 0)) {q} (q0 : ∀ j, specialize_integer_variables (prepend_two_weights s) (q j) ≠ 0)
    (exi_200 : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) {i}
    (eta_100 : RationalMatrixFamilyBounds q (prepend_two_weights s) B w (d * (z i * s 0 ^ (w * (e + 1)) / (l * W ^ w)))) (d0 : d ≠ 0 ∧ BoundedAlgebraicInteger B d) (h_loc_19278 : d' ≠ 0 ∧ BoundedAlgebraicInteger B d')
    (bounded_relation_complexity_comp : auxiliary_matrix_minor B (w * (e + 1) + 1) (d * (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) (prepend_two_weights s))
    (h_le_29 : auxiliary_matrix_minor B ((k + 1) * (e' + 1) + 1) (d' * (l' * W' ^ (k + 1) / s' 0 ^ ((k + 1) * (e' + 1) + 1))) (prepend_two_weights s')) (entry_condition : 0 < Q₂)
    (r1 : ∀ j f, f = l' ^ w / l ^ (k + 1) * ((J ^ w * s 0) ^ k * (J ^ w * s j)) / s' 0 ^ w → IsIntegral (exists_adic_lifting_threshold (prepend_two_weights s')) f → ArithmeticProjectorData Q₂ (prepend_two_weights s') f)
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (e * w)) (x1 : base_point_free_map_condition a₁ μ) (deformed_anticommutator : base_point_free_map_condition a₂ ((Q + Q' + (Q₂ + 2) ^ h_loc_8047 + 2) ^ (c₃ * w))) {f : ℂ}
    (hf : f = (μ * d) ^ (k + 1) * d' ^ w * (l' ^ w / l ^ (k + 1) * (J ^ w * z i) ^ (k + 1)))
    (r2 : IsIntegral (exists_adic_lifting_threshold (prepend_two_weights s')) (f / s' 0 ^ w) → complex_scalar_tuple_condition w (f / s' 0 ^ w) (prepend_two_weights s')) :
    BoundedArithmeticTheta (Set.univ : Set Unit) ((k + 1 : ℕ) * (a₁ + (B + a₂)) + w * B + c₄ * w) w (fun _ => f) fun _ => s' := by
  obtain ⟨F, fd, ga, nu, le⟩ := co
  obtain ⟨δ, du, hK⟩ := exists_dual_coordinate_expansion (l' := l') (w' := k + 1) h ξ s0 h_loc_22890 v v' symmetric_shear_conjugation (ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul h_loc_15360))
  obtain ⟨a1, a2, -⟩ := normalized_coordinates_mem_adjoin a z u s0
  have analytic_at_of_local_condition := left_ne_zero_of_mul symmetric_shear_conjugation
  have h_ne_zero_1027 := left_ne_zero_of_mul h_loc_15360
  rw [show z i * s 0 ^ (w * (e + 1)) / (l * W ^ w) = z i / s 0 / (l * W ^ w / s 0 ^ (w * (e + 1) + 1)) by
    rw [div_div_div_eq, pow_succ', mul_left_comm, mul_div_mul_left _ _ s0]] at eta_100
  exact bounded_theta_of_proportional (exists_quartic_duplication_matrix h pt cl rk du (normalized_coordinates_mem_adjoin a' z' u' h_loc_22890).2.2 (fun i => coordinate_estimate_bound (hb i) (Nat.le_add_left Q' Q)) fd ga nu
    (fun j => ⟨le (a2 j), q0 j, (exi_200 j).1.trans (Nat.le_add_right Q Q'), (exi_200 j).2⟩) (le (a1 i)) eta_100 d0 h_loc_19278 bounded_relation_complexity_comp h_le_29 (by
      simp [complex_block_matrix, analytic_at_of_local_condition, h_ne_zero_1027, s0, h_loc_22890]) hK entry_condition (fun j f u => r1 j f (by rw [u, cons_normalized_weights_apply s0]; field_simp; ring)) hμ x1 deformed_anticommutator (by
      rw [hf, mul_div_assoc, div_mul_eq_mul_div (_ * _), mul_assoc (_ / _), ← mul_pow, mul_assoc (J ^ w), mul_div_cancel₀ _ s0]) r2)
    (Set.mem_univ ()) (s' 0) (mul_div_cancel₀ _ (pow_ne_zero _ h_loc_22890)).symm fun j => by rw [cons_normalized_weights_apply h_loc_22890, mul_div_cancel₀ _ h_loc_22890]
variable {D D' : IsHypersurfacePresentation} {M M' M'' L Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {z' : complex_coordinate_condition D'.n ℝ → Fin r' → ℂ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ}
  {β' : Fin (differential_anticommutes_with_action D') → complex_coordinate_condition D'.n ℂ} {lam h_loc_24045 : ℂ}
theorem differentiable_germ_option_elim {κ : Type} {a} {s : _ → κ → ℂ} (h : D.DifferentiablePointGerm a) (h' : ∀ j, D.DifferentiablePointGerm (s · j)) (o : Option κ) : D.DifferentiablePointGerm fun x => o.elim (a x) (s x) := by
  cases o
  exacts [h, h' _]
theorem differentiable_germ_linear_combination_3 {κ κ' : Type} {s : _ → κ → ℂ} {s' : _ → κ' → ℂ} (h : ∀ j, D.DifferentiablePointGerm (s · j)) (h' : ∀ j, D.DifferentiablePointGerm (s' · j)) (o) :
    D.DifferentiablePointGerm fun x => Sum.elim (s x) (s' x) o := by
  cases o
  exacts [h _, h' _]
theorem auxiliary_polynomial_row_transform {cd} (lam : ℂ) (A) (c : ConvexCoordinateChart D β cd) (E : TaggedMatrixPreservation D M w z Δ) (o : Option (Fin r)) :
    D.DifferentiablePointGerm fun x => o.elim (lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) x ^ w) (z x) :=
  differentiable_germ_option_elim ((period_comparison_family D).mul_mem ((period_comparison_family D).algebraMap_mem lam) ((period_comparison_family D).pow_mem (c.differentiable_germ_auxiliary_polynomial fun j => (row_pairing_tripotent_decomposition E A j).1.1) w)) (fun i => (E.exists_valuation_comparison_family i).1.1) o
theorem auxiliary_polynomial_substitution {s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ} {y} {ξ : Fin (differential_anticommutes_with_action D) → Derivation ℚ ℂ ℂ} (h : ∀ a j, ξ a (s y j) = deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (s · j) y) :
    det_scaled_evaluations_eq_smul (s y) (fun j a => ξ a (s y j)) = exists_auxiliary_polynomial_degree_bound D β s y := congrArg (det_scaled_evaluations_eq_smul _) (funext₂ fun j a => h a j)
theorem polynomial_list_rank_bound {cd h_loc_14641 A A' q q' π J} (has_deriv_at_linear_exp_action : derivation_with_prescribed_basis_values) (c : ConvexCoordinateChart D β cd) (c' : ConvexCoordinateChart D' β' h_loc_14641) (E : TaggedMatrixPreservation D M w z Δ) (E' : TaggedMatrixPreservation D' M' w' z' Δ)
    (pt : CentralFixedElement (differential_anticommutes_with_action D) c₃) (cl : PolynomialListBounds (differential_anticommutes_with_action D) c₄) (rk : FinitelyGeneratedRelAlgClosedBase h_loc_8047) (l : HypersurfaceCoordinateEstimates D w z (fun y => lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) y ^ w) Q B A q d)
    (l' : HypersurfaceCoordinateEstimates D' w' z' (fun y => h_loc_24045 * exists_auxiliary_polynomial_degree_bound D' β' (coordinate_row_pairing z' A') y ^ w') Q' B A' q' d') (exists_monic_division_degree_bound : M * L ∣ M'') (entry_condition : 0 < Q₂)
    (definable_coordinate_bounds : ∀ a y, D'.OrthogonalTripotentDecomposition M'' (w' * w) a → complex_ideal_zero_locus D'.X (fun x (o : Option _) => o.elim (a x) (coordinate_row_pairing z' A' x)) y → ∀ f, f = a y / coordinate_row_pairing z' A' y 0 ^ w →
      IsIntegral (exists_adic_lifting_threshold (prepend_two_weights (coordinate_row_pairing z' A' y))) f → ArithmeticProjectorData Q₂ (prepend_two_weights (coordinate_row_pairing z' A' y)) f ∧ complex_scalar_tuple_condition w f (prepend_two_weights (coordinate_row_pairing z' A' y)))
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (differential_anticommutes_with_action D * w)) (x1 : base_point_free_map_condition a₁ μ) (deformed_anticommutator : base_point_free_map_condition a₂ ((Q + Q' + (Q₂ + 2) ^ h_loc_8047 + 2) ^ (c₃ * w)))
    (T : PeriodUniformization D D' β β' π J L) (co : InvariantPolynomialCorrespondence D'.X (fun y => z (π y)) z' ν) (i : Fin r) :
    BoundedArithmeticTheta D'.X (w' * (a₁ + (B + a₂)) + w * B + c₄ * w + w * B) w
      (fun y => (μ * d) ^ w' * d' ^ w * (h_loc_24045 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z' := by
  obtain ⟨h, hw⟩ := T.wr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero E'.pos.2.2.2.1.ne'
  have fs := row_pairing_tripotent_decomposition E A
  have hs' := fun j => (row_pairing_tripotent_decomposition E' A' j).1.1
  have hG := auxiliary_polynomial_row_transform lam A c E
  have hG' := auxiliary_polynomial_row_transform h_loc_24045 A' c' E'
  obtain ⟨d0, ⟨-, a, -⟩, iterated_directional_deriv, exi_200, eta_100⟩ := l
  obtain ⟨h_loc_19278, ⟨-, a', derivative_transformed_section⟩, h_arg_8187, -, h_loc_2805⟩ := l'
  have u : ∀ x j, coordinate_row_pairing z A x j = ∑ i, A j i * z x i := fun _ _ => rfl
  have u' : ∀ x j, coordinate_row_pairing z' A' x j = ∑ i, A' j i * z' x i := fun _ _ => rfl
  generalize coordinate_row_pairing z A = s at *
  generalize coordinate_row_pairing z' A' = s' at *
  have hs := differentiable_germ_linear_combination_3 (s := fun x => s (π x)) (fun j => T.integral_of_derivation_valuation_bounds.2.2 _ (fs j).1.1) hs'
  have pair_eq_code_of_equality := tripotent_decomposition_const_mul_1 ((μ * d) ^ (k + 1) * d' ^ w) (tripotent_decomposition_const_mul_1 (h_loc_24045 ^ w / lam ^ (k + 1)) (orthogonal_decomposition_pow (orthogonal_decomposition_of_dvd (T.exists_valuation_comparison_family _ _ _ (E.exists_valuation_comparison_family i)) exists_monic_division_degree_bound) (k + 1)))
  have f1 := fun j => orthogonal_decomposition_of_dvd (tripotent_decomposition_const_mul_1 (h_loc_24045 ^ w / lam ^ (k + 1)) (tripotent_decomposition_mul (orthogonal_decomposition_pow (T.exists_valuation_comparison_family _ _ _ (fs 0)) k) (T.exists_valuation_comparison_family _ _ _ (fs j)))) exists_monic_division_degree_bound
  rw [← add_one_mul] at f1
  have hp : ∀ p : Fin r × Fin r', D'.DifferentiablePointGerm fun x => z (π x) p.1 * z' x p.2 := fun p =>
    (period_comparison_family D').mul_mem (T.integral_of_derivation_valuation_bounds.2.2 _ (E.exists_valuation_comparison_family _).1.1) (E'.exists_valuation_comparison_family _).1.1
  obtain ⟨y, ⟨v1, v2⟩, ⟨v3, le_mul_pow_succ_of_div_le⟩, integer_height_one_prime, v6⟩ := (((domain_vector_of_differentiable_germ fun o => T.integral_of_derivation_valuation_bounds.2.2 _ (hG o)).eve_100 (domain_vector_of_differentiable_germ hG')).eve_100
    (((domain_vector_of_differentiable_germ (differentiable_germ_option_elim pair_eq_code_of_equality.1.1 hs')).eve_100 (domain_condition_common_zeros fun j => differentiable_germ_option_elim (f1 j).1.1 hs')).eve_100 ((domain_vector_of_differentiable_germ hs).eve_100 (domain_vector_of_differentiable_germ hp)))).ex c'
  have m := v2.1
  obtain ⟨symmetric_shear_conjugation, s0, q0, eta_100⟩ := eta_100 _ (zero_locus_of_surjective_pullback T.on v1)
  obtain ⟨h_loc_15360, h_loc_22890, -, h_loc_2805⟩ := h_loc_2805 _ v2
  choose ξ hξ using aev_100 has_deriv_at_linear_exp_action c' hs integer_height_one_prime
  have evr_100 := (auxiliary_polynomial_substitution (s := fun x j => s (π x) (j.cast (congrArg (· + 1) h))) fun a j => hξ a (.inl _)).trans
    (hw s (fun j => (fs j).1.1) y m)
  have blm_100 := auxiliary_polynomial_substitution (s := s') fun a j => hξ a (.inr j)
  have def_100 := minor_of_normalized_quotient iterated_directional_deriv (T.on.1 m) s0
  have par_102 := minor_of_normalized_quotient h_arg_8187 m h_loc_22890
  have auxiliary_height_bound := fun j f u v => (definable_coordinate_bounds _ y (f1 j) (le_mul_pow_succ_of_div_le j) f u v).1
  have polynomial_matrix_data_1 := fun v => (definable_coordinate_bounds _ y pair_eq_code_of_equality v3 _ rfl v).2
  have := analytic_growth_estimate_1 h pt cl rk a a' (u (π y)) (u' y) s0 h_loc_22890 ξ (T.integral_of_derivation_valuation_bounds.1 y m) symmetric_shear_conjugation h_loc_15360 evr_100 blm_100 (co.2 y m (subset_algebraic_locus_of_zero_locus v6)) (fun i => (h_loc_2805 i).1) q0 exi_200
    (eta_100 i).2 ⟨d0.1, d0.2.1⟩ ⟨h_loc_19278.1, h_loc_19278.2.1⟩ def_100 par_102 entry_condition auxiliary_height_bound hμ x1 deformed_anticommutator rfl polynomial_matrix_data_1
  simpa only [mul_one] using (PolynomialDifferentials_4.polynomial_differentiation_property _ _ _ _ _ B _ 1 _ _ z' one_pos (bounded_arithmetic_theta_of_point v3 this)).1 derivative_transformed_section
def evr_100 (e : ℕ) (Y : ℝ) : ℝ := e * Y * (Y + (Y + 1) * ((Y + Y) * (Y + Y)))
def blm_100 (c₂ c₃ h_loc_8047 : ℕ) (Y : ℝ) : ℝ := c₃ * Y * (Y + Y + h_loc_8047 * (c₂ * (Y + (Y + (Y + Y)) + 1 + Y + 1 + 2 + 1) + 2 + 1) + 1 + 2 + 1)
def def_100 (a₁ a₂ c Y : ℝ) : ℝ := Y * (a₁ + (Y + a₂)) + Y * Y + c * Y + Y * Y
theorem bounded_basis_of_large_gap (h : CompatibleLieEmbedding D M w z β lam Q B) (l : Q' ≤ Q) : CompatibleLieEmbedding D M w z β lam Q' B :=
  let ⟨a, b, S, c, d⟩ := h; ⟨a, b, S, ⟨c.1, fun k u => c.2 k (u.trans l)⟩, d⟩
theorem mat_110 (valuation_criterion_of_auxiliary_hypotheses : unit_valuation_locus_realization) (has_deriv_at_linear_exp_action : derivation_with_prescribed_basis_values) (cl : polynomial_differentiation_condition_1.intermediate_field_valuation_condition_19) (valuation_derivative_of_valued_polynomial : valuation_derivative_condition) (pt : ∀ e, ∃ c, CentralFixedElement e c) (affine_lie_morphism_of_torsion_fixed : valuation_cover_condition_1) : nonsingular_matrix_subspace_bound := fun n => by
  choose c₃ pt using pt
  choose c₄ cl using cl
  obtain ⟨h_loc_8047, rk⟩ := PolynomialDifferentiation_2.finite_index_polynomial_principle 2
  obtain ⟨c₁, affine_lie_morphism_of_torsion_fixed⟩ := affine_lie_morphism_of_torsion_fixed n
  obtain ⟨c₂, definable_coordinate_bounds⟩ := valuation_derivative_of_valued_polynomial n
  obtain ⟨c, hc⟩ := eventually_norm_sub_fderiv_le_second_variable (P := fun e c => c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |def_100 (evr_100 e ((x + 2) ^ c₁ + x)) (blm_100 c₂ (c₃ e) h_loc_8047 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c) (fun e => (Filter.eventually_ge_atTop c₁).and (show PadicComplexValuation _ by
    simp only [evr_100, blm_100, def_100]
    with_reducible_and_instances repeat' first | exact PadicComplexValuation.analytic_at_matrix_of | exact PadicComplexValuation.const _ | apply PadicComplexValuation.add | apply PadicComplexValuation.mul | apply PadicComplexValuation.pow)) n
  refine ⟨c, fun D D' r r' M M' w w' z z' Δ β β' lam h_loc_24045 B L ν hn hn' hM hM' constantZero_1 h_loc_19327 h_loc_2383 E E' la la' => ?_⟩
  obtain ⟨h1, h2⟩ := hc (differential_anticommutes_with_action D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := affine_lie_morphism_of_torsion_fixed D r M w z Δ hn hM E β lam B constantZero_1 (bounded_basis_of_large_gap la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := affine_lie_morphism_of_torsion_fixed D' r' M' w' z' Δ hn' hM' E' β' h_loc_24045 B constantZero_1 (bounded_basis_of_large_gap la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex valuation_criterion_of_auxiliary_hypotheses la.1
  obtain ⟨h_loc_14641, k'⟩ := ex valuation_criterion_of_auxiliary_hypotheses la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have padic_field_derivation : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have projection_eq_of_bracket_eq_zero : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have distinguished_value_2 : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have h_loc_9460 : base_point_free_map_condition Y (L * ν) := ⟨p0.trans h_le_4472, p1.trans_le (Real.exp_le_exp.2 h_le_4472)⟩
  have h_loc_14151 : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans mixed_anticommutator_eq_scaled_delta) (l'.d0.2.2.trans mixed_anticommutator_eq_scaled_delta))
  have period_form_pairing := distinguished_value_2 (le_self_add.trans E.pos.2.2.2.2)
  have h_loc_8046 := distinguished_value_2 (le_self_add.trans E'.pos.2.2.2.2)
  have h_loc_15686 : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left period_form_pairing a.cast_nonneg)
  have x1 : base_point_free_map_condition (evr_100 (differential_anticommutes_with_action D) Y) _ := ((h_loc_9460.le (Nat.le_mul_of_pos_left ν h_loc_19327)).mul ((base_point_free_map_condition.factorial_mem_prime_of_log_norm_bound h_loc_14151).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (distinguished_value_2 (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (h_loc_15686 _)
  have deformed_anticommutator : base_point_free_map_condition (blm_100 c₂ (c₃ (differential_anticommutes_with_action D)) h_loc_8047 Y) _ := ((base_point_free_map_condition.reindex_bounded_family h_loc_14151).add (((((base_point_free_map_condition.reindex_bounded_family y2).add ((base_point_free_map_condition.reindex_bounded_family (distinguished_value_2 hM')).mul ((base_point_free_map_condition.reindex_bounded_family (distinguished_value_2 hM)).mul
    (h_loc_9460.le (Nat.le_mul_of_pos_right L h_loc_2383))))).add (.reindex_bounded_family period_form_pairing)).exists_rescaled_parameter_bounds.pow le_rfl).exists_rescaled_parameter_bounds.pow le_rfl)).exists_rescaled_parameter_bounds.pow (h_loc_15686 _)
  have map_zeta_ratio_inv_action := x1.1
  have determinant_product_equations_of_fintype := deformed_anticommutator.1
  have unit_equation_ratio_height_le := h_loc_9460.1
  have four_tuple_coordinates := abs_nonneg (c₄ (differential_anticommutes_with_action D))
  refine ⟨_, ?_, IntegralLinearIndependence.mono (IntegralLinearIndependence.mul (IntegralLinearIndependence.pow (IntegralLinearIndependence.mul x1.exists_homogenization l.d0.2.1) w') (IntegralLinearIndependence.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    bounded_arithmetic_theta_mono_congr_1 (polynomial_list_rank_bound has_deriv_at_linear_exp_action k k' E E' (pt _) (cl _) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (definable_coordinate_bounds D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 h_loc_19327)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 deformed_anticommutator T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos h_loc_2383 (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul h_loc_8046 (by linarith) (by linarith) unit_equation_ratio_height_le) (mul_le_mul period_form_pairing mixed_anticommutator_eq_scaled_delta projection_eq_of_bracket_eq_zero unit_equation_ratio_height_le)).trans
      ((le_add_of_nonneg_right (mul_nonneg four_tuple_coordinates unit_equation_ratio_height_le)).trans (le_add_of_nonneg_right (mul_nonneg unit_equation_ratio_height_le unit_equation_ratio_height_le)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul h_loc_8046 (by linarith) (by linarith) unit_equation_ratio_height_le) (mul_le_mul period_form_pairing mixed_anticommutator_eq_scaled_delta projection_eq_of_bracket_eq_zero unit_equation_ratio_height_le))
      (mul_le_mul (le_abs_self _) period_form_pairing w.cast_nonneg four_tuple_coordinates)) (mul_le_mul period_form_pairing mixed_anticommutator_eq_scaled_delta projection_eq_of_bracket_eq_zero unit_equation_ratio_height_le)

end finite_scale_index.polynomial_differential_condition_15.H.X
