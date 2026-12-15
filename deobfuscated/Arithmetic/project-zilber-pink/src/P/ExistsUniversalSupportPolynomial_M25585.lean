import P.PrimeQuotientSubstitutionRelations_M89595

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
open MvPowerSeries (C X constantCoeff)
variable {p m n l N : ℕ} {R S A B W O T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] [CommRing O] [CommRing T]
  {H : WeightedLieBasis n l} {μ : Fin l → ℤ}

def sign_order_data : Prop := uniform_matrix_algebra_condition fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], (∀ n : ℕ, n.Coprime p → IsUnit (n : A)) →
  ∀ Λ, ∀ g ∈ growth_subalgebra.G e.H Λ (⊤ : Subring A), ProductFieldAutomorphism e.H.L g
theorem invariant_form_period (rel : growth_subalgebra.siegel_family_number_field_valuation_condition) : sign_order_data := fun _ _ g _ => (rel _ _ g.H g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k Λ s m => by
  subst u
  exact ((h.2 Λ A ⊤ ((k _ ((prod_vars_is_homogeneous.coprime_iff_not_dvd.2 fun d => l.not_ge (prod_vars_is_homogeneous.dvd_factorial.1 d)).symm)).exists_left_inv.imp
    fun _ b => ⟨trivial, b⟩)).2.1 s m).1⟩
theorem uniform_prime_ring_condition : uniform_matrix_algebra_condition fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], comm_ring_condition p A → BoundedLieFiltration.PairedRepresentationBounds e.H e.μ A := fun _ _ g _ =>
  (lie_word_functional_of_index_bounds g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k => by
    subst u
    exact (h.2 p _ prod_vars_is_homogeneous l (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit)).2 A _ k.2 (Ideal.mem_span_singleton_self _)⟩
theorem paired_splitting_comparison (el : polynomial_integrality_principle) (q : p.Prime) (h : comm_ring_condition p S) {η : R →+* S} (exists_unique_adic_variable_lift : ring_hom_condition_1 p η) {I : Ideal B} (c : IsAdicComplete I B) (k : (p : B) ∈ I)
    {y y' : S →+* B} (u : ∀ s, y s - y' s ∈ I) (v : y.comp η = y'.comp η) : y = y' :=
  (el p R S B η q h exists_unique_adic_variable_lift I c k _ ((mk I).comp y') rfl).unique ⟨RingHom.ext fun s => Ideal.Quotient.eq.2 (u s), v⟩ ⟨rfl, rfl⟩
theorem exists_right_inverse_up_to_prime_power (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (u : ∀ Λ, ∀ g ∈ growth_subalgebra.G H Λ (⊤ : Subring W), ProductFieldAutomorphism H.L g) {σ : W →+* W} {x} (h : x ∈ PeriodPairCorrespondence p H μ σ N) :
    ∃ x', x * x' = (p : W) ^ (4 * N) • 1 := by
  obtain ⟨ν, g, a, b, rfl⟩ := h
  refine ⟨g⁻¹ * integral_exponent_matrix p H (-μ) N (-ν) W, ?_⟩
  rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ (dyadic_weighted_fiber_estimate (u _ _ a.1).1), integral_exponent_matrix, integral_exponent_matrix, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
  refine congrArg _ (funext fun i => ?_)
  have a := abs_le.1 (w i)
  have b := abs_le.1 (b i)
  simp only [dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul, Pi.smul_apply, mul_one, ← pow_add]
  obtain h | h | h : H.wt i ⬝ᵥ μ = -1 ∨ H.wt i ⬝ᵥ μ = 0 ∨ H.wt i ⬝ᵥ μ = 1 := by omega
  all_goals rw [h]; congr 1; omega
theorem is_unit_of_map_is_unit_1 (h : comm_ring_condition p A) (k : (differential_lie_comparison_reindex p A).IsMaximal) (k' : differential_lie_comparison_reindex p B ≠ ⊤) (f : A →+* B) {g : transform_compatible n A} (u : IsUnit (g.map f)) : IsUnit g :=
  (isUnit_iff_isUnit_det g).2 (is_unit_of_not_dvd h k fun d => k' (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 (f.map_det g ▸ prime_dvd_map f d)) (dyadic_weighted_fiber_estimate u)))
theorem fourier_jacobi_matrix_estimate (w : FourierJacobiConditions p W) (h : comm_ring_condition p T) (k : differential_lie_comparison_reindex p T ≠ ⊤) (j : W →+* A) (z : A →+* T) {x x' y : transform_compatible n W} {a b ε : transform_compatible n A} {g : transform_compatible n T}
    (i : x * x' = (p : W) ^ N • 1) (transform_germ_index : IsUnit a) (ub : IsUnit b) (h_loc_903 : IsUnit ε) (invariant_form_functional : IsUnit g)
    (e : (b * y.map j * ε).map z = g * (a * x.map j * ε).map z) :
    ∃ c, IsUnit c ∧ b * y.map j * ε = c * (a * x.map j * ε) ∧ c.map z = g := by
  have s := saturated_of_maximal w.2.2.1 k (z.comp j)
  have va : IsUnit (a.map z) := transform_germ_index.map z.mapMatrix
  have vb : IsUnit (b.map z) := ub.map z.mapMatrix
  simp only [Matrix.map_mul, ← mul_assoc] at e
  replace e : y.map (z.comp j) = (b.map z)⁻¹ * g * a.map z * x.map (z.comp j) := vb.mul_left_cancel
    (((h_loc_903.map z.mapMatrix).mul_right_cancel e).trans (by
      simp only [mul_assoc]; exact (mul_nonsing_inv_cancel_left _ _ (dyadic_weighted_fiber_estimate vb)).symm))
  have e' : (y * x').map (z.comp j) = (p : T) ^ N • ((b.map z)⁻¹ * g * a.map z) := by
    rw [Matrix.map_mul, e, mul_assoc, ← Matrix.map_mul, i, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
      mul_smul_comm, mul_one, map_pow, map_natCast]
  choose c hc using fun r t => mem_ideal_power_of_constant_mul_mem s h.1 N _ ⟨_, congrFun₂ e' r t⟩
  have q : (of c).map (z.comp j) = (b.map z)⁻¹ * g * a.map z := Matrix.ext fun r t => (h.1.pow N).1 (Eq.trans (by
    simp [hc]) (congrFun₂ e' r t))
  obtain rfl : y = of c * x := Matrix.map_injective (injective_of_saturated s w.2.1 h.1) (e.trans (by rw [← q]; exact Matrix.map_mul.symm))
  refine ⟨b * (of c).map j * a⁻¹, (ub.mul ((is_unit_of_map_is_unit_1 w.2.1 w.2.2.1 k _ (q ▸ ((isUnit_nonsing_inv_iff.2 vb).mul invariant_form_functional).mul va)).map
    j.mapMatrix)).mul (isUnit_nonsing_inv_iff.2 transform_germ_index), ?_, ?_⟩
  · simp only [Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_left _ _ (dyadic_weighted_fiber_estimate transform_germ_index)]
  · rw [Matrix.map_mul, Matrix.map_mul, map_weighted_eval_sum_iff (dyadic_weighted_fiber_estimate transform_germ_index), show ((of c).map j).map z = _ from q, mul_assoc _ g,
      mul_nonsing_inv_cancel_left _ _ (dyadic_weighted_fiber_estimate vb), mul_nonsing_inv_cancel_right _ _ (dyadic_weighted_fiber_estimate va)]
theorem map_matrix_triple_product {V : RingExtensionWithParameters p W m} (ρ : V.S →+* A) (π : R →+* V.S) (g : transform_compatible n V.S) (x : transform_compatible n W) (ε : transform_compatible n R) :
    (g * x.map V.j * ε.map π).map ρ = g.map ρ * x.map (ρ.comp V.j) * ε.map (ρ.comp π) := by
  rw [Matrix.map_mul, Matrix.map_mul]; rfl
theorem saturated_power_series_map {f : A →+* B} (s : IsSaturated_1 p f) : IsSaturated_1 p (MvPowerSeries.map (σ := Fin m) f) := fun a ⟨b, h⟩ => by
  have k : ∀ (A : Type) [CommRing A] (b : RankedValueSpace.BasePointFreeForms m A) d, MvPowerSeries.coeff d ((p : RankedValueSpace.BasePointFreeForms m A) * b) = (p : A) * MvPowerSeries.coeff d b :=
    fun A _ b d => by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  choose c hc using fun d => s (MvPowerSeries.coeff d a) ⟨_, (congrArg (MvPowerSeries.coeff d) h).trans (k B b d)⟩
  exact ⟨c, MvPowerSeries.ext fun d => (hc d).trans (k A c d).symm⟩
theorem variable_dvd_sub_constant (s : RankedValueSpace.BasePointFreeForms 1 A) : (X 0 : RankedValueSpace.BasePointFreeForms 1 A) ∣ s - C (constantCoeff s) := MvPowerSeries.X_dvd_iff.2 fun d h => by
  obtain rfl : d = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p}
theorem action_order_of_bounded_correction {j : e.W →+* O} {φ} (h : bounded_correction_condition e j φ) : action_order_condition p φ φ (RingHom.id O) := ⟨h.1, h.2.2.2, h.2.1, rfl, ring_hom_condition_id⟩
def parabolic_automorphism_condition_1 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => universal_derivation_condition e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ exists_subgroup_matrix_decomposition D p 3, ∀ κ₂ ∈ exists_subgroup_matrix_decomposition D p 3,
  ∀ x₁ x₂ Γ (g : transform_compatible e.s.N O), transform_compatible_at e a φ x G → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) → IsUnit g → subspace_weight e N a a₁ κ₁ j x x₁ Γ →
    subspace_weight e N a a₂ κ₂ j x x₂ (g * Γ) → subspace_weight e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
theorem exists_universal_support_polynomial (w : automorphic_norm_condition_1) (sum_range_double_even_odd : translation_integral_polynomial_condition) (eval_sum_smul_basis : mv_polynomial_integrality) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (invariant_form_period : sign_order_data) (zero_free_polydisc_iff_ring_bifiltration : subspace_weight_under_matrix_action) (pr : polynomial_coefficient_condition_1) (affine_row_derivative : matrix_algebra_action_order_lifting) (st : lattice_span_and_multiple_condition) (exists_ring_maps_with_nilpotent_images : weighted_residue_bound) : parabolic_automorphism_condition_1 :=
  predicate_modus_ponens invariant_form_period <| predicate_modus_ponens zero_free_polydisc_iff_ring_bifiltration <| predicate_modus_ponens pr <| predicate_modus_ponens affine_row_derivative <| predicate_modus_ponens st <| predicate_modus_ponens exists_ring_maps_with_nilpotent_images <| determinant_equations_of_extension fun D 𝒞 p _ e _ h3 _ exists_ring_maps_with_nilpotent_images _ st _ affine_row_derivative _ pr _ zero_free_polydisc_iff_ring_bifiltration _ invariant_form_period M scaled_observable_family a m O _ j φ o N x G
    a₁ m₁ a₂ m₂ κ₁ k₁ κ₂ k₂ x₁ x₂ Γ g F h invariant_form_functional P₁ P₂ => by
  have k := exists_nonarchimedean_approximation w e.toLoc
  obtain ⟨J, φ₀, I, T, _, ψ, i, z, l, nb, u, e1, e2⟩ := affine_row_derivative M scaled_observable_family a m O j φ x G (4 * N + 1) (action_order_of_bounded_correction o)
    (pr M scaled_observable_family a m a₁ m₁ N κ₁ O j x x₁ Γ o.1 o.2.2.2 P₁) F h
  have Q₁ := ((zero_free_polydisc_iff_ring_bifiltration _ N a m a₁ m₁ κ₁ O j x x₁ Γ).2 P₁).1 T i
  have Q₂ := ((zero_free_polydisc_iff_ring_bifiltration _ N a m a₂ m₂ κ₂ O j x x₂ _).2 P₂).1 T i
  rw [e1, e2] at Q₁ Q₂
  obtain ⟨T₁, _, ψ₁, i₁, n₁, l₁, V₁, w₁, π₁, y₁, g₁, u₁, ⟨-, -, h₁, a1, F₁⟩, evr_100, blm_100, def_100⟩ :=
    st N M scaled_observable_family a m J φ₀ I l nb a₁ m₁ κ₁ k₁ T ψ z _ _ u.self Q₁
  obtain ⟨T₂, _, ψ₂, i₂, n₂, -, V₂, w₂, π₂, y₂, g₂, finite_index_system_data, ⟨-, -, h₂, a2, F₂⟩, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ :=
    st N M scaled_observable_family a m J φ₀ I l nb a₂ m₂ κ₂ k₂ T₁ ψ₁ (i₁.comp z) _ _ u₁.self (((zero_free_polydisc_iff_ring_bifiltration _ N a m a₂ m₂ κ₂ T _ _ _ _).2 Q₂).1 T₁ i₁)
  obtain ⟨Y, ρ₁, ρ₂, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := prod_map_permuted_ratio k eval_eq_zero_of_aeval_eq_zero_of_indep eval_sum_smul_basis h₁ h₂
  obtain ⟨v, s1, rfl⟩ := mul_pow_add_sq_le T₂ (i₂.comp w₁) w₂ finite_index_system_data.1.2 (by rw [c1, ← evr_100]; rfl)
  obtain ⟨n', q⟩ := exists_right_inverse_up_to_prime_power (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) (invariant_form_period _ fun _ => is_unit_of_coprime_adic k.2.1.2) l₁
  replace F₁ := F₁.pull w sum_range_double_even_odd eval_sum_smul_basis r1
  replace F₂ := F₂.pull w sum_range_double_even_odd eval_sum_smul_basis r2
  have d1 := map_matrix_triple_product ρ₁ π₁ g₁ n₁ I.e
  have d2 := map_matrix_triple_product ρ₂ π₂ g₂ n₂ I.e
  rw [r1.1] at d1
  rw [r2.1, add_le_mul_add_div] at d2
  obtain ⟨c, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩ := fourier_jacobi_matrix_estimate k finite_index_system_data.1 finite_index_system_data.2.1.ne_top Y.j v (y := n₂) q (a1.1.map ρ₁.mapMatrix) (a2.1.map ρ₂.mapMatrix)
    (I.fr.1.1.1.map (ρ₁.comp π₁).mapMatrix) (invariant_form_functional.map (i₂.comp (i₁.comp i)).mapMatrix) ((congrArg (Matrix.map · v) d2).symm.trans
      (curve_point_vanishing_of_fiber_hypotheses.trans ((Matrix.map_mul (f := i₂.comp (i₁.comp i))).trans (congrArg _ ((congrArg (Matrix.map · i₂) def_100).symm.trans
        ((congrArg (fun f : _ →+* T₂ => Matrix.map _ f) s1).symm.trans (congrArg (Matrix.map · v) d1)))))))
  rw [d2.trans (curve_point_bound_of_auxiliary_bounds.trans (congrArg _ d1.symm)), ← RingHom.comp_assoc, add_le_mul_add_div] at F₂
  have := ((zero_free_polydisc_iff_ring_bifiltration _ 0 a₁ m₁ a₂ m₂ _ _ _ _ _ _).2 (exists_ring_maps_with_nilpotent_images M scaled_observable_family a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ Y _ _ _ _ c integer_ring_criterion_of_saturation F₁ F₂)).1 T₂ v
  rw [valuation_extension_of_approximation, ← r2.sec_103, ← h₂.sec_103, c1, ← RingHom.comp_assoc y₁, s1, RingHom.comp_assoc y₁, blm_100, ← RingHom.comp_assoc y₂, c2,
    RingHom.comp_assoc J.j, RingHom.comp_assoc J.j, ← e2] at this
  exact ((zero_free_polydisc_iff_ring_bifiltration _ 0 a₁ m₁ a₂ m₂ _ O j x₁ x₂ g).1 T₂ _).2.2 ((action_order_of_bounded_correction o).exists_nsmul_mem_lattice_span ((u.comp u₁).comp finite_index_system_data)) finite_index_system_data.1.1 this

def polynomial_coefficient_condition_47 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => universal_derivation_condition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ exists_subgroup_matrix_decomposition D p 3,
  ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → transform_compatible_at e a φ' x G → transform_compatible_at e a' φ' x' G' → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) →
    com_120 φ' G G' Γ → RingBifiltration e.H e.μ Γ → subspace_weight e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → subspace_weight e N a a' κ (PowerSeries.C.comp j) x x' Γ
theorem polynomial_criterion_of_basis_eval (w : automorphic_norm_condition_1) (el : polynomial_integrality_principle) (eval_sum_smul_basis : mv_polynomial_integrality) (sr : prime_ideal_condition_5) (derivation_triple : ideal_condition_6) (germ_rigidity_of_local_constancy : polynomial_descent_of_iterate) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_1) (invariant_form_period : sign_order_data) (zero_free_polydisc_iff_ring_bifiltration : subspace_weight_under_matrix_action) (pr : polynomial_coefficient_condition_1) (affine_row_derivative : matrix_algebra_action_order_lifting) (st : lattice_span_and_multiple_condition)
    (exists_valuation_comparison_family : valuation_polynomial_condition_4) : polynomial_coefficient_condition_47 := predicate_modus_ponens (toE (toP derivation_triple)) <| predicate_modus_ponens (toE (toP germ_rigidity_of_local_constancy)) <| predicate_modus_ponens arithmetic_analytic_parametrization_base_change <| predicate_modus_ponens invariant_form_period <| predicate_modus_ponens zero_free_polydisc_iff_ring_bifiltration <| predicate_modus_ponens pr <| predicate_modus_ponens affine_row_derivative <| predicate_modus_ponens st <| predicate_modus_ponens exists_valuation_comparison_family <|
  determinant_equations_of_extension fun D 𝒞 p _ e _ h3 _ exists_valuation_comparison_family _ st _ affine_row_derivative _ pr _ zero_free_polydisc_iff_ring_bifiltration _ invariant_form_period _ arithmetic_analytic_parametrization_base_change _ germ_rigidity_of_local_constancy _ derivation_triple M scaled_observable_family a m O _ j φ o N a' m' κ k φ' x x' G G' Γ p1 p2 ⟨h_loc_13623, la, f1⟩
    ⟨h_loc_23098, lb, f2⟩ h cm group_action_of_lie_data P => by
  have c0 : PowerSeries.constantCoeff.comp φ' = φ.comp PowerSeries.constantCoeff := RingHom.ext fun s => by
    rw [s.eq_X_mul_shift_add_const]; simp [p1, p2, prod_vars_is_homogeneous.ne_zero]
  obtain ⟨J, φ₀, I, T₀, _, h_loc_16503, i₀, z, l, nb, u₀, e1, e2⟩ := affine_row_derivative M scaled_observable_family a m O j φ _ _ (4 * N + 1) (action_order_of_bounded_correction o)
    (pr M scaled_observable_family a m a' m' N κ O j _ _ _ o.1 o.2.2.2 P) ⟨h_loc_13623, la, map_eval_specialization f1 c0⟩
    ((h.map PowerSeries.constantCoeff).imp fun _ u => u.trans (polynomial_expression_map _).symm)
  have Q := ((zero_free_polydisc_iff_ring_bifiltration _ N a m a' m' κ O j _ _ _).2 P).1 T₀ i₀
  rw [e1, e2] at Q
  obtain ⟨T, _, ψ, i, n, ln, V, v, π, y, g, u, ⟨-, -, h₁, a1, F⟩, evr_100, blm_100, def_100⟩ := st N M scaled_observable_family a m J φ₀ I l nb a' m' κ k T₀ h_loc_16503 z _ _ u₀.self Q
  have u' := u₀.comp u
  obtain ⟨⟨χ, exists_uniform_valuation_bound_of_is_algebraic, -⟩, -, pa, -, -, c1, c2, -⟩ := sr p 1 T ψ prod_vars_is_homogeneous u.1 u.2.2.1
  let ϑ := (MvPowerSeries.renameEquiv O finOneEquiv.symm).toRingEquiv
  let τ : PowerSeries O →+* RankedValueSpace.BasePointFreeForms 1 T := (MvPowerSeries.map (i.comp i₀)).comp ϑ.toRingHom
  have t1 : ∀ c, τ (.C c) = C (i (i₀ c)) := fun c => (congrArg (MvPowerSeries.map (i.comp i₀))
    (MvPowerSeries.rename_C finOneEquiv.symm c)).trans (MvPowerSeries.map_C (i.comp i₀) c)
  have t2 : τ .X = X 0 := (congrArg (MvPowerSeries.map (i.comp i₀)) (MvPowerSeries.rename_X finOneEquiv.symm ())).trans
    (MvPowerSeries.map_X (i.comp i₀) _)
  have matrix_submodule_bound_combined : ∀ s, constantCoeff (τ s) = i (i₀ (PowerSeries.constantCoeff s)) := fun s =>
    congrArg (i.comp i₀) (MvPowerSeries.constantCoeff_rename finOneEquiv.symm s)
  have integral_base_of_positive_level : τ.comp φ' = χ.comp τ := (RingHom.cancel_right (f := ϑ.symm.toRingHom) ϑ.symm.surjective).1 (by
    have a : ∀ c, ϑ.symm (C c) = PowerSeries.C c := fun c => MvPowerSeries.rename_C finOneEquiv.symm.symm c
    have b : ∀ r, ϑ.symm (X r) = PowerSeries.X := fun r => MvPowerSeries.rename_X finOneEquiv.symm.symm r
    exact ((sr p 1 O φ prod_vars_is_homogeneous o.1 o.2.1).2.2.2.2.1 _ _ c1 (C.comp (ψ.comp (i.comp i₀))) (fun _ => X 0 ^ p) fun _ =>
      Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self 0)) _ prod_vars_is_homogeneous.pos).unique
      ⟨RingHom.ext fun c => (congrArg (τ.comp φ') (a c)).trans (((congrArg τ (p2 c)).trans (t1 _)).trans
        (congrArg C (DFunLike.congr_fun u'.2.2.2.1 c).symm)), fun r => (congrArg (τ.comp φ') (b r)).trans ((congrArg τ p1).trans (by rw [map_pow, t2]))⟩
      ⟨RingHom.ext fun c => (congrArg (χ.comp τ) (a c)).trans ((congrArg χ (t1 c)).trans (exists_uniform_valuation_bound_of_is_algebraic.2.2.2 _)),
        fun r => (congrArg (χ.comp τ) (b r)).trans ((congrArg χ t2).trans (exists_uniform_valuation_bound_of_is_algebraic.2.2.1 0))⟩)
  have pm : (p : RankedValueSpace.BasePointFreeForms 1 T) ∈ Ideal.span (insert (p : RankedValueSpace.BasePointFreeForms 1 T) (Set.range X)) := Ideal.subset_span (Set.mem_insert _ _)
  have x0 : ∀ r, τ (x r) - C (v (π (I.x r))) ∈ Ideal.span (insert (p : RankedValueSpace.BasePointFreeForms 1 T) (Set.range X)) := fun r => by
    rw [show v (π (I.x r)) = constantCoeff (τ (x r)) from (DFunLike.congr_fun evr_100 _).trans
      ((congrArg i (DFunLike.congr_fun e1 r).symm).trans (matrix_submodule_bound_combined _).symm)]
    exact Ideal.mem_of_dvd _ (variable_dvd_sub_constant _) (Ideal.subset_span (Or.inr ⟨0, rfl⟩))
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := el p _ _ _ _ prod_vars_is_homogeneous V.pad V.exists_unique_adic_variable_lift _ c2 pm (MvPolynomial.eval₂Hom (C.comp (v.comp V.j)) fun r => τ (x (a.t r)))
    ((mk _).comp (C.comp v)) (MvPolynomial.ringHom_ext (by simp) fun r => by
      simpa [← F.nb.1.1 r] using (Ideal.Quotient.eq.2 (x0 (a.t r))).symm)
  replace s1 := fun r => Ideal.Quotient.eq.1 (DFunLike.congr_fun s1 r)
  have mul_vec_eq_zero_of_det_ne_zero : s.comp V.j = C.comp (v.comp V.j) := RingHom.ext fun c => by simpa using DFunLike.congr_fun s2 (.C c)
  have determinant_product_equations_of_pos : ∀ r, s (V.t r) = τ (x (a.t r)) := fun r => by simpa using DFunLike.congr_fun s2 (.X r)
  have det_102 : s.comp (π.comp I.x) = τ.comp x := paired_splitting_comparison el prod_vars_is_homogeneous ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ (double_pair_ring_condition a) c2 pm
    (fun r => sub_sub_sub_cancel_right _ _ (C (v (π (I.x r))) : RankedValueSpace.BasePointFreeForms 1 T) ▸ sub_mem (s1 _) (x0 r))
    (comp_double_pair_eq fun r => (congrArg s (F.nb.1.1 r)).trans (determinant_product_equations_of_pos r))
  have dominates_ackermann_of_graded_generators : constantCoeff.comp s = v := paired_splitting_comparison el prod_vars_is_homogeneous V.pad V.exists_unique_adic_variable_lift u.1.2 (Ideal.mem_span_singleton_self _) (fun r => by
      simpa using (Ideal.span_le (I := (differential_lie_comparison_reindex p T).comap constantCoeff)).2 (by
        rintro _ (rfl | ⟨r, rfl⟩) <;> simp [Ideal.mem_span_singleton_self]) (s1 r))
    (MvPolynomial.ringHom_ext (fun c => by simpa using congrArg constantCoeff (DFunLike.congr_fun mul_vec_eq_zero_of_det_ne_zero c)) fun r => by
      simpa [determinant_product_equations_of_pos, matrix_submodule_bound_combined] using ((congrArg v (F.nb.1.1 r)).symm.trans
        ((DFunLike.congr_fun evr_100 _).trans (congrArg i (DFunLike.congr_fun e1 _).symm))).symm)
  obtain ⟨n', q⟩ := exists_right_inverse_up_to_prime_power (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) (invariant_form_period _ fun _ => is_unit_of_coprime_adic (exists_nonarchimedean_approximation w e.toLoc).2.1.2) ln
  obtain ⟨map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, -⟩ := exists_valuation_comparison_family M scaled_observable_family a m a' m' N κ V _ _ _ F
  have ok := (((arithmetic_analytic_parametrization_base_change _ a' m').2 _ lb).1)
  obtain ⟨r1, r2⟩ := germ_rigidity_of_local_constancy _ _ _ ok T rfl (Fin 1) _ _ (e.exi_103 a h_loc_13623) (4 * N) (τ.comp x) (fun b => cond b (s.comp y) (τ.comp x'))
    (fun b => cond b ((g * n.map V.j * I.e.map π).map s) (Γ.map τ)) (((I.e.map π)⁻¹ * (n'.map V.j * g⁻¹)).map s) u.1 (by
      rw [cond_true, ← Matrix.map_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix (exists_bounded_projective_scaling I.fr.1.1) π)), mul_assoc,
        ← mul_assoc (n.map _), ← Matrix.map_mul, q, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        smul_mul_assoc, one_mul, mul_smul_comm, mul_nonsing_inv _ (dyadic_weighted_fiber_estimate a1.1), Matrix.map_smul' _ _ _ (map_mul _),
        Matrix.map_one _ (map_zero _) (map_one _), map_pow, map_pow, map_natCast, map_natCast])
    (Bool.rec ⟨induced_homology_map group_action_of_lie_data τ, derivation_triple _ _ _ ((arithmetic_analytic_parametrization_base_change _ a m).2 _ la).1 T _ _ _ _ 1 ψ χ _ _ _ _ _ ok exists_uniform_valuation_bound_of_is_algebraic (map_eval_specialization f1 integral_base_of_positive_level) (map_eval_specialization f2 integral_base_of_positive_level) (compatible_matrix_map cm integral_base_of_positive_level)⟩
      ⟨induced_homology_map lie_bracket_matrix_intertwine s, fun d _ => det_102 ▸ bounded_lie_filtration_comp w eval_sum_smul_basis F.fl pa s h_loc_13623 h_loc_23098 d⟩)
    ((congrArg (RingHom.comp · y) dominates_ackermann_of_graded_generators).trans (blm_100.trans (RingHom.ext fun r => (matrix_submodule_bound_combined _).symm)))
    ((congrArg (fun f : _ →+* T => Matrix.map _ f) dominates_ackermann_of_graded_generators).trans (def_100.trans (Matrix.ext fun r t => (matrix_submodule_bound_combined _).symm)))
  have := ((zero_free_polydisc_iff_ring_bifiltration _ N a m a' m' κ _ _ _ _ _).2 map_ring_bifiltration_exp_mul_exp).1 _ s
  rw [mul_vec_eq_zero_of_det_ne_zero, det_102, show s.comp y = _ from r1, show Matrix.map _ s = _ from r2, ← h₁.sec_103, evr_100, RingHom.comp_assoc J.j, ← e2,
    show C.comp (i.comp (i₀.comp j)) = τ.comp (PowerSeries.C.comp j) from RingHom.ext fun c => (t1 _).symm] at this
  exact ((zero_free_polydisc_iff_ring_bifiltration _ N a m a' m' κ _ _ x x' Γ).1 _ τ).2.2
    (fun r d => by simpa using prime_dvd_map ϑ.symm.toRingHom (saturated_power_series_map ((action_order_of_bounded_correction o).exists_nsmul_mem_lattice_span u') _ d)) pa.1 this

end finite_scale_index.period_coordinate_list
