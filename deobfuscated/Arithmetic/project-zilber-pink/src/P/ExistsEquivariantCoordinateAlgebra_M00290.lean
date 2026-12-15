import P.ExistsUniformAdjointResidualBound_M65024
import P.ExistsQuarticDuplicationMatrix_M18062
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open Matrix Complex SiegelGeometry Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

def finite_relation_condition (c₀ : FiniteRelationWitnesses g M) (T : WittCoordinateLift (g + r)) (k : Equ_100) (o : analytic_index_space r) (ω : FiniteRelationWitnesses g M → k) (d : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → k) : Prop :=
  ∃ w, (∀ b, (ω b : ℂ) = deriv_div_sub_of_eigenvectors M (local_component_lifting T) c₀ 0 w b) ∧ ∀ c c', is_admissible_matrix.co M T (o, c) ≠ 0 → (d c c' : ℂ) = deriv_div_sub_of_eigenvectors M (local_component_lifting T) c (nonpos_of_binary_coordinates T o) w c'
theorem pos_log_le_log {x E : ℝ} (hE : 1 ≤ E) (h0 : 0 ≤ x) (h : x ≤ E) : posLog x ≤ Real.log E := by
  rw [Real.posLog_eq_log_max_one h0]
  exact Real.log_le_log (by positivity) (max_le hE h)
theorem aeval_mem_of_integral_coeffs {ι G : Type} [Field G] [CharZero G] (K : Subfield G) {x : ι → G} (h : ∀ i, x i ∈ K)
    (P : MvPolynomial ι ℚ) : aeval x P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, eq_ratCast]; exact SubfieldClass.ratCast_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem abs_val_eq_one_of_valuation_eq_one {k : Equ_100} (v : AbsoluteValue k ℝ) (V : ValuationSubring ℂ) (h : ∀ p : k, (p : ℂ) ∈ V ↔ v p ≤ 1) {z : k}
    (e : V.valuation (z : ℂ) = 1) : v z = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    simp at e
  have a := (h z⁻¹).1 ((V.valuation_le_one_iff _).1 (by
    rw [show ((z⁻¹ : k) : ℂ) = (z : ℂ)⁻¹ from rfl, map_inv₀, e, inv_one]))
  rw [map_inv₀] at a
  exact le_antisymm ((h z).1 ((V.valuation_le_one_iff _).1 e.le)) ((inv_le_one₀ (v.pos z0)).1 a)

variable {S : NumberFieldUltrafilterData} {D : ModularDivisibilityData S (analytic_index_space r) (FiniteRelationWitnesses g M) X} {T : ℕ → WittCoordinateLift (g + r)} {𝒟 : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → is_admissible_sequence g M}
theorem ProjectiveBoxChart.exists_equivariant_coordinate_algebra (L : ProjectiveBoxChart D T 𝒟) (χ m) {c : analytic_index_space r → FiniteRelationWitnesses g M} (h : is_admissible_matrix.co M (T m) (none, c none) ≠ 0) : (D.exists_equivariant_coordinate_algebra χ c m : ℂ) =
    ∏ μ, (is_admissible_matrix.co M (T m) (some μ, c (some μ)) / is_admissible_matrix.co M (T m) (none, c none)) ^ D.e χ (some μ) := by
  have e := prod_div_zpow_of_sum_zero (fun o => is_admissible_matrix.co M (T m) (o, c o)) _ (L.sum χ) h
  rw [Fintype.prod_option, div_self h, _root_.one_zpow, one_mul] at e
  rw [e]
  change algebraMap (S.k m) ℂ (D.l χ m * (∏ o, D.x o (c o) ^ D.e χ o) m) = _
  rw [Finset.prod_apply, map_mul, map_prod]
  refine (congrArg (· * _) (L.l χ m)).trans (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun o _ => ?_))
  rw [Pi.pow_apply, map_zpow₀, ← mul_zpow]
  exact congrArg (· ^ _) ((congrArg (_ * ·) (L.x o _ m)).trans (mul_div_cancel₀ _ (L.ne m o)))

theorem ProjectiveBoxChart.projective_chart_valuation_estimate (L : ProjectiveBoxChart D T 𝒟) (tan : coordinate_derivative_realization g M) (exists_uniform_evaluation_bound : bounded_change_of_theta_derivative_coordinates) (h4 : 4 ∣ M) (hM : 0 < M) {𝔲 : Sub r} (ho : ↑D.k₀ = S.o)
    (alg : ∀ x, IsAlgebraic D.k₀ (prime_weight_term S x) → prime_weight_term S x ∈ D.k₀) (exi_138 : ∀ a ∈ D.K, a ∈ S.Pol_101) (pos : ∃ j, D.gen j ∉ D.k₀)
    (wt : (∀ m, @DifferentialHeightData (S.k m) (S.exists_extension_matrix_data m) (D.reduction_of_canonical_height_hypotheses m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0))
    (nz : ∀ j m m', is_admissible_matrix.co M (T m) j ≠ 0 → is_admissible_matrix.co M (T m') j ≠ 0) (rel : ∀ m, D.Rel m = finite_relation_condition (D.c₀ none) (T m) (S.k m))
    (reduction_of_canonical_height_hypotheses : ∀ m, D.reduction_of_canonical_height_hypotheses m = Gal_100 M 𝔲 (T m)) (pp : ∀ χ, subset_polynomial 𝔲 (D.e χ)) : D.AffineRelationSystem where
  o := ho
  alg := alg
  exi_138 := exi_138
  pos := pos
  one := L.tendsto_of_flat_valuation_transfer
  nz o c m m' h := L.conjugate_coordinate_ne_zero.2 (nz _ _ _ (L.conjugate_coordinate_ne_zero.1 h))
  exists_bounded_polynomial_constant χ m h := Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (L.ne m o)) ((L.l χ m).symm.trans (congrArg _ h))
  algebraic_relation_of_cofinite_specializations := L.algebraic_relation_of_cofinite_specializations
  wt := wt
  derivation_coordinate_eq_sum := ⟨_, fun o c b => aeval_mem_of_integral_coeffs D.K.toSubfield (augmented_inverse_family_property (· ∈ D.K) (D.K.algebraMap_mem ⟨_, L.algebraic_relation_of_cofinite_specializations.1⟩)
    (fun e => ⟨D.K.algebraMap_mem ⟨_, L.algebraic_relation_of_cofinite_specializations.2 e⟩, D.K.algebraMap_mem ⟨_, inv_mem (L.algebraic_relation_of_cofinite_specializations.2 e)⟩⟩) (fun _ => zero_mem _)
    fun e => ModularDivisibilityData.frame_generator_lift_property (.inl (o, e))) _, fun δ => (L.exists_product_coeff_of_bounded_degree tan δ).elim fun _ G => L.derivation_coordinate_eq_sum G⟩
  deriv_eq_sub_base_value δ h o c hc := (L.exists_product_coeff_of_bounded_degree tan δ).elim fun _ G => L.deriv_eq_sub_base_value G h o fun m => nz _ _ _ (L.conjugate_coordinate_ne_zero.1 hc)
  characteristic_locus_compatibility δ o ω d h1 h2 := by
    obtain ⟨Δ, G⟩ := L.exists_product_coeff_of_bounded_degree tan δ
    have a1 := eventually_all.2 fun b => Germ.coe_eq.1 ((h1 b).trans (L.exists_integral_adjoint_separator G o b))
    have a2 := eventually_all.2 fun c => eventually_all.2 fun c' => eventually_imp_distrib_left.2
      fun h : ∀ m, is_admissible_matrix.co M (T m) (o, c) ≠ 0 => Germ.coe_eq.1 ((h2 c c').trans (L.deriv_coordinate_ratio G o h c'))
    filter_upwards [a1, a2] with m a1 a2
    rw [rel]
    exact ⟨_, a1, fun c c' h => a2 c c' fun m' => nz _ _ _ h⟩
  valuation_condition_12 := by
    obtain ⟨n, hn⟩ := exists_uniform_evaluation_bound g M h4 hM
    refine ⟨n * (2 + Fintype.card (FiniteRelationWitnesses g M) * 2), fun m v E o c hE h2 hu hc hb => ?_⟩
    have inverse_matrix_relations : 0 < E := zero_lt_one.trans_le hE.1
    obtain ⟨A, a1, a2⟩ := hn (local_component_lifting (T m)) (L.mem m).2 (S.k m) (D.c₀ none) c (nonpos_of_binary_coordinates (T m) o) (D.u · m)
      (fun c' => D.x o c' m / D.x o c m) v (Real.log E) (L.ζ m ▸ (D.ζ m).2) (coeff_none_eq_eval (M := M) (L.mem m).1 _ ▸ L.ne m none)
      (L.affine_evaluation_ne_zero.2 (L.conjugate_coordinate_ne_zero.1 hc)) (fun c' => ⟨L.u c' m, L.coordinate_ratio_cast o c c' m, hb c'⟩) (Real.log_nonneg hE.1)
      (by rw [Real.exp_log inverse_matrix_relations]; exact hE.2)
    refine ⟨A, fun b c' => (a1 b c').trans ?_, fun ω d h b => ?_⟩
    · have evr_100 := pos_log_le_log hE.1 (v.nonneg _) h2
      have blm_100 := Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ =>
        add_le_add (pos_log_le_log hE.1 (v.nonneg _) (hu e).1) (pos_log_le_log hE.1 (v.nonneg _) (hu e).2)
      rw [nsmul_eq_mul, Finset.card_univ] at blm_100
      rw [← Real.le_log_iff_exp_le (pow_pos inverse_matrix_relations _), Real.log_pow, Nat.cast_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl evr_100) blm_100).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
      push_cast
      ring
    · rw [rel] at h
      obtain ⟨w, r1, r2⟩ := h
      refine Subtype.ext ((r1 b).trans ((a2 w b).trans ((map_sum (algebraMap (S.k m) ℂ) _ _).trans
        (Finset.sum_congr rfl fun c' _ => ?_)).symm))
      rw [← r2 c c' (L.conjugate_coordinate_ne_zero.1 hc)]
      rfl
  tor m v c χ V hb hV h := by
    refine abs_val_eq_one_of_valuation_eq_one v V hV ?_
    by_contra hn
    rw [L.exists_equivariant_coordinate_algebra χ m (L.conjugate_coordinate_ne_zero.1 (hb none).1)] at hn
    refine h (reduction_of_canonical_height_hypotheses m ▸ ⟨_, c, fun Z int_109 => ?_, fun o c' => ?_, hn⟩)
    · have := (pp χ).2 Z int_109
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (V.valuation_le_one_iff _).2 ((hV _).2 ((hb o).2 c'))
      rwa [L.coe_div_eq_coeff_div, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (L.conjugate_coordinate_ne_zero.1 (hb o).1)))] at this

theorem ProjectiveBoxChart.fin (L : ProjectiveBoxChart D T 𝒟) (hD : D.AffineRelationSystem) [Nonempty (FiniteRelationWitnesses g M)] (h0 : integral_differential_tensor_lattice) (h_arg_10914 : polynomial_atlas_arithmetic_condition) (pow_dvd_of_mem_sup_span : dedekind_lift_condition_1) (flow : eventual_vanishing_along_polynomial_ode)
    (tan : coordinate_derivative_realization g M) (K : Subfield ℂ) (hK : ∀ a ∈ K, bilinear_mem_span_of_mem_span S.𝒰 (fun _ => a) ∈ D.k₀)
    (h : ∀ m (Δ : WittCoordinateLift (g + r)) (Z : WittCoordinateLift r), Δ.IsSymm → local_component_lifting Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (is_admissible_complex_matrix g r M ⊕ X) K,
      (∀ m, aeval (adjoin_image_eq_top_of_base_change D.c₀ D.e (T m)) f = 0) → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (adjoin_image_eq_top_of_base_change D.c₀ D.e (analytic_at_orbit_coordinates (T m) Δ Z s)) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), adjoin_image_eq_top_of_base_change D.c₀ D.e (analytic_at_orbit_coordinates (T m) Δ Z s) j = adjoin_image_eq_top_of_base_change D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.exists_quartic_duplication_matrix h0 h_arg_10914 pow_dvd_of_mem_sup_span
  obtain ⟨Δ, G⟩ := L.exists_product_coeff_of_bounded_degree tan δ
  obtain ⟨Z, int_109, tr, ev⟩ := L.exists_integral_curve_on_compact G flow K hK h1 h2
  have := derivation_of_coordinate_derivatives (d := 0) (tr j) (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq
    (h m _ _ (G.1 m).1 (G.1 m).2 (int_109 m) hm j))
  simp only [orbit_coordinates_zero, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (prod_scaled_conjugates_eq_minpoly (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (prod_scaled_conjugates_eq_minpoly (L.l χ))).trans this)

end is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
