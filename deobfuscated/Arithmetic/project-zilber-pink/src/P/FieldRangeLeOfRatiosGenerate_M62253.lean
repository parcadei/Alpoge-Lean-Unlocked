import P.MatrixReductionOfAuxiliaryBounds_M66877
import P.IsIntegralOfPrimeLocalTests_M52667
import P.ExistsBaseCoordinatesOfGaloisStableLin_M68341
import P.CoordinateExtensionality_M29533
import P.EventuallyAndOfFieldExtensions_M32523

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.FiniteRelationWitnesses.NoetherianSetSystem
open Set Pointwise
theorem field_range_le_of_ratios_generate {G A : Type} [Group G] [MulAction G A] {Λ : Subgroup G} {T B : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop}
    {K K' : ℕ → Set A → Prop} {V Z : Set A} (q : NoetherianSetSystem Λ T j C C' S S' K K') (k : K δ V) {p : A} (l : p ∈ V)
    (h : ∀ t, t ∈ B ↔ t ∈ T ∧ p ∈ t • V) (z : Z = permuted_coordinate_valuation_gap Λ (⋂₀ ((· • V) '' (B : Set G)))) :
    K' (j * δ) Z ∧ p ∈ Z ∧ ∀ Y, RootCorootAxioms C Y → p ∈ Y → Y ⊆ Z → Y ⊆ V := by
  subst z
  have a : ∀ γ ∈ Λ, p ∈ γ • V → γ • V ∈ (· • V) '' (B : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, (h t).2 ⟨m.1, m.2 V (q.c.dot_product_ad_eq k) ▸ l⟩, (m.2 V (q.c.dot_product_ad_eq k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have c := q.analytic_growth_bound_of_local_estimates (B := B) k (fun t u => ((h t).1 u).1) (o.imp fun _ => And.left)
  refine ⟨(q.mem_level_three_of_related c).2, subset_valuation_closure (by rintro _ ⟨t, m, rfl⟩; exact ((h t).1 m).2), fun Y s b d => ?_⟩
  obtain ⟨μ, m', e'⟩ := q.complexity_select_option s (q.c.dot_product_ad_eq c) d
  refine e'.trans ((q.germ_rigidity_of_local_constancy (q.t μ m') (q.c.dot_product_ad_eq c) (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _)))
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u ((h u).1 z).1))
    (((e'.trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm) b))
end PolynomialMethods.B.FiniteRelationWitnesses.NoetherianSetSystem

namespace PolynomialMethods.F
open finite_scale_index finite_scale_index.RationalBoxApproximation Matrix MvPolynomial PolynomialMethods.B.FiniteRelationWitnesses Pointwise
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
def level_orbit_membership_transfer : Prop := indexed_box_principle fun D M κ' _ θ' => ∀ (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯 k 𝔉 c, D.Base 3 θ 𝒯 → (∀ i, D.OrthogonalTripotentDecomposition M k (θ' · i)) →
  coordinate_polynomial_complexity D θ 𝔉 c → coordinate_polynomial_complexity D θ' 𝔉 fun δ e => 2 ^ M ^ D.n ^ 2 * c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e
variable (lv : finite_scale_index.F.CanonicalHeights_1) {D : IsHypersurfacePresentation} {M δ : ℕ} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {V : Set (complex_coordinate_condition D.n ℝ)}
include lv
theorem index (M0 : 0 < M) : sta_100 D.L D.y₀ (D.norm_kronecker_eq_mul M) (M ^ D.n ^ 2) := by
  classical
  have : NeZero M := ⟨M0.ne'⟩
  choose! t t1 t2 using fun (a : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ, γ ∈ D.norm_kronecker_eq_mul 1 ∧ ∀ i j, (γ.1 i j : ZMod M) = a i j) => h
  refine ⟨fun _ u => algebraic_adjoin_of_dimension_gap lv u, Finset.univ.image t, Finset.card_image_le.trans (by simp [sq, pow_mul]), fun γ u => ?_⟩
  obtain ⟨a, e⟩ : ∃ a : Fin D.n → Fin D.n → ZMod M, ∀ i j, (γ.1 i j : ZMod M) = a i j := ⟨_, fun _ _ => rfl⟩
  refine ⟨t a, Finset.mem_image_of_mem t (Finset.mem_univ _), ((lv D M).1 _).2
    ⟨algebraic_adjoin_of_dimension_gap lv (mul_mem (inv_mem (t1 a ⟨γ, mem_unit_bound_of_transformation lv u, e⟩)) (mem_unit_bound_of_transformation lv u)), fun i j => ?_⟩⟩
  rw [show ((t a)⁻¹ * γ).1 - 1 = (t a)⁻¹.1 * (γ.1 - (t a).1) by rw [mul_sub, Units.inv_mul]; rfl, mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    ((t2 a ⟨γ, mem_unit_bound_of_transformation lv u, e⟩ l j).trans (e l j).symm)) _
variable (fr : weighted_irreducibility_automorphism_condition) (ho : analytic_differential_condition_7)
include fr ho
theorem bounded_polynomial_family_univ (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (B : D.Base M θ 𝒯) (h : CutOutInWeight_1 D.L D.y₀ (D.norm_kronecker_eq_mul M) δ V) : is_relative_polynomial_zero_locus D.X θ Set.univ δ V := by
  have le : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 1 := fun _ u => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv u)
  obtain ⟨d, d0, has_deriv_at_linear_exp_action, up, -⟩ := PadicComplexRealization.coordinate_extensionality lv fr ho le
  obtain ⟨k, com_109, transform_polynomial_pair⟩ := B.full
  obtain ⟨T, t, rfl⟩ := h
  have : ∀ f ∈ T, ∃ P, CommonFormallyEtaleHypersurfaceChart Set.univ δ P ∧ ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → (f F = 0 ↔ eval (θ y) P = 0) := fun f u => by
    obtain ⟨j, l, a⟩ := t f u
    obtain ⟨φ, b, e⟩ := up f j a
    obtain ⟨P, p, c⟩ := (transform_polynomial_pair j (φ ^ k)).1 ⟨(dyadic_quadratic_valuation_bound D).pow_mem ((zero_free_polydisc_iff_ring_bifiltration D _ le).1 ⟨j, b⟩) k, adic_lifting_conditions_pow b.2.1 k⟩
    refine ⟨P, ⟨⟨j, l, p⟩, fun _ => trivial⟩, fun y F w => ?_⟩
    rw [← c y w.1, Pi.pow_apply, pow_eq_zero_iff com_109.ne', ← e y F w, mul_eq_zero, or_iff_left (pow_ne_zero _ (d0 y F w))]
  choose! P p1 p2 using this
  refine ⟨P '' T, Set.forall_mem_image.2 p1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_image]
  exact ⟨fun h f v => (has_deriv_at_linear_exp_action y u).elim fun F w => (p2 f v y F w).1 (h f v F w), fun h f v F w => (p2 f v y F w).2 (h v)⟩
theorem adjoin_generator_comparison (ch : differential_continuity_condition_36) (nu : finite_fiber_closure) (M0 : 0 < M) (B : D.Base M θ 𝒯) {k : ℕ} (w : ∀ i, D.OrthogonalTripotentDecomposition M k (θ · i))
    (h : is_relative_polynomial_zero_locus D.X θ Set.univ δ V) : CutOutInWeight_1 D.L D.y₀ (D.norm_kronecker_eq_mul M) (k * (δ + Fintype.card κ)) V := by
  obtain ⟨d, d0, has_deriv_at_linear_exp_action, -, exi_145⟩ := PadicComplexRealization.coordinate_extensionality lv fr ho (Γ := D.norm_kronecker_eq_mul M) fun _ u => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv u)
  obtain ⟨𝒢, g, rfl⟩ := h
  have : ∀ p : 𝒢 × 𝒯, ∃ f, (∃ j ≤ k * (δ + Fintype.card κ), IsForm_1 D.L D.y₀ (D.norm_kronecker_eq_mul M) j f) ∧ ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F →
      (f F = 0 ↔ (∏ i ∈ p.2.1, θ y i) * eval (θ y) p.1.1 = 0) := fun ⟨⟨P, u⟩, T, v⟩ => by
    obtain ⟨⟨j, l, p⟩, -⟩ := g P u
    have la : AdicLiftingConditions D (D.norm_kronecker_eq_mul M) (k * (j + T.card)) fun y => (∏ i ∈ T, θ y i) * eval (θ y) P := fun γ a y b => by
      have : θ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ k • θ y := funext fun i => (w i).2 γ a y b
      simp only [this, is_admissible_matrix.homogeneous_ideal_vanishes_smul p, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]; ring
    obtain ⟨f, a, b⟩ := exi_145 _ _ ((dyadic_quadratic_valuation_bound D).mul_mem (mul_prod_mem_lie_word_functional fun i _ => B.integral_of_derivation_valuation_bounds i) (mv_polynomial_eval_mem B.integral_of_derivation_valuation_bounds P)).1 la
      (PadicComplexRealization.filtered_independent_frame lv ch nu M0 B v (mv_polynomial_eval_mem B.integral_of_derivation_valuation_bounds P).2 la fun _ => rfl)
    exact ⟨f, ⟨_, Nat.mul_le_mul_left k (Nat.add_le_add l T.card_le_univ), a⟩, fun y F x => by
      rw [b y F x, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (d0 y F x))]; rfl⟩
  choose f f1 f2 using this
  refine ⟨Set.range f, Set.forall_mem_range.2 f1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_range]
  obtain ⟨T, t, n⟩ := B.model.exists_bounded_eliminant_of_invariant_family y u
  obtain ⟨F, x⟩ := has_deriv_at_linear_exp_action y u
  exact ⟨fun h p F x => (f2 p y F x).2 (mul_eq_zero_of_right _ (h _ p.1.2)),
    fun h P v => (mul_eq_zero.1 ((f2 (⟨P, v⟩, ⟨T, t⟩) y F x).1 (h _ F x))).resolve_left n⟩
theorem exists_period_growth_index (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (ch : differential_continuity_condition_36) (nu : finite_fiber_closure) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (exists_valuation_comparison_family : dehomogenization_coeff_spec_1) (exists_bezout_on_zero_locus : PolynomialMethods.B.finite_encoding_bound) (galois_valuation_estimate : PolynomialMethods.B.cut_out_in_weight_translate_and_iterate) : level_orbit_membership_transfer := by
  intro D M κ' _ θ' h_arg_14064 M0 lie_word_functional_list B' κ _ θ 𝒯 k 𝔉 c B w h δ e V e0 v X S u exists_minor_with_bounded_coordinates_1 hS lt
  classical
  have le : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 1 := fun _ u => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv u)
  obtain ⟨T, t, q⟩ := definable_chart_fiber_condition lv exists_valuation_comparison_family exists_bezout_on_zero_locus galois_valuation_estimate (index lv M0) (index lv three_pos) (fun γ g => ((lv D 3).1 γ).2 ⟨algebraic_adjoin_of_dimension_gap lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 lie_word_functional_list).trans ((((lv D M).1 γ).1 g).2 i j)⟩) (isi_100 lv)
  rw [show Closed_1 D.L D.y₀ (D.norm_kronecker_eq_mul M) = SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ') from funext fun W => propext
    ((exists_valuation_comparison_family D _ le W).trans (((zero_free_polydisc_iff_ring_bifiltration D _ le).2.1 W).trans (symplectic_comparison_of_auxiliary_bounds D M _ _ _ M0 lie_word_functional_list B' W).symm))] at q
  let := map_tensor_action_1 D.n
  have kronecker_mul_vec_apply_1 := adjoin_generator_comparison lv fr ho ch nu M0 B' w v
  obtain ⟨A, -, a⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := T.powerset)
    (f := fun p => T.filter (p ∈ · • V)) (b := c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e * X ^ (1 / (e : ℝ)))
    (fun _ _ => Finset.mem_powerset.2 (Finset.filter_subset _ _)) (lt_of_le_of_lt (by
      rw [Finset.card_powerset, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right two_pos t)) (by positivity)) lt)
  have pt := fun p (m : p ∈ S.filter fun p => T.filter (p ∈ · • V) = A) => q.field_range_le_of_ratios_generate (B := A) kronecker_mul_vec_apply_1 (hS p (Finset.mem_filter.1 m).1).1
    (fun t => (Finset.mem_filter.1 m).2 ▸ Finset.mem_filter) rfl
  obtain ⟨p₀, m₀⟩ := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) a))
  obtain ⟨p, m, p', m', y, z, mixed_anticommutator_eq_scaled_delta, y2, rfl, h_le_4472, distinguished_value_2, h_loc_9460⟩ := h _ e _ e0 (bounded_polynomial_family_univ lv fr ho zero_free_polydisc_iff_ring_bifiltration B (pt p₀ m₀).1) X _ u exists_minor_with_bounded_coordinates_1
    (fun p m => ⟨(pt p m).2.1, (hS p (Finset.mem_filter.1 m).1).2⟩) a
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := finite_scale_index.finite_family_element.M.exists_bounded_galois_extension mul_106 B' mixed_anticommutator_eq_scaled_delta
  exact ⟨_, (Finset.mem_filter.1 m).1, p', (Finset.mem_filter.1 m').1, y, z, mixed_anticommutator_eq_scaled_delta, y2, rfl, h_le_4472, distinguished_value_2, fun s o =>
    ⟨(pt _ m).2.2 W tez_100 (twm_100 0 (Metric.mem_ball_self one_pos)) (analytic_tensor_entry _ (q.block_mem_lie_algebra_iff (q.c'.dot_product_ad_eq (pt _ m).1)) fun s o => (h_loc_9460 s o).1) (twm_100 s o), (h_loc_9460 s o).2⟩⟩

end PolynomialMethods.F
