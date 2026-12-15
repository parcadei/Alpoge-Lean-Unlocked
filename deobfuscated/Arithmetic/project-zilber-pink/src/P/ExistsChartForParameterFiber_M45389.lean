import P.SquareCornerBounds_M00159
import P.ExistsRingMapsWithNilpotentImages_M58304
import P.FgAdjoinAndIsTranscendenceBasis_M63070

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.AnalyticPolynomial_3
open Matrix Complex MvPolynomial Filter Topology SiegelGeometry
open PolynomialMatrix_4 (satisfies_lie_constraints mv_polynomial_condition_4 polynomial_index_type_3 analytic_family_order_condition Le)
open SiegelGeometry.N (admissible_witt_coordinate)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem invariant_lie_subalgebra_of_annihilator {ι : Type} [Fintype ι] (U : Submodule ℂ (ι → ℂ)) : ∃ a : Matrix ι ι ℂ, ∀ x, a *ᵥ x = 0 ↔ x ∈ U := by
  classical
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (LinearMap.id - U.subtype ∘ₗ π), fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, sub_eq_zero]
  exact ⟨fun h => h.symm.subst (motive := (· ∈ U)) (π x).2, fun h => (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, h⟩)).symm⟩
theorem exists_multiple_of_eigenvalue_mem {α β : Type} {s : Finset α} (t : Finset β) (f : α → β) (h : ∀ a ∈ s, f a ∈ t) {n : ℕ}
    (k : ∀ Q ⊆ s, (∀ x ∈ Q, ∀ x' ∈ Q, f x = f x') → Q.card ≤ n) : s.card ≤ n * t.card := by
  classical
  exact Finset.card_le_mul_card_image_of_maps_to h n fun y _ => k _ (Finset.filter_subset _ _)
    fun x m x' m' => (Finset.mem_filter.1 m).2.trans (Finset.mem_filter.1 m').2.symm
variable (h_loc_1412 : mv_polynomial_condition_4) (bounded_weighted_family_estimate : AnalyticFieldExtensions_2.tripotent_extension_condition)
include h_loc_1412 bounded_weighted_family_estimate
theorem symplectic_similitude_product_transport {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] {c D : ℕ} {K : LinearApproximation.PolynomialListBounds c} {L : List (LinearApproximation.Mie_100 κ)} (ok : K.ok (2 * D) L)
    {H : ν → polynomial_index_type_3 κ} (h : ∀ a, satisfies_lie_constraints L D (H a)) (z : {x | ∀ a, H a x = 0}.Countable) (P : Finset (κ → ℝ))
    (hP : ∀ x ∈ P, ∀ a, H a x = 0) : P.card ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images (c + 11) (2 * D) := by
  have w := fun a => ((h_loc_1412 κ L D 0 _ 0).2.2.1 (h a)).2.2.2
  have cl : IsClosed {x | ∀ a, H a x = 0} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_eq (((w a).2.2 _ (K.out ok).2.2.1).1 0).continuous continuous_const
  have e : ∀ x, (∑ a, fun x => ‖H a x‖ ^ 2) x = 0 ↔ x ∈ {x | ∀ a, H a x = 0} := fun x => by
    rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp
  replace hP : ↑P ⊆ {x | ∀ a, H a x = 0} := hP
  generalize {x | ∀ a, H a x = 0} = Z at *
  have k : ∀ Q : Finset (κ → ℝ), ↑Q ⊆ {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p} → Q.card ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images (c + 11) (2 * D) := fun Q hQ => by
    have := bounded_weighted_family_estimate c K κ (2 * D) L (∑ a, fun x => ‖H a x‖ ^ 2) ∅ 1 Q ⟨ok, sum_mem fun a _ => (w a).1, le_rfl,
      fun p => ⟨C ((∑ a, fun x => ‖H a x‖ ^ 2) p), (totalDegree_C _).trans_le (Nat.zero_le _), fun x => by
        rw [Finset.piecewise_empty, eval_C]⟩, fun p m => ⟨(e p).2 (hQ m).1, fun _ u => absurd u (Finset.notMem_empty _), fun p' _ =>
          ⟨fun _ _ => by
            rw [Finset.piecewise_empty]
            exact (hQ m).2.mono fun x u v _ i _ => congrFun (u ((e x).1 v)) i, fun u => funext fun i => u i (Finset.notMem_empty i)⟩⟩⟩
    rwa [Real.one_rpow, mul_one, Finset.card_empty, zero_add, Nat.cast_le] at this
  have f : {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p}.Finite := by_contra fun n =>
    let ⟨Q, u, v⟩ := Set.Infinite.exists_subset_card_eq n (LinearApproximation.exists_ring_maps_with_nilpotent_images (c + 11) (2 * D) + 1)
    Nat.not_succ_le_self _ (v.ge.trans (k Q u))
  have := cl.completeSpace_coe
  have := z.to_subtype
  refine k P fun p m => closure_minimal ?_ (f.isClosed.preimage continuous_subtype_val) (dense_iUnion_interior_of_closed
    (fun q : Z => isClosed_singleton (x := q)) (Set.iUnion_of_singleton Z) ⟨p, hP m⟩)
  refine Set.iUnion_subset fun q y u => ?_
  obtain rfl : y = q := interior_subset (s := {q}) u
  rw [mem_interior_iff_mem_nhds, nhds_subtype] at u
  exact ⟨y.2, ((eventually_comap (p := (· = y))).1 u).mono fun x u m => congrArg Subtype.val (u ⟨x, m⟩ rfl)⟩

theorem exists_chart_for_parameter_fiber (l1 : coefficientNorm_1) {g M b₁ b : ℕ} (t : analytic_family_order_condition g M b₁) (hb : b₁ ≤ b) (hg : g ≤ b) (v : HomogeneousDerivationPolynomial g ℝ) (N : ℝ) (U : Submodule ℂ (FiniteRelationWitnesses g M → ℂ))
    (z : {σ ∈ exi_130 g | cont_diff_at_complex_linear_apply v (complex_of_rooted_direction_system σ) = N • complex_of_rooted_direction_system σ ∧ number_field_evaluation_estimate M σ ∈ U}.Countable) (P : Finset (WittCoordinateLift g))
    (hP : ∀ σ ∈ P, admissible_witt_coordinate σ ∧ cont_diff_at_complex_linear_apply v (complex_of_rooted_direction_system σ) = N • complex_of_rooted_direction_system σ ∧ number_field_evaluation_estimate M σ ∈ U) : P.card ≤ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 25 (2 * (1 + b + 2 * (b * b))) := by
  classical
  obtain ⟨J, _, _, L, K, τ, s, c1, c2, -, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_reduction_of_finite_count, polynomial_criterion_of_valuation_bounds⟩ := t
  obtain ⟨a, ha⟩ := invariant_lie_subalgebra_of_annihilator U
  have al := LinearApproximation.A.number_field_valuation_condition_holds_10.1
  have ok := c2 (J ⊕ power_series_order_ideal g × power_series_order_ideal g) .inl (2 * (1 + b + 2 * (b * b))) (by omega) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul hg hg])
  have pl : ∀ f, satisfies_lie_constraints L b₁ f → satisfies_lie_constraints (L.map (LinearApproximation.pull (Function.Embedding.inl (β := power_series_order_ideal g × power_series_order_ideal g)))) b₁ fun x => f (x ∘ .inl) := fun f u =>
    ⟨(al J L 0 b₁).2.2.1 _ _ _ u.1, (al J L 0 b₁).2.2.1 _ _ _ u.2⟩
  generalize L.map (LinearApproximation.pull (Function.Embedding.inl (β := power_series_order_ideal g × power_series_order_ideal g))) = L' at ok pl
  obtain ⟨D, hD, d1⟩ : ∃ D, 1 + b + 2 * (b * b) = D ∧ 1 + b₁ ≤ D := ⟨_, rfl, by omega⟩
  rw [hD] at ok ⊢
  have co : ∀ q, satisfies_lie_constraints L' 1 fun x => (x (.inr q) : ℂ) := fun q => by
    simpa only [eval_X] using (h_loc_1412 _ L' 1 0 0 0).2.1 _ ((al _ L' 0 1).2.2.2.2.1 (X (.inr q)) (totalDegree_X _).le)
  have cs := fun D z => (h_loc_1412 _ L' D 0 0 0).1 z
  have mu : ∀ {n n' f f'}, satisfies_lie_constraints L' n f → satisfies_lie_constraints L' n' f' → n + n' ≤ D → satisfies_lie_constraints L' D fun x => f x * f' x := fun {n n' f f'} u w le =>
    ((h_loc_1412 _ L' (n + n') D _ 0).2.2.1 (((h_loc_1412 _ L' n n' f f').2.2.1 u).2.2.1 w)).1 le
  have ad : ∀ {f f'}, satisfies_lie_constraints L' D f → satisfies_lie_constraints L' D f' → satisfies_lie_constraints L' D fun x => f x + f' x := fun {f f'} u => ((h_loc_1412 _ L' D 0 f f').2.2.1 u).2.1
  have exists_injective_matrix_extension : ∀ {ι : Type} [Fintype ι] {f : ι → polynomial_index_type_3 _}, (∀ i, satisfies_lie_constraints L' D (f i)) → satisfies_lie_constraints L' D fun x => ∑ i, f i x := fun {ι _ f} u => by
    have := Finset.sum_induction (s := Finset.univ) f (satisfies_lie_constraints L' D) (fun _ _ => ad) (cs D 0) fun i _ => u i
    rwa [Finset.sum_fn] at this
  have om : ∀ p j, satisfies_lie_constraints L' b₁ fun x => fromRows (τ (x ∘ .inl)) (1 : WittCoordinateLift g) p j := Sum.rec (fun i j => pl _ (polynomial_reduction_of_finite_count i j)) fun i j => cs _ ((1 : WittCoordinateLift g) i j)
  obtain ⟨H, h1, h2⟩ : ∃ H : (power_series_order_ideal g × Fin g) ⊕ (power_series_order_ideal g × power_series_order_ideal g) ⊕ FiniteRelationWitnesses g M → polynomial_index_type_3 (J ⊕ power_series_order_ideal g × power_series_order_ideal g), (∀ k, satisfies_lie_constraints L' D (H k)) ∧ ∀ x,
      (∀ k, H k x = 0) ↔ (of fun i j => x (.inr (i, j))) = complex_of_rooted_direction_system (τ (x ∘ .inl)) ∧ cont_diff_at_complex_linear_apply v (of fun i j => x (.inr (i, j))) =
        N • (of fun i j => x (.inr (i, j))) ∧ number_field_evaluation_estimate M (τ (x ∘ .inl)) ∈ U := by
    refine ⟨Sum.elim (fun p x => ∑ q, (x (.inr (p.1, q)) : ℂ) * fromRows (τ (x ∘ .inl)) (1 : WittCoordinateLift g) q p.2 +
        -I * fromRows (τ (x ∘ .inl)) (1 : WittCoordinateLift g) p.1 p.2) (Sum.elim (fun k x => ∑ q, (v k q : ℂ) * x (.inr q) + -(N : ℂ) * x (.inr k))
      fun k x => ∑ i, a k i * (s (x ∘ .inl) * number_field_evaluation_estimate M (τ (x ∘ .inl)) i)), ?_, fun x => ?_⟩
    · rintro (p | k | k)
      exacts [ad (exists_injective_matrix_extension fun q => mu (co _) (om _ _) d1) (mu (cs 1 _) (om _ _) d1),
        ad (exists_injective_matrix_extension fun q => mu (cs b₁ _) (co _) (by omega)) (mu (cs b₁ _) (co _) (by omega)), exists_injective_matrix_extension fun i => mu (cs 1 _) (pl _ (polynomial_criterion_of_valuation_bounds i)) d1]
    rw [Sum.forall, Sum.forall, ← ((l1 g).1 _ (curve_point_bound_of_auxiliary_bounds _).1).2.2.2.2, ← U.smul_mem_iff (curve_point_bound_of_auxiliary_bounds (x ∘ .inl)).2, ← ha, is_compatible_complex_structure_1, ← Matrix.ext_iff,
      ← Matrix.ext_iff, funext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (and_congr (forall₂_congr fun i j => ?_) Iff.rfl)
    · rw [Sum.elim_inl, neg_mul, add_neg_eq_zero]
      rfl
    · rw [Sum.elim_inr, Sum.elim_inl, neg_mul, add_neg_eq_zero, ← ofReal_inj]
      simp only [cont_diff_at_complex_linear_apply, of_apply, Matrix.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul]
  choose! tt ht using fun p hp => valuation_extension_of_approximation p (hP p hp).1
  have := symplectic_similitude_product_transport h_loc_1412 bounded_weighted_family_estimate ok h1 (Set.MapsTo.countable_of_injOn (f := fun x => τ (x ∘ .inl))
    (t := {σ ∈ exi_130 g | cont_diff_at_complex_linear_apply v (complex_of_rooted_direction_system σ) = N • complex_of_rooted_direction_system σ ∧ number_field_evaluation_estimate M σ ∈ U})
    (fun x u => let ⟨p, q, r⟩ := (h2 x).1 u; ⟨(curve_point_bound_of_auxiliary_bounds _).1, by rwa [← p], r⟩) (fun x u y w e => funext (Sum.rec (congrFun (integer_ring_criterion_of_saturation e))
      fun q => congrFun₂ (((h2 x).1 u).1.trans ((congrArg complex_of_rooted_direction_system e).trans ((h2 y).1 w).1.symm)) q.1 q.2)) z)
    (P.image fun σ => Sum.elim (tt σ) fun q => complex_of_rooted_direction_system σ q.1 q.2) (Finset.forall_mem_image.2 fun σ m => (h2 _).2 (by
      rw [Sum.elim_comp_inl, ht σ m]
      exact ⟨rfl, (hP σ m).2⟩))
  rwa [Finset.card_image_of_injOn fun p m q m' e => (ht p m).symm.trans ((congrArg τ (funext fun i => congrFun e (.inl i))).trans
    (ht q m')), ← PolynomialMatrix_4.multilinear_map_list_sum] at this
omit h_loc_1412 bounded_weighted_family_estimate

theorem polynomial_condition_of_arithmetic_action (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exi_119 : period_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) : multivariate_polynomial_compatibility := fun h_loc_1412 bounded_weighted_family_estimate g M b₀ b₁ b N 𝔥 σ G t h0 h1 separating_coordinates_smul ad exi_145 hN U F P hF hP => by
  classical
  have mollify_support_and_fderiv : ∀ x, x ∈ exists_uniform_specialization_bounds 𝔥 ↔ SmallRangeSequence 𝔥 x := fun x => ⟨fun ⟨u, _, v, w⟩ => ⟨u, ad.2.1, (((l1 g).1 x u).2.2.2.2 _).1 w ▸ v⟩,
    fun u => ⟨u.1, _, u.2.2, (((l1 g).1 x u.1).2.2.2.2 _).2 rfl⟩⟩
  have M0 : 0 < 8 * M ^ 2 := by have := G.localized_indicator_weight_sub_eq; positivity
  choose π ζ map_zeta_ratio_inv_action _ determinant_product_equations_of_fintype using G.base.mono
  replace determinant_product_equations_of_fintype : ∀ γ : GermExpressionBound g, ∀ x ∈ exi_130 g, ∃ s : ℂ, s ≠ 0 ∧ (fun i => (ζ γ i)⁻¹ * number_field_evaluation_estimate M (arithmeticAction_1 γ.1 x) (π γ i)) = s • number_field_evaluation_estimate M x := fun γ x m =>
    let ⟨s, u, w⟩ := determinant_product_equations_of_fintype γ x m
    ⟨s, fun e => pow_ne_zero _ (((exists_square_decomposition_of_quartic g).2.1 γ).2 x m).1 (by rw [← u, e, zero_pow (by omega)]), funext fun i => by
      rw [w, mul_comm s, mul_assoc, inv_mul_cancel_left₀ fun e => zero_ne_one (α := ℂ) (by rw [← map_zeta_ratio_inv_action γ i, e, zero_pow M0.ne'])]
      rfl⟩
  choose! γ 𝔨 v shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison using fun x (m : x ∈ P) => show ∃ (γ : GermExpressionBound g) (𝔨 : Lie g) (v : HomogeneousDerivationPolynomial g ℤ), admissible_witt_coordinate (arithmeticAction_1 γ.1 x) ∧
      (∀ p q, |(v p q : ℝ)| ≤ b * N ^ 2) ∧ (∀ Y, cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) Y = (N : ℝ) • Y ↔ Y ∈ derivation_residue_set 𝔨) ∧ complex_of_rooted_direction_system (arithmeticAction_1 γ.1 x) ∈ derivation_residue_set 𝔨 ∧
        arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔥 x = analytic_sequence_of_auxiliary_hypotheses 𝔨 (arithmeticAction_1 γ.1 x) by
    have a := (mollify_support_and_fderiv x).1 (hP x m).1
    obtain ⟨γ, r⟩ := G.red.1 x a.1
    obtain ⟨u, -, w⟩ := lie_compatible_arithmetic_action g _ ((exists_square_decomposition_of_quartic g).2.1 γ).1
    obtain ⟨𝔨, c⟩ := u 𝔥
    obtain ⟨-, tez_100, twm_100⟩ := w _ _ c
    obtain ⟨n, -, n1, power_growth_estimate_of_le_pow, -⟩ := twm_100 x a.1
    rw [← funext ((exists_square_decomposition_of_quartic g).1 γ.1)] at n n1 power_growth_estimate_of_le_pow
    replace n := n ⟨a.1, a.2.1, fun A u => ((exi_119 g).2.2 𝔥).2.2.1 _ a.2.2 _ ((((exi_119 g).2.2 𝔥).2.1 A).2 u)⟩
    obtain ⟨v, v1, v2⟩ := separating_coordinates_smul 𝔨 _ N (G.red.2.1 _ r) n (tez_100 γ rfl N exi_145)
    obtain ⟨e1, e2, -⟩ := (count_le_succ_height_mul_pi g 𝔨 _ n).2.2.2.2.2 N v ⟨exi_145.1, v2⟩
    exact ⟨γ, 𝔨, v, r, v1, fun Y => ⟨fun e => ((derivation_residue_set 𝔨).smul_mem_iff (Nat.cast_pos.2 exi_145.1).ne').1 (e ▸ e1 Y), e2 Y⟩, (n1 a).2.2, power_growth_estimate_of_le_pow⟩
  have symmetric_shear_conjugation := G.standard_growth_le.trans h0
  have a : ∀ {n j}, n ≤ b → Le j b n := Le.measure_singleton_eq_zero
  have curve_point_vanishing_of_fiber_hypotheses : Le 4 b (2 * (1 + b + 2 * (b * b))) :=
    Le.mul Le.exists_exponential_counting_parameters ((Le.add (j := 1) Le.exists_exponential_counting_parameters (a le_rfl)).add (Le.mul Le.exists_exponential_counting_parameters (Le.mul (j := 0) (a le_rfl) (a le_rfl))))
  have integer_ring_criterion_of_saturation : Le (25 + 4) b (PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 25 (2 * (1 + b + 2 * (b * b)))) := fun B => (PolynomialMatrix_4.matrix_diff_mono 25 (curve_point_vanishing_of_fiber_hypotheses B)).trans (PolynomialMatrix_4.map_polynomial_map 25 4 b).le
  have ch := exists_chart_for_parameter_fiber h_loc_1412 bounded_weighted_family_estimate l1 t h1 symmetric_shear_conjugation
  generalize PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 25 (2 * (1 + b + 2 * (b * b))) = Δ at integer_ring_criterion_of_saturation ch
  refine (exists_multiple_of_eigenvalue_mem (n := Δ) ((Fintype.piFinset fun _ => Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)) ×ˢ Finset.univ ×ˢ
      Fintype.piFinset fun _ => (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset)
    (fun x => (fun p : _ × _ => v x p.1 p.2, ⇑(π (γ x)), ζ (γ x))) (fun x m => Finset.mem_product.2
      ⟨Fintype.mem_piFinset.2 fun p => Finset.mem_Icc.2 (abs_le.1 ?_), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun i => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots M0).2 (map_zeta_ratio_inv_action _ i))⟩⟩) fun Q hQ hQ' => ?_).trans ?_
  · have := (mul_106 x m p.1 p.2).trans (show (b : ℝ) * N ^ 2 ≤ b * b ^ 2 by gcongr)
    exact_mod_cast this
  · obtain rfl | ⟨x₀, m₀⟩ := Q.eq_empty_or_nonempty
    · exact Nat.zero_le _
    have q : ∀ x ∈ Q, x ∈ P ∧ v x = v x₀ ∧ ⇑(π (γ x)) = π (γ x₀) ∧ ζ (γ x) = ζ (γ x₀) := fun x m => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hQ' x m x₀ m₀)
      exact ⟨hQ m, Matrix.ext fun i j => congrFun e1 (i, j), Prod.mk.inj e2⟩
    have unit_equation_ratio_height_le := fun x m => determinant_product_equations_of_fintype (γ x) x (hP x (q x m).1).1.1
    have p₀ := (q x₀ m₀).1
    have : Countable (upper_half_plane_relation g ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have := ch ((v x₀).map Int.cast) N (U.comap (LinearMap.pi fun i => (ζ (γ x₀) i)⁻¹ • LinearMap.proj (π (γ x₀) i)))
      ((Set.countable_range fun p : GermExpressionBound g × F => arithmeticAction_1 (γ x₀).1 (arithmeticAction_1 p.1.1 p.2.1)).mono fun τ ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ => by
        obtain ⟨x, w, rfl⟩ := (connected_invariant_open_comparison x₀ p₀).ge ⟨u1, sub_mem ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection x₀ p₀ _).1 mem_subfield_of_algebraic_sequence) (scaled_product_le_scaled_sq x₀ p₀)⟩
        obtain ⟨s, s0, e⟩ := determinant_product_equations_of_fintype (γ x₀) x w.1
        obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := hF x ((mollify_support_and_fderiv x).2 ⟨w.1, ad.2.1, by simpa using add_mem w.2 ((mollify_support_and_fderiv _).1 (hP _ p₀).1).2.2⟩)
          ((U.smul_mem_iff s0).1 (e.subst (motive := (· ∈ U)) triple_sub_one_mul_eq_zero))
        obtain ⟨δ, -, rfl⟩ := G.base.sep y y2.1 x w.1 h_le_4472
        exact ⟨(δ, ⟨y, mixed_anticommutator_eq_scaled_delta⟩), rfl⟩) (Q.image fun x => arithmeticAction_1 (γ x).1 x) (Finset.forall_mem_image.2 fun x m => by
        obtain ⟨u, e1, e2, spe_100⟩ := q x m
        obtain ⟨s, -, e⟩ := unit_equation_ratio_height_le x m
        rw [← e1, ← e2, ← spe_100]
        exact ⟨shifted_commutator_sandwich_eq_zero x u, (ad_mul_vec_eq_inclusion_mul_ad_mul_projection x u _).2 (scaled_product_le_scaled_sq x u), e.symm.subst (motive := (· ∈ U)) (U.smul_mem s (hP x u).2.1)⟩)
    rwa [Finset.card_image_of_injOn fun x m x' m' e => (hP x (q x m).1).2.2 x' (q x' m').1 (by
      obtain ⟨⟨s, s0, u⟩, s', s1, u'⟩ := And.intro (unit_equation_ratio_height_le x m) (unit_equation_ratio_height_le x' m')
      rw [(q x m).2.2.1, (q x m).2.2.2, show arithmeticAction_1 (γ x).1 x = _ from e] at u
      rw [(q x' m').2.2.1, (q x' m').2.2.2, u] at u'
      exact ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul, u', inv_smul_smul₀ s1]⟩)] at this
  have c0 : Fintype.card (FiniteRelationWitnesses g M) ≤ b := by simpa [two_mul] using G.le.2.trans h0
  have c1 : Le 1 b (Fintype.card (power_series_order_ideal g)) := ((a symmetric_shear_conjugation).add (a symmetric_shear_conjugation)).hei_100 (by simp)
  have c2 : Le 3 b (b * b ^ 2) := (a le_rfl).mul (Le.pow (j := 0) (a le_rfl) Le.exists_exponential_counting_parameters)
  rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
    show (Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)).card = b * b ^ 2 + b * b ^ 2 + 1 by rw [Int.card_Icc]; omega]
  refine PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations (G.exi_138.mono h0) (Le.mono (j := 25 + 4 + 1) (Le.mul integer_ring_criterion_of_saturation
    (Le.mono (j := 8) (Le.mul (((c2.add c2).add Le.exists_exponential_counting_parameters).pow ((c1.mul c1).mul (c1.mul c1)).mono) (Le.mul ((a c0).pow (a c0))
      (Le.pow (j := 4) ?_ (a c0))))))))
  exact (Le.mul Le.exists_exponential_counting_parameters (Le.pow (j := 1) (a (G.le.1.trans h0)) Le.exists_exponential_counting_parameters)).hei_100
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

end PolynomialMethods.B.AnalyticPolynomial_3
