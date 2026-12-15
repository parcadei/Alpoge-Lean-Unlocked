import P.GraphCoordinatesNormLe_M80105
import P.CompatibleLevelOperators_M12611
import P.MemOfCoordinateExtension_M95504

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.F.PeriodGrowthBounds
open Matrix Complex Filter Topology Metric MvPolynomial finite_scale_index finite_scale_index.N finite_scale_index.N.AnalyticDerivatives
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.Count_1 (matrix_intertwines_complexification analytic_polynomial_comparison_1)
open finite_scale_index.N.AnalyticPolynomialMaps (polynomial_function_subalgebra field_range_le_of_ratios_generate exists_invertible_matrix_of_embeddings IrreducibleChartCriterion BasedComparisonFamily)
open finite_scale_index.N.AnalyticDerivative_5 (transfer_derivation_bounds specialize_at_vanishing_parameter)
variable {D : IsHypersurfacePresentation} {α κ κ' : Type}

theorem exists_complementary_rank_minor (α : Type) [Fintype α] (δ : ℕ) : ∃ m, ∀ 𝒢 : Set (MvPolynomial α ℂ), (∀ P ∈ 𝒢, P.totalDegree ≤ δ) →
    ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧ ∀ x, (∀ k, eval x (f k) = 0) ↔ ∀ P ∈ 𝒢, eval x P = 0 := by
  let W := restrictTotalDegree α ℂ δ
  refine ⟨Module.finrank ℂ W, fun 𝒢 h => ?_⟩
  let U := (Submodule.span ℂ 𝒢).comap W.subtype
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨fun k => (π (Module.finBasis ℂ W k)).1.1, fun k => (mem_restrictTotalDegree _ _ _).1 (π _).1.2, fun x => ⟨fun u P m => ?_,
    fun u k => (Submodule.span_le (p := LinearMap.ker (aeval (R := ℂ) x).toLinearMap)).2 (fun P m => u P m) (π _).2⟩⟩
  have z : (aeval (R := ℂ) x).toLinearMap ∘ₗ W.subtype ∘ₗ U.subtype ∘ₗ π = 0 := (Module.finBasis ℂ W).ext u
  let p : U := ⟨⟨P, (mem_restrictTotalDegree _ _ _).2 (h P m)⟩, Submodule.subset_span m⟩
  have := LinearMap.congr_fun z p.1
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, show π p.1 = p from LinearMap.congr_fun e p] at this
def optional_label_branch {n : ℕ} : transform_compatible n ℂ →ₗ[ℂ] Fin n × Fin n → ℂ := ⟨⟨fun T p => T p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def trace_bound_sum_left {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem conjugation_eq_of_commute {u v G G' : transform_compatible D.n ℂ} (a : ProductFieldAutomorphism D G) (a' : ProductFieldAutomorphism D G') (e : G' = u * G) (c : u * v = v * u) :
    transfer_derivation_bounds G' * v * G' = transfer_derivation_bounds G * v * G := by
  refine matrix_mul_left_cancel_of_det_ne_zero a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, specialize_at_vanishing_parameter a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, specialize_at_vanishing_parameter a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem ad_entry_mem_bot {x : complex_coordinate_condition D.n ℂ} (h : complex_coordinate_admissibility x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [finite_scale_index.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)
theorem filtered_piece_le_homogeneous_image {K : ℕ} {Z : (Fin K → ℂ) →ₗ[ℂ] complex_coordinate_condition D.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} (z : linear_map_analytic_condition Z ∧ linear_map_analytic_condition A) {c : ℝ} (hc : 0 ≤ c) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Y : ℝ) (v : transform_compatible D.n ℤ), 1 ≤ Y → (∀ i j, |(v i j : ℝ)| ≤ Y) →
      ∃ A' : (Fin K → ℂ) →ₗ[ℂ] (Fin D.n × Fin D.n) ⊕ κ → ℂ, linear_map_analytic_condition A' ∧
        (∀ s, A' s = 0 → Commute (v.map Int.cast) (ad D.L ℂ (Z s)) ∧ A s = 0) ∧
        ∀ ζ w, Commute (v.map Int.cast) (ad D.L ℂ w) → ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, exi_122, hb⟩ := AnalyticPolynomialMaps.valuation_det_le_of_span (D := D)
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨b * c + c + 1, by linarith, fun Y v y h => ?_⟩
  have half_support_integral : ‖(fun i j => (v i j : ℂ) : Mie_100 D.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h _ _)
  replace hb : ∀ w i j, ‖(ad D.L ℂ w * v.map (Int.cast : ℤ → ℂ) - v.map (Int.cast : ℤ → ℂ) * ad D.L ℂ w : transform_compatible D.n ℂ) i j‖ ≤
    b * ‖w‖ * ‖(fun i j => (v i j : ℂ) : Mie_100 D.n)‖ := fun w => hb w _
  have paired_coordinate_map_2 : ∀ i j, v.map (Int.cast : ℤ → ℂ) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize v.map (Int.cast : ℤ → ℂ) = V at *
  refine ⟨trace_bound_sum_left (optional_label_branch ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ finite_family_element.matrix_to_derivation_polynomial D.L ℂ ∘ₗ Z) A, fun ζ u => ?_, fun s u =>
      ⟨(sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (i, j)))).symm, funext fun k => congrFun u (.inr k)⟩,
    fun ζ w analytic_tensor_entry invariant_period_coefficient h_le_6298 => ?_⟩
  · rintro (⟨i, j⟩ | k)
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (ad_entry_mem_bot (z.1 ζ u) i e) (paired_coordinate_map_2 e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (paired_coordinate_map_2 i e) (ad_entry_mem_bot (z.1 ζ u) e j))
    · exact z.2 ζ u k
  · rintro (⟨i, j⟩ | k)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left invariant_period_coefficient exi_122) half_support_integral (norm_nonneg _) p2)
      rw [finite_family_element.ad_add_3, add_mul, mul_add, analytic_tensor_entry.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (h_le_6298 k).trans (by nlinarith)
def SeparatingPolynomialData (θ : complex_coordinate_condition D.n ℝ → α → ℂ) (m δ : ℕ) := {V : Set (complex_coordinate_condition D.n ℝ) // ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧
  ∀ y ∈ D.X, ∀ x, HomogeneousEliminationData x (θ y) → (y ∈ V ↔ ∀ k, eval x (f k) = 0)}
variable (h0 : analytic_polynomial_comparison_1) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (mem_of_iterate_smul_relation : N.theta_locus_cardinality_criterion)
include h0 weighted_projectors_mul_inverse mem_of_iterate_smul_relation
theorem lie_102 [Fintype α] {θ : complex_coordinate_condition D.n ℝ → α → ℂ} {𝔊} (h : DirectSumDecomposition θ 𝔊) (m δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    prime_transform_condition ε (fun V : SeparatingPolynomialData θ m δ => IrreducibleChartCriterion V.1) (fun V => BasedComparisonFamily V.1) {q | q.1 ∈ 𝔊} := by
  classical
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  have valuation_specialization_of_integral_generator : ∀ {ζ y} d, real_pair_transform_condition D (G ζ) x₀ y → (D.weighted_witt_matrix_condition d y ↔ D.weighted_witt_matrix_condition (transfer_derivation_bounds (G ζ) * d * G ζ) x₀) := fun {ζ _} d t => by
    rw [(((weighted_projectors_mul_inverse _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (specialize_at_vanishing_parameter (h.aut ζ))]
  have p1 := h.pm _ (polynomial_function_subalgebra ((Fin D.n × Fin D.n) ⊕ Fin K)) (fun x j => x (.inr j)) fun j => projection_mem_polynomial_subalgebra (Sum.inr j)
  have projection_eq_of_bracket_eq_zero : theta_conjugation_relation (polynomial_function_subalgebra ((Fin D.n × Fin D.n) ⊕ Fin K)) fun x => exists_invertible_matrix_of_embeddings fun e => x (.inl e) := fun i j => projection_mem_polynomial_subalgebra (Sum.inl (i, j))
  obtain ⟨C, hC⟩ := analytic_comparison_on_closure h0 δ ((Fin D.n × Fin D.n) ⊕ κ) (Fin m) (fun ζ m => (h.box ζ m).1) h.ana_103
    (CanonicalAnticommutationRelations := fun d ζ => D.weighted_witt_matrix_condition (transfer_derivation_bounds (G ζ) * exists_invertible_matrix_of_embeddings d * G ζ) x₀) (weighted_matrix_function_bound (((theta_relation_transfer p1).mul projection_eq_of_bracket_eq_zero).mul p1) x₀) hε
  obtain ⟨x₂, deformed_anticommutator⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, cubic_parameter_bound⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, x₂, x₃]
  obtain ⟨c', integer_ring_criterion_of_saturation, definable_of_prime_presentations⟩ := filtered_piece_le_homogeneous_image h.int (c0 0)
  refine ⟨C * c' ^ ε, fun ⟨V, f, f1, f2⟩ Y S v y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => field_range_le_of_ratios_generate (G ζ) x₀)).1 fun p hp => s (hS p hp).1
  replace hS : ∀ ζ ∈ S', IrreducibleChartCriterion V Y (field_range_le_of_ratios_generate (G ζ) x₀) (v (field_range_le_of_ratios_generate (G ζ) x₀)) := fun ζ m => (hS _ (Finset.mem_image_of_mem _ m)).2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) integer_ring_criterion_of_saturation
  have t := fun ζ (m : ζ ∈ S') => (h.box ζ (hS' m)).2.2.2
  obtain ⟨_, hp, p', hp', d, ζ, h1, h2, rfl, h4, h5, abv_100, h7⟩ := hC (c' * Y) S' (fun ζ e => v (field_range_le_of_ratios_generate (G ζ) x₀) e.1 e.2) f (y.trans y') f1
    (fun p m => ⟨hS' m, (f2 _ (t p m).1 _ ((h.loc p (hS' m)).self_of_nhds.2 _ (t p m))).1 (hS p m).1, (valuation_specialization_of_integral_generator _ (t p m)).1 (hS p m).2.1,
      fun e => ((hS p m).2.2 _ _).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := definable_of_prime_presentations Y _ y (hS p' m').2.2
      refine ⟨A', a1, fun j => a3 _ 0 (by rw [finite_family_element.eq_zero_of_ad_eq_zero]; exact Commute.zero_right _) ((deformed_anticommutator j).trans (c0 2))
        fun k => (cubic_parameter_bound (j, k)).trans (c0 3), fun w ζ e u => ?_, fun p m u => ?_⟩
      · exact (congrArg (D.weighted_witt_matrix_condition · x₀) (conjugation_eq_of_commute (h.aut ζ) (h.aut _) (h.add ζ w (a2 w e).2) (((Commute.one_right _).add_right
          (a2 w e).1).add_right (((a2 w e).1.pow_right 2).smul_right _)).eq.symm)).mpr u
      obtain ⟨-, evr_100, blm_100, -⟩ := h.box p (hS' m)
      refine a3 p _ ?_ (blm_100.trans (c0 1)) fun k => (evr_100 k).trans (c0 1)
      rw [finite_family_element.ad_smul_of_comm_ring]
      exact Commute.smul_right (AnalyticPolynomialMaps.smooth_mollifier_commutator_deriv_bound weighted_projectors_mul_inverse (t p m).1 ((valuation_specialization_of_integral_generator _ (t p m)).2 u)) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  refine ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', ?_⟩
  choose H H0 hH using h7
  obtain ⟨evr_100, blm_100⟩ := AnalyticPolynomialMaps.analytic_at_orbit_coordinates weighted_projectors_mul_inverse h.mem mem_of_iterate_smul_relation (g := fun s => G (ζ s)) (h.pm _ _ _ (analytic_germ_iff_analytic_at.2 h2)) (fun _ => h.aut _) (t _ hp)
  obtain ⟨ρ, r1, r2⟩ := AnalyticPolynomialMaps.exists_arithmetic_projector_family (evr_100.eventually_analyticAt.and (h1.eventually_analyticAt.and (blm_100.and
    ((h2.continuousAt.eventually (h.loc _ (hS' hp))).and (abv_100.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  refine ⟨fun t => field_range_le_of_ratios_generate (G (ζ (ρ * t))) x₀, fun t => exists_invertible_matrix_of_embeddings (d (ρ * t)), ⟨AnalyticPolynomialMaps.integral_of_derivation_valuation_bounds fun t ht => (r1 t ht).1,
    fun t ht => (r1 t ht).2.2.1.1, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht => (r1 t ht).2.2.2.1.1 ?_)⟩,
    AnalyticPolynomialMaps.integral_of_derivation_valuation_bounds (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero], ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => ⟨(f2 _ (r1 t ht).2.2.1.1 _ ((r1 t ht).2.2.2.1.2 _ (r1 t ht).2.2.1)).2 (r1 t ht).2.2.2.2.1.1,
      (valuation_specialization_of_integral_generator _ (r1 t ht).2.2.1).2 (r1 t ht).2.2.2.2.1.2⟩⟩
  · rw [← show field_range_le_of_ratios_generate (G (ζ (ρ * t))) x₀ = field_range_le_of_ratios_generate (G (ζ 0)) x₀ from by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩]
    exact (r1 t ht).2.2.1
  · change exists_invertible_matrix_of_embeddings (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem intermediate_matrix_of_differentiability (sl : filtration_analytic_differential_condition) (norm_sq_mul_pow_le_sum_of_squares : compact_domain_coordinate_bound) (scaled_observable_preserves_invariant_tensors : polynomial_method_hypothesis_1) (sg : analytic_differentiability_condition_2) : intermediate_field_condition_7 := fun D M κ _ θ 𝒯 hM h3 b P c hc => by
  choose n i' 𝔊 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial using exists_cover_by_direct_decompositions weighted_projectors_mul_inverse mem_of_iterate_smul_relation hM sl norm_sq_mul_pow_le_sum_of_squares scaled_observable_preserves_invariant_tensors h3 b
  obtain ⟨𝒞, s1, s2⟩ := sg D P c hc
  have := s1.fintype
  choose m hm using exists_complementary_rank_minor κ
  choose! C hC using fun (δ e : ℕ) (he : 0 < e) => prime_transform_condition.exists_ring_model_of_galois_rat_func (fun i : Σ a : 𝒞, n a => lie_102 h0 weighted_projectors_mul_inverse mem_of_iterate_smul_relation (lift_compatibility_of_intertwining _ i.2) (m δ) δ
    (show 0 < 1 / (e : ℝ) by positivity)) (h_arg_13473 := {q | D.CompatibleValuationFamily P c q.1}) fun q h =>
      let ⟨a, u, w⟩ := s2 _ h
      let ⟨i, z⟩ := level_subgroup_of_matrix_and_polynomial a _ w
      ⟨⟨⟨a, u⟩, i⟩, z⟩
  refine ⟨fun δ e => ⌈C δ e⌉₊, ?_⟩
  rintro δ e _ he ⟨𝒢, h1, rfl⟩ T S v hT hS hcard
  obtain ⟨f, f1, f2⟩ := hm δ 𝒢 fun P u => let ⟨⟨_, a, b⟩, _⟩ := h1 P u; b.totalDegree_le.trans a
  refine hC δ e he ⟨_, f, f1, fun y u x ⟨s, s0, w⟩ => (and_iff_right u).trans (.trans (forall₂_congr fun P u => ?_) (f2 x).symm)⟩ T S v hT
    (fun p u => ⟨(hS p u).2.1, (hS p u).1, (hS p u).2.2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) hcard)
  obtain ⟨⟨_, -, k⟩, -⟩ := h1 P u
  rw [w, AnalyticPolynomialMaps.hom k, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

end PolynomialMethods.F.PeriodGrowthBounds
