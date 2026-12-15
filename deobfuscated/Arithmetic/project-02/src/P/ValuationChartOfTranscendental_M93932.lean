import P.ExistsInvertibleMatrixOfComposition_M44263

noncomputable section
namespace w_arith.UniformTestBounds
namespace LocalFieldExtension_1
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L] {m : ℕ}
  {Q : Fin m → PadicComplexValuation K L} {R : Subring K} {c : AnalyticLocalSection K L m} {W : ValuationSubring K}

omit [IsAlgClosed K] [CharZero K] [Mie_100 K L] in
theorem valuation_algebra_map_lt_one {U : ValuationSubring L} (h : UniformSectionFrameBounds W U) (a : K) :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_eq_zero]

theorem valuation_lt_one_iff_of_sub {F : Type} [Field F] (U : ValuationSubring F) {a b : F} (h : U.valuation (a - b) < 1) :
    U.valuation a < 1 ↔ U.valuation b < 1 :=
  ⟨fun e => by simpa using U.valuation.map_sub_lt e h, fun e => by simpa using U.valuation.map_add_lt h e⟩

theorem valuation_chart_of_transcendental (h : UniformEndpointHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f)
    (hφ : c.φ ∈ ({f, f⁻¹} : Set L)) (g : c.Num_100 W.toSubring Q) (projective_reduction_family : c.z ∈ preserves_product_and_polynomial_of_approx W.toSubring c.φ)
    (lc : preserves_product_and_polynomial_of_approx W.toSubring c.φ ≤ c.ring W.toSubring) {U : ValuationSubring L} (norm_bound_operator_action : UniformSectionFrameBounds W U) (h_arg_12696 : c.φ ∈ U)
    (hh : U.valuation (c.val c.h) = 1) :
    U.valuation (c.alg_hom_eq_of_separable_pow Q) < 1 ↔ ∃ j, exists_column_choice_for_det_product W f U = exists_column_choice_for_det_product W f (exists_etale_factorization_1 W (Q j)) := by
  have lw := h.integral_valuation_test K L W hW f tr
  have hs := (h.basic K L W hW).2.2.2.2
  have h_loc_318 : preserves_product_and_polynomial_of_approx W.toSubring c.φ ≤ U.toSubring := mem_of_section_frame (fun a m => (norm_bound_operator_action a).2 m) h_arg_12696
  have coordinate_transform : ∀ a ∈ W.toSubring, algebraMap K L a ∈ preserves_product_and_polynomial_of_approx W.toSubring c.φ := fun a m => adjoin_member_satisfies_approximation (algebra_map_mem_gen_1 m)
  have h_mem_1110 : c.φ ∈ preserves_product_and_polynomial_of_approx W.toSubring c.φ := adjoin_member_satisfies_approximation (coordinate_mem_generated_field rfl)
  have hB : c.val c.h ∈ preserves_product_and_polynomial_of_approx W.toSubring c.φ := aeval_aeval_mem_subring coordinate_transform h_mem_1110 projective_reduction_family fun i j => (g.coeff i j).2
  have on : ∀ j, (Q j).1 c.φ ≤ 1 → (Q j).1 (c.val c.h)⁻¹ ≤ 1 → c.sum_abs_log_finite_places_le = some j := fun j a b => by
    by_contra n
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at b
    exact (g.off j n).elim a.not_gt b.not_gt
  have mab_100 : ∀ j y, (Q j).1 y ≤ 1 → (exists_etale_factorization_1 W (Q j)).valuation (y - algebraMap K L ((Q j).ev y)) < 1 := fun j y l => by
    have := (Q j).from_spec_eval_of_is_affine_open l
    exact ((hs (Q j)).2 _).2.2.2 ⟨this.le, by simp [((Q j).ev_eq_zero_iff_valuation_lt_one this.le).2 this]⟩
  constructor
  · intro l
    obtain ⟨j, e⟩ : ∃ j, c.sum_abs_log_finite_places_le = some j := Option.ne_none_iff_exists'.1 fun e => by simp [AnalyticLocalSection.alg_hom_eq_of_separable_pow, e] at l
    obtain ⟨adjoint_mul_initial_eq_zero, hs⟩ := hs (Q j)
    have pt := (g.point j e).2.1
    have h_loc_11205 : c.ring W.toSubring ≤ U.toSubring := ring_le_of_generators_mem (fun a m => (norm_bound_operator_action a).2 m) h_arg_12696 (h_loc_318 projective_reduction_family) (inv_mem_of_valuation_eq_one_3 U hh)
    have h_le_4293 : c.ring W.toSubring ≤ (exists_etale_factorization_1 W (Q j)).toSubring := gen_mono_of_span_le.2 ⟨fun a m => (adjoint_mul_initial_eq_zero a).2 m,
      fun y m => (hs y).2.1.2 (pt y m)⟩
    obtain ⟨-, a, complex_linear_part_basis, -, -, ha⟩ := h.affine_chart_to_sections K L m Q _ c g
    have key : ∀ y ∈ c.ring W.toSubring, U.valuation y = 1 ↔ (exists_etale_factorization_1 W (Q j)).valuation y = 1 := fun y m => by
      obtain ⟨l', w⟩ := (hs y).2.1.1 (h_le_4293 m)
      obtain ⟨b, antilinear_part_eq⟩ := Ideal.mem_span_singleton'.1 ((ha ⟨_, sub_mem m (algebra_map_mem_gen_1 w)⟩).2 fun j' r => by
        obtain rfl : j = j' := Option.some.inj (e.symm.trans (on j' (r _ mem_valuation_ring_of_mem_generated.1) (r _ mem_valuation_ring_of_mem_generated.2.2)))
        exact (Q j).from_spec_eval_of_is_affine_open l')
      have antilinear_part_eq : b.1 * a.1 = y - algebraMap K L ((Q j).ev y) := congrArg Subtype.val antilinear_part_eq
      have : U.valuation (y - algebraMap K L ((Q j).ev y)) < 1 := by
        rw [← antilinear_part_eq, map_mul, complex_linear_part_basis]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (h_loc_11205 b.2))).trans_lt l
      rw [valuation_eq_one_iff_not_lt U (h_loc_11205 m), valuation_eq_one_iff_not_lt _ (h_le_4293 m), valuation_lt_one_iff_of_sub U this, valuation_lt_one_iff_of_sub _ (mab_100 j y l'), valuation_algebra_map_lt_one norm_bound_operator_action,
        valuation_algebra_map_lt_one adjoint_mul_initial_eq_zero]
    refine ⟨j, Subring.ext fun x => ?_⟩
    rw [(lw U norm_bound_operator_action).1 _ hφ h_arg_12696, (lw _ adjoint_mul_initial_eq_zero).1 _ hφ (h_le_4293 mem_valuation_ring_of_mem_generated.1)]
    exact exists_congr fun s => and_congr_right fun m => and_congr_left fun _ => key s (lc m)
  · rintro ⟨j, e⟩
    obtain ⟨adjoint_mul_initial_eq_zero, hs⟩ := hs (Q j)
    have lo : ∀ y ∈ preserves_product_and_polynomial_of_approx W.toSubring c.φ, y ∈ exists_column_choice_for_det_product W f U := fun y m =>
      ((lw U norm_bound_operator_action).1 _ hφ h_arg_12696 y).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩
    have le : ∀ y ∈ exists_column_choice_for_det_product W f U, (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ W := fun y m =>
      (hs y).2.1.1 ((lw _ adjoint_mul_initial_eq_zero).2.2.1 (e ▸ m))
    have φQ := le _ (lo _ h_mem_1110)
    have em := on j φQ.1 (le _ ((lw U norm_bound_operator_action).2.2.2.1 _ (lo _ hB) hh)).1
    rw [show c.alg_hom_eq_of_separable_pow Q = c.φ - algebraMap K L ((Q j).ev c.φ) by simp [AnalyticLocalSection.alg_hom_eq_of_separable_pow, em]]
    exact (((lw _ adjoint_mul_initial_eq_zero).2.2.2.2.2.2.2.1 U norm_bound_operator_action).1 e.symm _ (e ▸ lo _ (sub_mem h_mem_1110 (coordinate_transform _ φQ.2)))).2 (mab_100 j _ φQ.1)

theorem inj (h : UniformEndpointHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} {V : ValuationExtensionWithFrame L W} (hV : exists_bounded_irreducible_cover W φ = {V})
    {s : Set L} (hs : gen W.toSubring s = preserves_product_and_polynomial_of_approx W.toSubring φ) [Algebra R W.toSubring] {E : Type} [Field E]
    [Algebra R E] (r : W.toSubring →ₐ[R] E) (hr : Function.Surjective r) (i : E →+* V.extended_coordinate_values)
    (hi : ∀ a, i (r a) = V.dist_le_of_rare_residue_error (algebraMap K L a))
    (e : W.toSubring ⊗[R] gen R s ≃+* gen W.toSubring s) (he : ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y)
    (le : gen R s ≤ V.V.toSubring) (Λ : E ⊗[R] gen R s →+* V.extended_coordinate_values)
    (hΛ : ∀ a y, Λ (a ⊗ₜ y) = i a * V.dist_le_of_rare_residue_error y) : Function.Injective Λ := by
  have mem_range_iff_mul_vec_eq : V ∈ exists_bounded_irreducible_cover W φ := hV ▸ rfl
  obtain ⟨-, val, -, tr⟩ := (h.basic K L W hW).2.2.1 V
  have cl := (h.closure K L W hW φ (tr φ mem_range_iff_mul_vec_eq).1).2.2.2.2.1
  have le' : gen W.toSubring s ≤ V.V.toSubring := fun y m => ((cl y).1 (hs ▸ m)).2 V mem_range_iff_mul_vec_eq
  let π := Algebra.TensorProduct.map r (AlgHom.id R (gen R s))
  have lie_bracket_intertwining : Function.Surjective π := Algebra.TensorProduct.map_surjective _ _ hr Function.surjective_id
  have eq : ∀ t, Λ (π t) = V.dist_le_of_rare_residue_error (e t) := fun t => by
    induction t with
    | tmul a y => rw [he, V.reduce_prime_pow_mul ((V.above _).2 a.2) (le y.2), ← hi]; exact hΛ _ _
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, ← V.residue_reduction_add (le' (e a).2) (le' (e b).2)]; rfl
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨t, rfl⟩ := lie_bracket_intertwining t
  rw [eq, V.valuation_bound_of_cusp_coeffs (le' (e t).2)] at ht
  obtain ⟨a, ha⟩ := val (e t)
  rcases eq_or_ne a 0 with rfl | a0
  · have : e t = 0 := Subtype.ext (by simpa using ha)
    rw [e.map_eq_zero_iff.1 this, map_zero]
  have h_ne_zero_369 := (map_ne_zero (algebraMap K L)).2 a0
  have lt := (valuation_algebra_map_lt_one V.above a).1 (ha ▸ ht)
  have scale_by_seven_fifths := (W.valuation_le_one_iff a).1 lt.le
  have : algebraMap K L a⁻¹ * e t ∈ gen W.toSubring s := hs.ge <| (cl _).2
    ⟨mul_mem (adjoin_member_satisfies_approximation (algebra_map_mem_gen_1 trivial)) ((cl _).1 (hs.le (e t).2)).1, fun V' m => by
      rw [show V' = V by simpa [hV] using m]
      exact (V.V.valuation_le_one_iff _).1 (by rw [map_mul, ha, ← map_mul, map_inv₀, inv_mul_cancel₀ h_ne_zero_369, map_one])⟩
  obtain ⟨t', ht'⟩ := e.surjective ⟨_, this⟩
  have : t = (⟨a, scale_by_seven_fifths⟩ : W.toSubring) ⊗ₜ 1 * t' := e.injective (Subtype.ext (by
    rw [map_mul, Subring.coe_mul, he, ht']; simp [h_ne_zero_369]))
  have tendsto_inv_pow_at_top_zero : r ⟨a, scale_by_seven_fifths⟩ = 0 := i.injective (by rw [hi, map_zero, V.valuation_bound_of_cusp_coeffs ((V.above a).2 scale_by_seven_fifths), ← ha]; exact ht)
  rw [this, map_mul, Algebra.TensorProduct.map_tmul, tendsto_inv_pow_at_top_zero, zero_tmul, zero_mul]

end LocalFieldExtension_1
open LocalFieldExtension_1 has_bounded_polynomial_representation.V IsLocalRing

theorem dedekind_local_of_endpoint_bounds (h : UniformEndpointHypotheses) : local_dedekind_condition := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ R d0 g
  obtain ⟨fin, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := (h.eventually_transfer_to_alg_closed_fields K L).2 m Q d k Δ
  obtain ⟨s, hs, up⟩ := fin R g
  have lc : ∀ {R b c}, Δ.Num_100 R Q d k → c ∈ Δ.exists_curve_derivation_bound b → Δ.ring R b ≤ c.ring R := fun g m =>
    gen_mono_of_span_le.2 ⟨fun _ => algebra_map_mem_gen_1, Set.range_subset_iff.2 (g.exists_chart_for_parameter_fiber _ _ m).2.2.2.1⟩
  refine ⟨fun b c m => ?_, fun permutation_bound_condition cont_diff_at_smul_fderiv_apply V hV => ?_⟩
  · have g' := up ⊤ fun _ _ => trivial
    exact fiberwise_prime_presentation_of_window h (g'.exists_chart_for_parameter_fiber b c m).2.1 ((g'.exists_chart_for_parameter_fiber b c m).1 ▸ (g'.normal b).trans (lc g' m))
  have g' := up W.toSubring fun _ m => permutation_bound_condition (hs m)
  have can := (h.canonical K L W hW m Q d k Δ d0 g').1
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hb V
  have hV' : ∀ b, exists_bounded_irreducible_cover W (Δ.φ b) = {V} := fun b => by
    cases b
    exacts [hV, (h.closure K L W hW _ g.tr).2.2.1.trans hV]
  have mem_range_iff_mul_vec_eq : ∀ b, V ∈ exists_bounded_irreducible_cover W (Δ.φ b) := fun b => hV' b ▸ rfl
  have h_le_5680 : ∀ b, Δ.ring R b ≤ preserves_product_and_polynomial_of_approx W.toSubring (Δ.φ b) := fun b => can b ▸ coordinate_condition_of_subfield_le permutation_bound_condition subset_rfl
  have le' : ∀ b, preserves_product_and_polynomial_of_approx W.toSubring (Δ.φ b) ≤ V.V.toSubring := fun b => mem_of_section_frame (fun a m => (V.above a).2 m) (mem_range_iff_mul_vec_eq b).1
  have le : ∀ b, Δ.ring R b ≤ V.V.toSubring := fun b => (h_le_5680 b).trans (le' b)
  have definable_iterate_growth_bounds : Δ.f ∈ V.V := (mem_range_iff_mul_vec_eq false).1
  have tr := fun b => (mv _).1 (mem_range_iff_mul_vec_eq b)
  have ex : ∀ b, (if b = true then (V.dist_le_of_rare_residue_error Δ.f)⁻¹ else V.dist_le_of_rare_residue_error Δ.f) = V.dist_le_of_rare_residue_error (Δ.φ b) := fun b => by
    cases b
    exacts [rfl, (V.red_inv_of_valuation_one (V.residue_ne_zero_iff_valuation_eq_one.1 (transcendental_ne_zero_2 (tr false)))).symm]
  have ch : ∀ b, ∀ c ∈ Δ.exists_curve_derivation_bound b, c.φ = Δ.φ b ∧ c.Num_100 W.toSubring Q ∧ c.z ∈ preserves_product_and_polynomial_of_approx W.toSubring (Δ.φ b) ∧
      preserves_product_and_polynomial_of_approx W.toSubring (Δ.φ b) ≤ c.ring W.toSubring ∧ c.FiberwisePrimePresentation W.toSubring := fun b c m => by
    obtain ⟨a, ha, a', ha', e⟩ := cont_diff_at_smul_fderiv_apply b c m
    exact ⟨(g'.exists_chart_for_parameter_fiber b c m).1, (g'.exists_chart_for_parameter_fiber b c m).2.1, can b ▸ (g'.exists_chart_for_parameter_fiber b c m).2.2.1, can b ▸ lc g' m,
      a, coordinate_condition_of_subfield_le permutation_bound_condition subset_rfl ha, a', coordinate_condition_of_subfield_le permutation_bound_condition subset_rfl ha', e⟩
  have h_loc_318 : ∀ b P, P.1 (V.dist_le_of_rare_residue_error (Δ.φ b)) ≤ 1 → preserves_product_and_polynomial_of_approx W.toSubring (Δ.φ b) ≤ (PolynomialIdentityWitness.ring ⟨V, P⟩).toSubring :=
    fun b P l => mem_of_section_frame (fun a m => ((hb' ⟨V, P⟩).1 a).2 m) (((hb' ⟨V, P⟩).2 _).2.1.2 ⟨(mem_range_iff_mul_vec_eq b).1, l⟩)
  refine ⟨⟨(residue W).comp (Subring.inclusion permutation_bound_condition), fun b => subring_residue_map V (le b), V.dist_le_of_rare_residue_error Δ.f, tr false, fun b a => ?_,
    fun y y' n e => ?_, fun b => ?_, fun b Λ hΛ => ?_, fun b c m hh a O common_divisor_coordinates complex_linear_part_basis exists_invariant_of_bounded_degree mem_valuation_subring h1 => ?_⟩⟩
  · rw [valuation_restriction_apply]; exact V.map_algebra_map_eq_algebra_map_residue ⟨a, permutation_bound_condition a.2⟩
  · rw [valuation_restriction_apply, valuation_restriction_apply, e, V.reduce_prime_pow_mul (le _ y'.2) (pow_mem definable_iterate_growth_bounds n), V.reduction_pow definable_iterate_growth_bounds]
  · rw [ex]
    refine le_antisymm (gen_mono_of_span_le.2 ⟨fun a m => adjoin_member_satisfies_approximation (algebra_map_mem_gen_1 m), ?_⟩) fun y₀ m₀ => ?_
    · rintro _ ⟨y, rfl⟩
      refine ((h.closure _ _ ⊤ (fun _ => trivial) _ (tr b)).2.2.2.1 _).2 fun P l => ?_
      rw [valuation_restriction_apply]
      exact (((hb' ⟨V, P⟩).2 _).2.1.1 (h_loc_318 b P l (h_le_5680 b y.2))).2
    · obtain ⟨β, hβ, e⟩ := g'.cover b
      obtain ⟨y, m, rfl⟩ := exists_invertible_matrix_of_composition V h hW (mem_range_iff_mul_vec_eq b) _ (ch b) β (fun c => can b ▸ hβ c) e m₀
      have : Δ.ring W.toSubring b ≤ ((gen (⊤ : Subring (ResidueField W)) (Set.range (subring_residue_map V (le b)))).comap
          (residue V.V)).map V.V.subtype := gen_mono_of_span_le.2 ⟨fun a m => ⟨V.exists_adjoin_lift ⟨a, m⟩,
            algebra_map_mem_gen_1 (a := residue W ⟨a, m⟩) trivial, rfl⟩, fun y m =>
              ⟨⟨y, le b (coordinate_mem_generated_field m)⟩, coordinate_mem_generated_field ⟨⟨y, coordinate_mem_generated_field m⟩, rfl⟩, rfl⟩⟩
      obtain ⟨y', m', rfl⟩ := this (can b ▸ m)
      exact V.dist_le_of_rare_residue_error_eq_residue y' ▸ m'
  · let _ := (Subring.inclusion permutation_bound_condition).toAlgebra
    let _ := ((residue W).comp (Subring.inclusion permutation_bound_condition)).toAlgebra
    obtain ⟨e, he⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep R W.toSubring g permutation_bound_condition (fun _ => rfl) (Set.range fun i => Δ.e i / Δ.u b) (by cases b <;> simp)
    exact inj (R := R) h hW (hV' b) (can b) ⟨residue W, fun _ => rfl⟩ (residue_surjective (R := W))
      (algebraMap _ _) (fun a => (V.map_algebra_map_eq_algebra_map_residue ⟨a, a.2⟩).symm) e he (le b) Λ fun a y => by rw [hΛ, valuation_restriction_apply]
  · obtain ⟨h_loc_15386, gc, projective_reduction_family, l, -⟩ := ch b c m
    rw [ex] at mem_valuation_subring
    rw [valuation_restriction_apply] at h1 ⊢
    rcases eq_or_ne O ⊤ with rfl | top
    · refine iff_of_false (fun l => ?_) ?_
      · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, complex_linear_part_basis] at l
        have l := l.resolve_right (not_not.2 trivial)
        rw [V.valuation_bound_of_cusp_coeffs (complex_linear_part_basis ▸ le b a.2), AnalyticLocalSection.alg_hom_eq_of_separable_pow] at l
        cases e : c.sum_abs_log_finite_places_le with
        | none => simp [e] at l
        | some j => rw [e, h_loc_15386] at l; exact l.not_ge ((mem_range_iff_mul_vec_eq b).2 _)
      · rintro ⟨j, P, e, -⟩
        have : P.1 P.u⁻¹ ≤ 1 := show P.u⁻¹ ∈ P.1.valuationSubring from e ▸ trivial
        rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (uniformizer_ne_zero_3 P))] at this
        exact this.not_gt (uniformizer_valuation_below_one P)
    obtain ⟨P, hP⟩ := exists_coefficient_list O top exists_invariant_of_bounded_degree
    obtain rfl : O = P.1.valuationSubring := ValuationSubring.ext _ _ hP
    have eqv := P.1.isEquiv_valuation_valuationSubring
    obtain ⟨norm_bound_operator_action, hU⟩ := hb' ⟨V, P⟩
    have := valuation_chart_of_transcendental h hW g.tr (by rw [h_loc_15386]; cases b <;> simp [ApproximateRootTranslations.φ]) gc (h_loc_15386 ▸ projective_reduction_family) (h_loc_15386 ▸ l) norm_bound_operator_action
      (h_loc_15386 ▸ (hU _).2.1.2 ⟨(mem_range_iff_mul_vec_eq b).1, mem_valuation_subring⟩) (common_divisor_coordinates ▸ (valuation_eq_one_iff_not_lt _ (h_loc_318 b P mem_valuation_subring (h_le_5680 b hh.2))).2 fun l =>
        (eqv.lt_one_iff_lt_one.1 ((hU _).2.2.1 l).2).ne h1)
    rw [← complex_linear_part_basis, (hU _).2.2, and_iff_right (show a.1 ∈ V.V from le b a.2)] at this
    refine (eqv.lt_one_iff_lt_one.symm.trans this).trans (exists_congr fun j => ⟨fun e => ⟨P, rfl, e⟩, ?_⟩)
    rintro ⟨P', e, e'⟩
    obtain rfl : P = P' := PadicComplexValuation.eq_of_valuation_ring_subset fun f l => show f ∈ P'.1.valuationSubring from e ▸ l
    exact e'

end w_arith.UniformTestBounds
