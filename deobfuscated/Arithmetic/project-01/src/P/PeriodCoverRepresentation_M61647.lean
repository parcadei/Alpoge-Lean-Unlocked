import P.PeriodCoverRepresentation_M18342
import P.DiscreteOfIntegerCoordinates_M72936
import P.ExistsGroupHomOfMulOnPoints_M84162

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix Eff_100

variable {g k m n : ℕ} {K : Equ_100}

def The_100.preserves_edge_data (c : The_100 g k m) (γ : RingAut Alg_100) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, up l = (4 * extension_degree_bound g k) • (up a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem The_100.theta_value_entry_nonvanishing.base_change_degree_discriminant_bound [NumberField K] {c : The_100 g k m} (v : c.theta_value_entry_nonvanishing K n) :
    ∃ A : Abe_100 K, dim A = g ∧ c.Isw_100 A ∧ ∀ w, ¬ Isr_100 w 2 → (iterated_derivative_bound A w ↔
      ∀ E : TaggedMatrixPreservation w, independent_sum_residue_weight E.e c.theta_coefficient ∧ ∀ s : compatible_group_actions K, padic_automorphism_condition E.e 1 s.1 → c.preserves_edge_data s.1) := by
  obtain ⟨e, Ω, κ, h_mem_2487, infinite_place_bounds_1, table⟩ := v.finite_relations_of_dvd_level
  have k₀ := v.ne_zero
  have M₀ : extension_degree_bound g k ≠ 0 := by
    unfold extension_degree_bound polynomial_level_bound
    positivity
  have := NeZero.mk (show 16 * k * extension_degree_bound g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : torsion_card_le_degree_pow (extension_degree_bound g k) (up (0 : FiniteRelationWitnesses (Fin g) (16 * k * extension_degree_bound g k))) = 0 :=
    (congrArg _ lattice_embedding_zero).trans (smul_zero _)
  have hy (b) : NumberFieldEmbeddings_1.theta_coefficient 8 Ω b = κ * e (c.theta_coefficient b) := by
    obtain ⟨b', q⟩ := exists_scaled_relation_witness (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, generic_point_eq_orbit_eval h_mem_2487, trdeg_of_independent_coordinate_polynomials, sym_zero_1, zero_add, integral_generator_mod_prime b', q,
      show exists_kernel_vector_or_bounded_multiplier ((2 * k) • up b) = (2 * k) • exists_kernel_vector_or_bounded_multiplier (up b) from map_nsmul (period_lattice_hom g) _ _, NumberFieldEmbeddings_1.theta_coefficient, integral_generator_mod_prime]
    simp only [Complex.ofReal_zero, mul_zero, ex_zero_2, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotient_invariant_family h_mem_2487 k₀ (L := c.dis_101) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.exists_generic_torsion_point infinite_place_bounds_1 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show NumberFieldEmbeddings_1.theta_coefficient 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinite_place_bounds_1]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.integral_solution_of_inverse_matrices.trans (by
      simp only [c.period_lattice_scaled_coordinates k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.exists_integral_projective_family
  have cone := @h.torsion_relation_evaluation _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_mem_2487.exists_continuous_linear_equiv_uniformization
  have h_loc_1782 (l) {a} (q : 16 • a = torsion_card_le_degree_pow (extension_degree_bound g k) (up l)) : is_etale_polynomial_presentation e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have vanishing_of_opposite_linear_forms : is_etale_polynomial_presentation e c.origin (f 0) := by
    simpa only [origin, map_zero] using h_loc_1782 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : Eff_100.bou_100 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, exists_iterate_stable_prime_subset, coord, exists_independent_descent⟩ := bounded_parameter_field_condition K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨vanishing_of_opposite_linear_forms.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.exists_bounded_rational_representation.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.exists_bounded_rational_representation.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (WittCoordinateLift.map A (i := algebraMap K Alg_100) e rfl) := PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) e rfl
  have rep (Q : TranslatedThresholdFamily A) : ∃ a, WittCoordinateLift.map A e rfl Q = F.exp (T (P a)) :=
    ((F.exp_parameter_spec.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have linear_height_estimate (l x) (hl : up l = (4 * extension_degree_bound g k) • x) : ∃ R : TranslatedThresholdFamily A,
      WittCoordinateLift.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • period_lattice_hom g x))) ∧ ∀ γ : compatible_group_actions K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (extension_degree_bound g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := h_loc_1782 l (a := (4 : ℝ)⁻¹ • period_lattice_hom g x) (by
      rw [torsion_card_le_degree_pow, hl, show exists_kernel_vector_or_bounded_multiplier (_ • x) = _ • period_lattice_hom g x from map_nsmul (period_lattice_hom g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (exists_iterate_stable_prime_subset _ _ y).imp fun R hR => ⟨hR, fun γ => exists_independent_descent R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 vanishing_of_opposite_linear_forms, fun y => ?_⟩, fun w odd =>
    (F.period_cover_representation k₀ ⟨h_mem_2487, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ, infinite_place_bounds_1, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun torsion_action_of_projective_commutation Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have filtered_piece_le_homogeneous_image (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.filtered_piece_le_homogeneous_image, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := rep Q
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (filtered_piece_le_homogeneous_image y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (filtered_piece_le_homogeneous_image y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : is_etale_polynomial_presentation e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (exists_iterate_stable_prime_subset _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact mem_period_subgroup_locus_iff.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := mem_period_subgroup_locus_iff.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := linear_height_estimate l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.dis_101, ∃ R : TranslatedThresholdFamily A,
        WittCoordinateLift.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • period_lattice_hom g l))) ∧ γ • R = R := fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ := dist_le_of_rare_residue_error (m := 4 * k) (up a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show up (0 : FiniteRelationWitnesses (Fin g) (4 * k)) = 0 from rfl, zero_add, zero_add] at hu
        obtain ⟨l, hl⟩ := exists_scaled_relation_witness (s := 4 * extension_degree_bound g k) (t := 16 * k * extension_degree_bound g k) (by positivity)
          (by ring) r
        obtain ⟨R, hR, iff⟩ := linear_height_estimate l _ hl
        refine ⟨R, ?_, (iff γ).2 (torsion_action_of_projective_commutation l a ha (t - 4 • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            show (4 : ℝ)⁻¹ • ((4 * k : ℕ) : ℤ) • period_lattice_hom g u = k • period_lattice_hom g u by module,
            (ker _).2 ((mem (k • period_lattice_hom g u)).2 (X.exponent u)), add_zero]
        · rw [hl, smul_sub, ← add_sub_assoc, hu]
          module
      | zero => exact ⟨0, by simp, smul_zero _⟩
      | add _ _ _ _ p q =>
        obtain ⟨R, p, p'⟩ := p
        obtain ⟨S, q, q'⟩ := q
        exact ⟨R + S, by simp only [map_add, smul_add, p, q], by rw [smul_add, p', q']⟩
      | neg _ _ p =>
        obtain ⟨R, p, p'⟩ := p
        exact ⟨-R, by simp only [map_neg, smul_neg, p], by rw [smul_neg, p']⟩
    obtain ⟨a, ha⟩ := rep Q
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (4 • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, show (4 : ℝ)⁻¹ • 4 • a = a by module])]

open CategoryTheory in
theorem Isomorphic_1.iterated_derivative_bound_of_iso {A B : Abe_100 K} (i : Isomorphic_1 A B) {w : Pad_200 K} (h : iterated_derivative_bound B w) : iterated_derivative_bound A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg WittCoordinateLift.hom (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change induced_scheme_morphism_1 _ (automorphism_fixes_base_map γ) ≫ (φ P).hom = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem The_100.theta_value_entry_nonvanishing.period_cover_representation [NumberField K] {c : The_100 g k m} (v : c.theta_value_entry_nonvanishing K n) {A : Abe_100 K}
    (d : c.Isw_100 A) (w : Pad_200 K) (h : ¬ Isr_100 w 2) : iterated_derivative_bound A w ↔
      ∀ E : TaggedMatrixPreservation w, independent_sum_residue_weight E.e c.theta_coefficient ∧ ∀ s : compatible_group_actions K, padic_automorphism_condition E.e 1 s.1 → c.preserves_edge_data s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.base_change_degree_discriminant_bound
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(affine_cover_comparison b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).iterated_derivative_bound_of_iso,
    (affine_cover_comparison a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).iterated_derivative_bound_of_iso⟩ (good w h)

end NumberFieldEmbeddings_1
