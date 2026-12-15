import P.DiscreteOfIntegerCoordinates_M94749
import P.SubmoduleGroupProperty_M64476

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix NumberField IntermediateField

def algebraic_orbit_condition (δ u : base_field) (v : Set base_field) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : base_field →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def equivariant_coordinate_condition (K : faltings_data) (δ z : base_field) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : base_field →+* PadicAlgCl p) (γ : faltings_field_data K),
  ‖ι δ‖ = 1 → padic_galois_compatibility ι 1 γ.1 → γ.1 z = z

structure The_100.ThetaValueCompatibility {g k m : ℕ} (c : The_100 g k m) (K : faltings_data) (δ : base_field) :
    Prop where
  eventual_prime_sum_estimate : ∀ a b : paired_residue_indices (Fin g) 8, algebraic_orbit_condition δ (c.theta_coefficient a) (c.theta_coefficient '' {b' | ∃ t,
    integer_series_to_laurent b' = integer_series_to_laurent b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    integer_series_to_laurent l = (4 * extension_degree_bound g k) • (integer_series_to_laurent a + k • t) →
    ∀ i j, equivariant_coordinate_condition K δ (c.value i l / c.value j l)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

def independent_sum_residue_weight {p g : ℕ} [Fact p.Prime] (ι : rational_alg_closure →+* PadicAlgCl p) (y : paired_residue_indices (Fin g) 8 →
    rational_alg_closure) : Prop :=
  ∀ a b : paired_residue_indices (Fin g) 8, ∃ b' t, integer_series_to_laurent b' = integer_series_to_laurent b + 2 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

private theorem exists_maximal_embedding_coordinate {p g : ℕ} [Fact p.Prime] {ι : rational_alg_closure →+* PadicAlgCl p}
    {y : paired_residue_indices (Fin g) 8 → rational_alg_closure} : independent_sum_residue_weight ι y ↔
    ∀ b : paired_residue_indices (Fin g) 8, ∃ b',
      (∃ l, 4 • (residue_period_coordinates b' - residue_period_coordinates b) = period_lattice_vector l) ∧ y b' ≠ 0 ∧ ∀ a,
      ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have mab_100 (b b' : paired_residue_indices (Fin g) 8) (t) :
    integer_series_to_laurent b' = integer_series_to_laurent b + 2 • t ↔
    4 • (residue_period_coordinates b' - residue_period_coordinates b) = period_lattice_vector t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (mab_100 b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (mab_100 b c t).2 q, z, le a⟩

theorem Com_100.period_cover_representation {K : padic_galois_group} [NumberField K] {A : AbelianVariety_2 K}
    {e : rational_alg_closure →+* ℂ} {g k : ℕ}
    (F : Com_100 A e g) {Ω} {y : paired_residue_indices (Fin g) 8 →
      rational_alg_closure} (k₀ : k ≠ 0) (cover : lattice_matrix_condition F.exp.ker Ω k)
    (rep : is_etale_polynomial_presentation e y (theta_coefficient 8 Ω)) {w : faltings_base_field K} (odd : ¬ base_field_order_condition w 2) :
    padic_embedding_condition A w ↔ ∀ E : PadicPlaceEmbedding w, independent_sum_residue_weight E.e y ∧ ∀ s : faltings_field_data K,
      padic_galois_compatibility E.e 1 s.1 →
      ∀ P : faltings_model_data A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, infinite_place_bounds_1, hy⟩ := rep
  simp only [exists_maximal_embedding_coordinate]
  obtain ⟨ε, hε⟩ := operator_compatibility.exists_algebraic_phase_lift e
  obtain ⟨P, hP⟩ := s.exists_period_linear_equiv
  let j : period_coordinate_space (Fin g) →+ dedekind_domain_field_condition_2.complex_realization_1 (dedekind_domain_field_condition_2.proper_model A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ period_vector Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    dedekind_domain_field_condition_2.exists_algebraic_theta_uniformization (A := dedekind_domain_field_condition_2.proper_model A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact mem_period_lattice_iff_exists_vector.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (dedekind_domain_field_condition_2.period_vector_eq_matrix_mul _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := mem_period_lattice_iff_exists_vector.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (dedekind_domain_field_condition_2.period_vector_eq_matrix_mul _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩, N₀, hj⟩ hε
  have point (c : paired_residue_indices (Fin g) 8) :
    geometric_differential (matrix_parameter_of_residues c) = residue_period_coordinates c := by
      ext <;> simp [residue_period_coordinates, geometric_differential, matrix_parameter_of_residues]
  have value (c) : κ * e (y c) = X.c * e (X.θ (matrix_parameter_of_residues c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing (matrix_parameter_of_residues c) :)
  have c₀ : X.c ≠ 0 := (exists_nonzero_residue_sum X.dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  have mab_100 (c c' : paired_residue_indices (Fin g) 8) :
    4 • (matrix_parameter_of_residues c' - matrix_parameter_of_residues c) ∈ prime_matrix_lattice _ ↔ ∃ l,
    4 • (residue_period_coordinates c' - residue_period_coordinates c) = period_lattice_vector l := by
    rw [mem_period_kernel_iff,
      show geometric_differential (4 • (matrix_parameter_of_residues c' - matrix_parameter_of_residues c)) = 4 • (residue_period_coordinates
      c' - residue_period_coordinates c) by
        ext <;> simp [residue_period_coordinates, geometric_differential, matrix_parameter_of_residues]]
  have exists_monic_division_degree_bound (E : PadicPlaceEmbedding w) (m : ℕ) : base_field_order_condition w m ↔ E.p ∣ m :=
    (PadicClosureEmbedding.prime_condition_iff_dvd ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : PadicPlaceEmbedding w) :=
    translated_threshold_of_padic_automorphism (ι := E.e) b (fun q => odd ((exists_monic_division_degree_bound E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c =>
    ((h E).1 c).imp fun c' q =>
    ⟨(mab_100 c c').2 q.1, maximal_coordinate_of_proportional _ infinite_place_bounds_1 value q.2⟩⟩ γ f m R fun d => o ((exists_monic_division_degree_bound E m).2 d)⟩
  obtain ⟨four, exists_derivation_value_of_ne_zero⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((exists_monic_division_degree_bound E m).1 d)
  exact ⟨fun c => (exists_derivation_value_of_ne_zero c).imp fun c' q =>
    ⟨(mab_100 c c').1 q.1, maximal_coordinate_of_proportional E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g k m n : ℕ} {K : faltings_data}

def The_100.preserves_edge_data (c : The_100 g k m) (γ : RingAut base_field) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, integer_series_to_laurent l = (4 * extension_degree_bound g k) • (integer_series_to_laurent a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem The_100.theta_value_entry_nonvanishing.base_change_degree_discriminant_bound [NumberField K] {c : The_100 g k m} (v : c.theta_value_entry_nonvanishing K n) :
    ∃ A : AbelianVariety_2 K, faltings_bound A = g ∧ c.Isw_100 A ∧ ∀ w, ¬ base_field_order_condition w 2 →
      (padic_embedding_condition A w ↔
      ∀ E : PadicPlaceEmbedding w, independent_sum_residue_weight E.e c.theta_coefficient ∧ ∀ s : faltings_field_data K, padic_galois_compatibility E.e 1 s.1 →
        c.preserves_edge_data s.1) := by
  obtain ⟨e, Ω, κ, h_mem_2487, infinite_place_bounds_1, table⟩ := v.finite_relations_of_dvd_level
  have k₀ := v.ne_zero
  have M₀ : extension_degree_bound g k ≠ 0 := by
    unfold extension_degree_bound polynomial_level_bound
    positivity
  have := NeZero.mk (show 16 * k * extension_degree_bound g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : torsion_card_le_degree_pow (extension_degree_bound g k)
    (integer_series_to_laurent (0 : paired_residue_indices (Fin g) (16 * k * extension_degree_bound g k))) = 0 :=
    (congrArg _ period_lattice_vector_zero).trans (smul_zero _)
  have hy (b) : NumberFieldEmbeddings_1.theta_coefficient 8 Ω b = κ * e (c.theta_coefficient b) := by
    obtain ⟨b', q⟩ := exists_residue_smul (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, period_coordinate_eval_eq h_mem_2487, stable_of_integral_pairing, real_pairing_zero_right,
      zero_add, residue_vector_eq_inv_smul_period b', q,
      show period_lattice_vector ((2 * k) • integer_series_to_laurent b) = (2 * k) • period_lattice_vector
        (integer_series_to_laurent b) from map_nsmul (period_lattice_hom g) _ _, NumberFieldEmbeddings_1.theta_coefficient,
        residue_vector_eq_inv_smul_period]
    simp only [Complex.ofReal_zero, mul_zero, complex_phase_zero, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotient_invariant_family h_mem_2487 k₀ (L := c.dis_101) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.exists_generic_torsion_point infinite_place_bounds_1 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show NumberFieldEmbeddings_1.theta_coefficient 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinite_place_bounds_1]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.integral_solution_of_inverse_matrices.trans (by
      simp only [c.period_lattice_scaled_coordinates k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.exists_integral_projective_family
  have cone := @h.torsion_relation_evaluation _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_mem_2487.exists_period_linear_equiv
  have h_loc_1782 (l) {a} (q : 16 • a = torsion_card_le_degree_pow (extension_degree_bound g k) (integer_series_to_laurent l)) :
    is_etale_polynomial_presentation e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have vanishing_of_opposite_linear_forms : is_etale_polynomial_presentation e c.origin (f 0) := by
    simpa only [origin, map_zero] using h_loc_1782 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : fixing_subgroup (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, exists_iterate_stable_prime_subset, coord, exists_independent_descent⟩ := bounded_parameter_field_condition K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨vanishing_of_opposite_linear_forms.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.exists_bounded_rational_representation.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.exists_bounded_rational_representation.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (integral_realization_type.map_abelian_variety_points A (i := algebraMap K base_field) e rfl) :=
    map_abelian_variety_points_injective (dedekind_domain_field_condition_2.proper_model A) e rfl
  have rep (Q : faltings_model_data A) : ∃ a, integral_realization_type.map_abelian_variety_points A e rfl Q = F.exp (T (P a)) :=
    ((F.exp_parameter_spec.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have linear_height_estimate (l x) (hl : integer_series_to_laurent l = (4 * extension_degree_bound g k) • x) : ∃ R : faltings_model_data A,
      integral_realization_type.map_abelian_variety_points A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • period_lattice_hom g x))) ∧
        ∀ γ : faltings_field_data K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (extension_degree_bound g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := h_loc_1782 l (a := (4 : ℝ)⁻¹ • period_lattice_hom g x) (by
      rw [torsion_card_le_degree_pow, hl, show period_lattice_vector (_ • x) = _ • period_lattice_hom g x from map_nsmul (period_lattice_hom g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (exists_iterate_stable_prime_subset _ _ y).imp fun R hR => ⟨hR, fun γ => exists_independent_descent R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 vanishing_of_opposite_linear_forms, fun y => ?_⟩, fun w odd =>
    (F.period_cover_representation k₀ ⟨h_mem_2487, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ,
      infinite_place_bounds_1, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun torsion_action_of_projective_commutation Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have filtered_piece_le_homogeneous_image (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.filtered_piece_le_homogeneous_image, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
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
    exact mem_period_subgroup_iff_1.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := mem_period_subgroup_iff_1.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := linear_height_estimate l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : period_coordinate_space (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.dis_101, ∃ R : faltings_model_data A,
        integral_realization_type.map_abelian_variety_points A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • period_lattice_hom g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ :=
          exists_laurent_congruence (m := 4 * k) (integer_series_to_laurent a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show integer_series_to_laurent (0 : paired_residue_indices (Fin g) (4 * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ :=
          exists_residue_smul (s := 4 * extension_degree_bound g k) (t := 16 * k * extension_degree_bound g k) (by
            positivity)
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
theorem Isomorphic_1.iterated_derivative_bound_of_iso {A B : AbelianVariety_2 K} (i : Isomorphic_1 A B) {w : faltings_base_field K}
    (h : padic_embedding_condition B w) : padic_embedding_condition A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg integral_realization_type.point_morphism_1 (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change spec_over_field_map _ (base_field_automorphism_comp_algebra_map γ) ≫ (φ P).point_morphism_1 = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem The_100.theta_value_entry_nonvanishing.period_cover_representation [NumberField K] {c : The_100 g k m} (v : c.theta_value_entry_nonvanishing K n)
    {A : AbelianVariety_2 K}
    (d : c.Isw_100 A) (w : faltings_base_field K) (h : ¬ base_field_order_condition w 2) : padic_embedding_condition A w ↔
      ∀ E : PadicPlaceEmbedding w, independent_sum_residue_weight E.e c.theta_coefficient ∧ ∀ s : faltings_field_data K, padic_galois_compatibility E.e 1 s.1 →
        c.preserves_edge_data s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.base_change_degree_discriminant_bound
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(affine_cover_comparison b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).iterated_derivative_bound_of_iso,
    (affine_cover_comparison a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).iterated_derivative_bound_of_iso⟩ (good w h)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.torsion_conjecture
namespace NumberFieldEmbeddings_1

open NumberField IntermediateField

section
variable {K : faltings_data} [NumberField K] {g k m n : ℕ} {c : The_100 g k m}
    {A : AbelianVariety_2 K}

omit [NumberField K] in
theorem norm_eq_one_iff_not_mem_ideal {w : faltings_base_field K} (E : PadicPlaceEmbedding w) (x : 𝓞 K) :
    ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge,
    le_antisymm (Place_1.norm_integer_le_one (E.e.comp (algebraMap K base_field)) x)⟩

theorem The_100.theta_value_entry_nonvanishing.double_mem_iff_local_condition (v : c.theta_value_entry_nonvanishing K n) (d : c.Isw_100 A) (x : 𝓞 K) :
    c.ThetaValueCompatibility K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w),
      ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → padic_embedding_condition A w := by
  have odd {w : faltings_base_field K} (E : PadicPlaceEmbedding w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) :
    ¬ base_field_order_condition w 2 := fun o =>
    (norm_eq_one_iff_not_mem_ideal E _).1 h (w.asIdeal.mul_mem_right x (by simpa [base_field_order_condition] using o))
  refine ⟨fun h w E u => (v.period_cover_representation d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (norm_eq_one_iff_not_mem_ideal E' _).2 ((norm_eq_one_iff_not_mem_ideal E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.eventual_prime_sum_estimate a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : base_field →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : PadicPlaceEmbedding (Place_1.height_one_prime (ι.comp (algebraMap K base_field))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (v.period_cover_representation d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

end NumberFieldEmbeddings_1

end
