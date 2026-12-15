import P.EqZeroOfThreePrimaryRelation_M83929

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.torsion_conjecture
namespace NumberFieldEmbeddings_1

open NumberField IntermediateField

section
variable {K : faltings_data} [NumberField K] {g k m n : ℕ} {c : The_100 g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem frobenius_derivative_criterion {A : AbelianVariety_2 K} (x : 𝓞 K) :
    (∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w), ‖E.e (x : K)‖ = 1 → padic_embedding_condition A w) ↔
    (∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 →
      padic_embedding_condition A w) ∧
      ∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        padic_embedding_condition A w := by
  simp only [norm_eq_one_iff_not_mem_ideal]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by
      simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

end

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix NumberField

variable {g k m n : ℕ} {K : faltings_data}

private theorem integer_series_to_laurent_injective :
    Function.Injective (integer_series_to_laurent : paired_residue_indices (Fin g) m → _) :=
  fun _ _ e =>
  Prod.ext (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.fst e) i)))
    (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.snd e) i)))

private theorem exists_laurent_preimage_of_smul {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    {a : paired_residue_indices (Fin g) t}
    {x} (e : integer_series_to_laurent a = s • x) :
    ∃ b : paired_residue_indices (Fin g) r, integer_series_to_laurent b = x := by
  subst h
  have one (u : Fin (s * r)) (z : ℤ) (e : ((u : ℕ) : ℤ) = s • z) :
    ∃ v : Fin r, ((v : ℕ) : ℤ) = z := by
    have p : (0 : ℤ) < s := Nat.cast_pos.2 s₀.bot_lt
    have q : ((u : ℕ) : ℤ) < s * r := by exact_mod_cast u.2
    rw [nsmul_eq_mul] at e
    lift z to ℕ using nonneg_of_mul_nonneg_right (e ▸ Nat.cast_nonneg _) p
    exact ⟨⟨z, Int.ofNat_lt.1 (lt_of_mul_lt_mul_left (e ▸ q) p.le)⟩, rfl⟩
  choose u hu using fun i => one _ _ (congrFun (congrArg Prod.fst e) i)
  choose v wed_100 using fun i => one _ _ (congrFun (congrArg Prod.snd e) i)
  exact ⟨(u, v), Prod.ext (funext hu) (funext wed_100)⟩

theorem The_100.theta_value_entry_nonvanishing.linear_independent_of_local_matrix [NumberField K] {c : The_100 g k m} (v : c.theta_value_entry_nonvanishing K n) :
    ∃ (A : AbelianVariety_2 K) (e : base_field →+* ℂ) (F : Com_100 A e g) (Ω : _) (κ : ℂ),
      c.Isw_100 A ∧
      lattice_matrix_condition F.exp.ker Ω k ∧ κ ≠ 0 ∧ (∀ l, integer_series_to_laurent l = 0 → ∀ b,
        theta_value_1 Ω (residue_period_coordinates b) = κ * e (c.table l b)) ∧
      ∀ r s : ℕ, r ≠ 0 → s * r = 16 * extension_degree_bound g k → ∀ γ : faltings_field_data K,
        (∀ P : faltings_model_data A, r • P = 0 → γ • P = P) ↔
        ∀ l, ∀ a ∈ c.classes, ∀ t, integer_series_to_laurent l = s • (integer_series_to_laurent a + k • t) →
          ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
  obtain ⟨e, Ω, κ, h_mem_2487, infinite_place_bounds_1, table⟩ := v.finite_relations_of_dvd_level
  have k₀ := v.ne_zero
  have M₀ : extension_degree_bound g k ≠ 0 := by
    unfold extension_degree_bound polynomial_level_bound
    positivity
  have := NeZero.mk (show 16 * k * extension_degree_bound g k ≠ 0 by positivity)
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
  have h_loc_16371 (b) : theta_value_1 Ω (residue_period_coordinates b) = κ * e (c.table 0 b) := by
    rw [← table, t₀, period_coordinate_eval_eq h_mem_2487, stable_of_integral_pairing, real_pairing_zero_right, zero_add]
    simp only [Complex.ofReal_zero, mul_zero, complex_phase_zero, one_mul]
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
  have linear_height_estimate {r s : ℕ} (r₀ : r ≠ 0) (sr : s * r = 16 * extension_degree_bound g k) (l x)
    (hl : integer_series_to_laurent l = s • x) : ∃ R : faltings_model_data A,
      integral_realization_type.map_abelian_variety_points A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • period_lattice_hom g x))) ∧
        ∀ γ : faltings_field_data K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (extension_degree_bound g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have y := h_loc_1782 l (a := (r : ℝ)⁻¹ • period_lattice_hom g x) (by
      rw [torsion_card_le_degree_pow, hl, show period_lattice_vector (_ • x) = _ • period_lattice_hom g x from map_nsmul (period_lattice_hom g) _ _]
      match_scalars
      field_simp
      exact_mod_cast sr.symm.trans (mul_comm s r))
    exact (exists_iterate_stable_prime_subset _ _ y).imp fun R hR => ⟨hR, fun γ => exists_independent_descent R _ γ ((coord R _ _ hR).2 y)⟩
  have cancel {r : ℕ} (r₀ : r ≠ 0) (x : period_coordinate_space (Fin g)) :
    r • (r : ℝ)⁻¹ • x = x ∧ (r : ℝ)⁻¹ • r • x = x := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0),
      inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0), and_self]
  refine ⟨A, e, F, Ω, κ, ⟨ch, (coord 0 _ 0 (by simp)).2 vanishing_of_opposite_linear_forms, fun y => ?_⟩,
    ⟨h_mem_2487, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩, infinite_place_bounds_1,
    fun l hl => integer_series_to_laurent_injective (hl.trans rfl : integer_series_to_laurent l = integer_series_to_laurent 0) ▸ h_loc_16371,
    fun r s r₀ sr γ => ⟨fun four l a ha t hl => ?_, fun torsion_action_of_projective_commutation Q hQ => ?_⟩⟩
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
  · obtain ⟨R, hR, iff⟩ := linear_height_estimate r₀ sr l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero, (cancel r₀ _).1]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have := NeZero.mk (mul_ne_zero r₀ k₀)
    have all : ∀ l ∈ c.dis_101, ∃ R : faltings_model_data A,
        integral_realization_type.map_abelian_variety_points A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • period_lattice_hom g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨x, hr⟩ :=
          exists_laurent_congruence (m := r * k) (integer_series_to_laurent a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show integer_series_to_laurent (0 : paired_residue_indices (Fin g) (r * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ := exists_residue_smul (s := s) (t := 16 * k * extension_degree_bound g k)
          (left_ne_zero_of_mul (sr.trans_ne (by positivity))) (by rw [← mul_assoc, sr]; ring) x
        obtain ⟨R, hR, iff⟩ := linear_height_estimate r₀ sr l _ hl
        refine ⟨R, ?_, (iff γ).2 (torsion_action_of_projective_commutation l a ha (t - r • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            natCast_zsmul, mul_smul, (cancel r₀ _).2,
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
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (r • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, (cancel r₀ _).2])]

theorem The_100.theta_value_entry_nonvanishing.theta_reduction_of_weighted_system {K : faltings_data} [NumberField K] {g k m n : ℕ}
    {c : The_100 g k m} (v : c.theta_value_entry_nonvanishing K n)
    (nine : 9 ∣ k) (exists_bounded_rational_representation : ∀ B : AbelianVariety_2 K, faltings_bound B = g → c.Isw_100 B →
      abelian_variety_condition_3 B) {A : AbelianVariety_2 K} (d : c.Isw_100 A)
    (x : 𝓞 K) : c.ThetaTableReduction K ((3 * x : 𝓞 K) : K) ↔
      ∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        padic_embedding_condition A w := by
  obtain ⟨B, e, F, Ω, κ, d', cover, infinite_place_bounds_1, table, torsion_action_of_projective_commutation⟩ := v.linear_independent_of_local_matrix
  have k₀ := v.ne_zero
  obtain ⟨k, rfl⟩ := nine
  have s₀ : 16 * k ≠ 0 := by omega
  have h_loc_11120 : 16 * (9 * k) / 9 = 16 * k := by omega
  have e₃ : 16 * (9 * k) / 3 = 3 * (16 * k) := by omega
  have : NeZero (16 * (9 * k) * extension_degree_bound g (9 * k)) := ⟨by simp [extension_degree_bound, polynomial_level_bound, k₀]⟩
  choose u hu using exists_residue_smul (g := g) (r := 9) (t := 16 * (9 * k)) s₀ (by ring)
  have rep : is_etale_polynomial_presentation e (fun b => c.table 0 (u b)) (NumberFieldEmbeddings_1.theta_coefficient 9 Ω) :=
    ⟨κ, infinite_place_bounds_1, funext fun b => by
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine .trans (congrArg (theta_value_1 Ω) ?_) (table 0 rfl (u b))
    rw [residue_vector_eq_inv_smul_period (u b), hu,
      show period_lattice_vector ((16 * k) • integer_series_to_laurent b) = (16 * k) • period_lattice_vector
      (integer_series_to_laurent b) from map_nsmul (period_lattice_hom g) _ _, residue_vector_eq_inv_smul_period]
    push_cast
    match_scalars
    field_simp⟩
  have iso (w) : padic_embedding_condition A w ↔ padic_embedding_condition B w := by
    obtain ⟨a, a₀, ha⟩ := d
    obtain ⟨b, b₀, hb⟩ := d'
    exact ⟨(affine_cover_comparison b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).iterated_derivative_bound_of_iso,
      (affine_cover_comparison a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).iterated_derivative_bound_of_iso⟩
  have good {w : faltings_base_field K} (E : PadicPlaceEmbedding w) (h : ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1) :=
    (iso w).trans
    (F.derivative_bound_iff_uniformization k₀ cover rep (exists_bounded_rational_representation B F.dim_eq d') fun o =>
      (norm_eq_one_iff_not_mem_ideal E _).1 h (w.asIdeal.mul_mem_right x (by simpa [base_field_order_condition] using o)))
  have three := torsion_action_of_projective_commutation 3 (16 * extension_degree_bound g (9 * k) / 3) three_ne_zero
    (Nat.div_mul_cancel ⟨16 * (16 * (3 * k) * polynomial_level_bound g (16 * (9 * k))), by
      rw [extension_degree_bound]; ring⟩)
  have lift {a : paired_residue_indices (Fin g) (16 * (9 * k))} {t} (h : integer_series_to_laurent a = (16 * k) • t) :
    ∃ b, u b = a ∧ integer_series_to_laurent b = t :=
    (exists_laurent_preimage_of_smul (r := 9) s₀ (by ring) h).imp fun b q => ⟨integer_series_to_laurent_injective (by
      rw [hu, q, h]), q⟩
  refine ⟨fun h w E o => (good E o).2 fun E' => ?_, fun h => ?_⟩
  · replace o := (norm_eq_one_iff_not_mem_ideal E' _).2 ((norm_eq_one_iff_not_mem_ideal E _).1 o)
    refine ⟨fun a b => ?_, fun s f => (three s).2 fun l a ha t q i j =>
      h.fixed l a ha t q i j E'.p E'.e s o f⟩
    obtain ⟨_, ⟨b', ⟨t, q⟩, rfl⟩, z⟩ :=
      h.eventual_prime_sum_estimate 0 rfl (u a) (u b) ⟨_, h_loc_11120 ▸ hu a⟩ ⟨_, h_loc_11120 ▸ hu b⟩ E'.p E'.e o
    obtain ⟨b', rfl, q'⟩ :=
      lift (t := integer_series_to_laurent b + 3 • t) (by
        rw [q, hu, e₃, smul_add, mul_comm 3, mul_smul (16 * k)])
    exact ⟨b', t, q', z⟩
  have key (p : ℕ) [Fact p.Prime] (ι : base_field →+* PadicAlgCl p) (o : ‖ι ((3 * x : 𝓞 K) : K)‖ = 1) :=
    let E : PadicPlaceEmbedding (Place_1.height_one_prime (ι.comp (algebraMap K base_field))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (good E o).1 (h _ E o) E
  refine ⟨?_, fun l a ha t q i j p _ ι s o f => (three s).1 ((key p ι o).2 s f) l a ha t q i j⟩
  rintro l hl a b ⟨s, hs⟩ ⟨t, ht⟩ p _ ι o
  obtain rfl : l = 0 := integer_series_to_laurent_injective hl
  obtain ⟨a, rfl, -⟩ := lift (h_loc_11120 ▸ hs)
  obtain ⟨b, rfl, -⟩ := lift (h_loc_11120 ▸ ht)
  obtain ⟨b', t', q, z⟩ := (key p ι o).1 a b
  exact ⟨_, ⟨u b', ⟨t', by rw [hu, hu, q, e₃, smul_add, mul_comm 3, mul_smul (16 * k)]⟩, rfl⟩, z⟩

end NumberFieldEmbeddings_1

end
