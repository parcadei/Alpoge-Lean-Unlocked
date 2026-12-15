import P.FieldConditionOfComputable_M11722

namespace NumberFieldEmbeddings_1

variable {β : ℕ → ℕ}

section
open Matrix Eff_100
open private complex_structure_condition.integral_condition_of_dvd IsPolarizationOfExponent.integral_condition_of_dvd IsInvariantCoveringOn.graded_frame_lattice_transfer period_subgroup_matrix_condition.graded_frame_lattice_transfer
  lattice_rank_condition.integral_period_pairing from P.TorusApproximationOfLinearMaps_M29564

theorem computable_bound_of_matrix_height_1 (hβ : ∀ n, β n ≤ n) (s : lattice_matrix_height_condition β) : number_field_matrix_bound_13 β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := valuation_cover_of_finite_data
  let t : ℕ → ℕ := fun n => S n + 16 * n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := ind_102.val_166.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := ind_102.val_166.counting_profile_condition_factorial (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, ind_102.val_166.add (ind_102.val_166.mul (ind_102.val_166.counting_profile_condition_factorial hs)
      (ind_102.val_166.pow (ind_102.val_166.add (ind_102.val_166.mul hs hs) (.const 1)) hs)) (ind_102.val_166.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, eve_101, span⟩ := s n K A _ _ _ _ hb hd hK good F.exp_parameter_spec
  replace hd := hd.trans (hβ n)
  obtain ⟨j', exists_pow_fix_of_is_algebraic, pr⟩ := exists_flat_frame_of_orbit_approximation fac.1
  obtain rfl : j = j' := eve_101.presentation_support_restriction (eve_101.1.trans exists_pow_fix_of_is_algebraic.1.symm)
  have card : Fintype.card (Fin (8 * Eff_100.dim A) ⊕ Fin (8 * Eff_100.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : integral_matrix_compatibility_1 j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨complex_structure_condition.integral_condition_of_dvd (period_subgroup_matrix_condition.graded_frame_lattice_transfer fac F.flat_graded_frame F.kernel eve_101 (IsInvariantCoveringOn.graded_frame_lattice_transfer pr card span))
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (lattice_rank_condition.integral_period_pairing
      (fac.lattice_representation_of_kernel_condition eve_101 (Nat.factorial_ne_zero _) (f _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.flat_graded_frame F.kernel).imp
      fun E h => IsPolarizationOfExponent.integral_condition_of_dvd h (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem computable_of_matrix_bounds (hβ : ∀ n, β n ≤ n) (l : arithmetic_geometry_condition) (c : arithmetic_scheme_condition_4)
    (b : number_field_matrix_bound_13 β) (i : arithmetic_morphism_condition) : lattice_matrix_number_field_condition β := by
  obtain ⟨H, hH, b⟩ := b
  obtain ⟨I, hI, i⟩ := i
  refine ⟨fun n => I (H n + 2 * n), hI.comp (by fun_prop), fun n K _ A e g F hb hg hK good χ hχ => ?_⟩
  obtain ⟨hd, E, hE⟩ := b n K A e g F hb hg hK good
  replace hg := hg.trans (hβ n)
  have hdvd : (H n).factorial ∣ (H n + 2 * n).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact i _ _ F.complex F.law χ E _ (by simp; omega) (complex_structure_condition.integral_condition_of_dvd hd hdvd) (IsPolarizationOfExponent.integral_condition_of_dvd hE hdvd)
    (c K A e g F χ hχ E _ hE) fun s a ha => (l K A A e g F F a ha).1 s

end

section
open Matrix NumberField Module IdealMatrices int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData

theorem computable_growth_of_matrix_height (hβ : ∀ n, β n ≤ n) (f : algebraic_size_condition) (q : period_matrix_arithmetic_condition) (s : lattice_matrix_height_condition β) :
    arithmetic_matrix_condition_15 β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := computable_number_field_degree_bound
  have hH : Computable fun x : ℕ × ℕ => Q (number_field_degree_bound_5 (x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * x.1 + (F (S x.1 + 16 * x.1 + x.2)).factorial)) := by
    generalize number_field_degree_bound_5 = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (number_field_degree_bound_5 (n + 8 + k.factorial) + S n + (9 * n + (F (S n + 16 * n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨h_mem_2487, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, eve_101, span⟩ := s n K A σ U t u hb hA hK good x
  replace hb := hb.trans (hβ n)
  replace hA := hA.trans (hβ n)
  have inside := f _ _ (S n + 16 * n + k) _ W j Ω (by omega) factor eve_101 (span.mono (by omega))
    ⟨h_mem_2487, N, hN, ker, fun v wed_100 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v wed_100) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := approximate_translation_weight_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := frobenius_lift_bound (n := n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.bounded_doubled_coordinates k₀ r)
    (by omega) k₀ le_add_self fun _ => B.affine_lie_morphism_of_torsion_fixed k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open IdealMatrices int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap NumberField Height

attribute [local irreducible] Computable in
theorem ring_computable_of_bounded_growth (hβ : ∀ n, β n ≤ n) (h : arithmetic_matrix_condition_15 β) : computable_algebraic_torsion_value_bound β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := log_height_le_of_orbit_approximation
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * n)).factorial * n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (towerConst_1 D * (n * n.factorial + n + 1)) + (number_field_degree_bound (n + t) + 3 ^
        (towerConst_1 (number_field_degree_bound (n + t)) * (n * n.factorial + n + 1))) + (H n t + (n + n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * x.1)).factorial * x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable number_field_degree_bound := by
      unfold number_field_degree_bound
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (towerConst_1 x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := computable_tower_constant
      generalize towerConst_1 = τ at this ⊢
      fun_prop
    exact ⟨_, val_166.add (val_166.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (val_166.add .fst .snd)))))
      (val_166.add hH (by fun_prop : Computable fun x : ℕ × ℕ => x.1 + x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb' hg' hK good k M X M₀ transform_compatible d c => ?_⟩
  have hb := hb'.trans (hβ n)
  have hg := hg'.trans (hβ n)
  obtain ⟨D, hD, b⟩ := b n t
  beta_reduce
  generalize B (n, t) = B at b ⊢
  obtain ⟨L', _, total_degree_le_twice, h_arg_1860, fix⟩ := F.uniformization_chart_degree_bound c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans transform_compatible
  have h_loc_9582 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have exists_pow_fix_of_is_algebraic (m : polynomial_map_family_condition (Eff_100.dim A) → ℤ) :
      eve_101 X.Ω (exists_kernel_vector_or_bounded_multiplier (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, ComplexArithmetic.K.eve_101]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : polynomial_map_family_condition (Eff_100.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (exists_pow_fix_of_is_algebraic (Sum.elim l.1 l.2))⟩
  have exp (m : polynomial_map_family_condition (Eff_100.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← exists_pow_fix_of_is_algebraic, ← map, ← map_nsmul, X.exponent]
  have low := h n t K A _ _ _ _ hb' hg' hK good F.exp_parameter_spec X.Ω
   ⟨X.exi_130, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := approximate_translation_weight_bound K n
  obtain ⟨e', ε, _, _, Y, ρ, definable_vector_combination, eq', -, r⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := F.exp) rfl
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩ X.exi_130 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, scaled_ball_mean_le_integral⟩ := frobenius_lift_bound (n := n + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left transform_compatible) h_loc_9582 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (definable_vector_combination.bounded_doubled_coordinates X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => definable_vector_combination.affine_lie_morphism_of_torsion_fixed X.ne_zero r
  replace scaled_ball_mean_le_integral := nat_abs_le_pow_of_log_bound hK size scaled_ball_mean_le_integral
  replace eq := eq.trans eq'
  have dyadic_quadratic_valuation_bound := eq' ▸ Y.dyadic_quadratic_valuation_bound
  generalize 3 ^ (towerConst_1 D * _) = x₁, 3 ^ (towerConst_1 _ * _) = x₂, number_field_degree_bound _ = x₃ at b deg scaled_ball_mean_le_integral h_arg_1860
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.exi_130 (eq ▸ low.mono (by omega)) (theta_matrix_relation_refl _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := exists_bounded_orbit_generator z.i hL (scaled_ball_mean_le_integral.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := exists_bounded_orbit_generator (B := B) (e.comp (algebraMap L' Alg_100)) (total_degree_le_twice.trans (by omega))
    (h_arg_1860.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := encard_automorphism_orbit_add_smul_le o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (theta_coefficient_ne_zero X.exi_130 (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)) M₀)
  have val := fun a x => X.exists_theta_preimage_of_torsion M₀ d z eq b₀ a (x := x)
  refine ⟨(theta_coefficient M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((arithmetic_complexity_bounds_refl s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.is_algebraic_of_torsion M₀ d dyadic_quadratic_valuation_bound n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end

open ComplexArithmetic.K Module NumberField Eff_100

attribute [local irreducible] Computable in
theorem lattice_matrix_height_condition.exists_bounded_abelian_variety_data (hβ : ∀ n, β n ≤ n) (s : lattice_matrix_height_condition β) : ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : Equ_100) [NumberField K] n N (A : Abe_100 K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      abelian_variety_bound (β N) n A → ∃ k m, ∃ c : The_100 (dim A) k m, c.theta_value_entry_nonvanishing K n ∧ c.projective_point_field_condition (H (n, N)) ∧ c.Isw_100 A := by
  obtain ⟨k, hk, covers⟩ := field_coordinate_relations_of_computable residue_matrix_bound_1 (computable_of_matrix_bounds hβ number_field_matrix_spec arithmetic_scheme_condition_holds_3
    (computable_bound_of_matrix_height_1 hβ s) (matrix_condition_of_stronger_condition finite_group_factorial_bound))
  obtain ⟨B, hB, exists_uniform_level_constants⟩ := ring_computable_of_bounded_growth hβ (computable_growth_of_matrix_height hβ matrix_condition_of_factorial_bound period_matrix_polynomial_height_bound s)
  obtain ⟨r, hr, e₁⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ N, polynomial_level_bound N (16 * (k N).factorial) = r N :=
    ⟨_, by unfold polynomial_level_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨l, hl, e₂⟩ : ∃ l : ℕ → ℕ, Computable l ∧ ∀ N, field_count_bound N (k N).factorial = l N :=
    ⟨_, by simp only [field_count_bound, e₁]; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, e₃⟩ : ∃ b : ℕ → ℕ, Computable b ∧ ∀ N, B N (l N) = b N := ⟨_, hB.comp .id hl, fun _ => rfl⟩
  obtain ⟨t, ht, e₄⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ N, submodule_bound_of_finite_ring_bounds (b N) (b N) = t N :=
    ⟨_, by unfold submodule_bound_of_finite_ring_bounds; fun_prop, fun _ => rfl⟩
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ x : ℕ × ℕ, finite_height_bound x.2 x.1 (k x.2).factorial (b x.2) +
      x.1 * b x.2 * (2 * field_count_bound x.2 (k x.2).factorial ^ 2) + b x.2 = D x := by
    refine ⟨_, ?_, fun _ => rfl⟩
    simp only [finite_height_bound, e₁, e₂, e₄]
    unfold submodule_bound_of_finite_ring_bounds
    fun_prop
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun x => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + ((k x.2).factorial + D x + D x), by fun_prop,
    fun K _ n N A hn le hd scaled_ball_mean_le_integral ⟨d₂, good⟩ => ?_⟩
  obtain ⟨d₁, d₃⟩ := le_min_iff.1 hd
  have hK := And.intro (d₃.trans le) (scaled_ball_mean_le_integral.trans le)
  have window_of_bad_reduction := fun w E (o : N < TaggedMatrixPreservation.p E) => good w E (le.trans_lt o)
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((residue_matrix_bound_1 K).2 A e).1
  obtain ⟨X, cover⟩ := covers N K A e _ F d₁ d₂ hK window_of_bad_reduction
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := exists_uniform_level_constants N (field_count_bound N (k N).factorial) K A e _ F d₁ d₂ hK window_of_bad_reduction _
    (field_count_bound (dim A) (k N).factorial) X (by unfold field_count_bound polynomial_level_bound; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polynomial_level_bound_mono (by omega) (d₂.trans (hβ N)))))
    ((dvd_mul_right _ _).mul_right _) cover
  rw [e₂, e₃] at h low
  obtain ⟨m, C, p, q, u, -⟩ := NumberFieldEmbeddings_1.exists_bounded_abelian_variety_data residue_matrix_bound_1 number_field_matrix_spec number_field_extension_condition_holds_15 submodule_group_property cover
    (d₂.trans (hβ N)) hn d₃ ((number_field_prime_condition_holds_1 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
      (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans scaled_ball_mean_le_integral)) ⟨le_rfl, good⟩ c₀ h low (eq (n, N))
        (eq' (n, N))
  exact ⟨_, m, C, p, q, u⟩

end NumberFieldEmbeddings_1
