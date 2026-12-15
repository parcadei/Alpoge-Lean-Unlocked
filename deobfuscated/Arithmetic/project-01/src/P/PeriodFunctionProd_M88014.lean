import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607
import P.ExistsIntegralPolynomialRelation_M46591
import P.NumberFieldChartComparison_M28293
import P.MemAdjointIffLatticePair_M02552

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField CategoryTheory AlgebraicGeometry ComplexTorusAction MvPolynomial
open scoped Pointwise

namespace is_fractional_ideal

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (auxiliary_index_type (Fin g))} {q : ℕ}

theorem period_function_zero_one : period_function_condition_1 Ω L 0 1 :=
  ⟨⟨fun _ => 1, differentiable_const 1, fun a => by simp [ex]⟩, fun l _ => funext fun x => by simp [trdeg_of_independent_coordinate_polynomials, ex]⟩

theorem period_function_prod {β : Type} (s : Finset β) {f : β → V (Fin g) → ℂ} (h : ∀ b, period_function_condition_1 Ω L q (f b)) :
    period_function_condition_1 Ω L (s.card * q) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (period_function_zero_one : period_function_condition_1 Ω L 0 1)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_mul, one_mul, add_comm]
    exact (h b).mul ih

end is_fractional_ideal

open is_fractional_ideal in
theorem analytic_differential_of_geometry : number_field_ideal_factorization_condition → is_fractional_ideal := by
  intro lift K _ A e m c U t u hu k Z X α P a law param dense r r₀ hr F hF zero
  obtain ⟨rat, nz, -⟩ := lift K A e m c U t u hu k Z X law
  obtain ⟨s, rfl⟩ := hr
  classical
  have s₀ : s ≠ 0 := by rintro rfl; exact r₀ rfl
  let pro_100 : Option (Fin (s ^ 2) → Fin 4 → Fin m) → V (Fin (dim A)) → ℂ :=
    fun o => o.elim F fun μ => ∏ j, Z.embedding_comparison_of_local_bounds (μ j)
  have exists_projective_coordinate_factor (μ : Fin (s ^ 2) → Fin 4 → Fin m) (x) : pro_100 (some μ) x = ∏ j, Z.embedding_comparison_of_local_bounds (μ j) x :=
    Finset.prod_apply ..
  have extended_function_family (o) : period_function_condition_1 X.Ω X.lattice ((s + s) ^ 2) (pro_100 o) := by
    cases o with
    | none => exact hF
    | some μ =>
      have := period_function_prod Finset.univ fun j => rat.form (μ j)
      rwa [Finset.card_univ, Fintype.card_fin, show s ^ 2 * 2 ^ 2 = (s + s) ^ 2 by ring] at this
  choose h hd he using fun o => (extended_function_family o).1
  obtain ⟨E, E₀, value⟩ : ∃ E : V (Fin (dim A)) → ℂ, (∀ x, E x ≠ 0) ∧ ∀ o x, pro_100 o x = E x * h o (eve_101 X.Ω x) :=
    ⟨fun x => ex ((((s + s) ^ 2 : ℕ) : ℝ) * (complex_of_rooted_direction_system x.1 ⬝ᵥ eve_101 X.Ω x)), fun x => ex_ne_zero_2 _, he⟩
  obtain ⟨R, hR⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  have h_loc_21373 (w) : ∃ μ, h (some μ) w ≠ 0 := by
    obtain ⟨x, rfl⟩ : ∃ x, eve_101 X.Ω x = w := ⟨R.symm w, by rw [← hR]; exact R.apply_symm_apply w⟩
    obtain ⟨i, hi⟩ := nz x
    refine ⟨fun _ => i, fun h0 => hi ?_⟩
    have := value (some fun _ => i) x
    rw [h0, mul_zero, exists_projective_coordinate_factor, Finset.prod_const, Finset.card_univ] at this
    exact (pow_eq_zero_iff (by simp [s₀])).1 this
  let W := (Z.linear.toLinearEquiv' (Z.linear.invertibleOfIsUnitDet Z.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have cover (x) : Z.cover x = u (W (eve_101 X.Ω x)) := by
    rw [Z.coordinate_pow_eq_sum, law.period]
    rfl
  have T1 : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ j, eval (fun μ => h (some μ) (eve_101 X.Ω (a j))) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 := by
    intro Q d hQ hz w
    have key := number_field_chart_comparison (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) (P := P) ⟨hu.1, hu.2, hu.3, hu.4⟩ (e.comp (algebraMap K Alg_100))
      (f := fun v μ => h (some μ) (W.symm v)) (differentiable_pi.2 fun μ => (hd (some μ)).comp W.symm.differentiable)
      (fun v h0 => (h_loc_21373 (W.symm v)).elim fun μ hμ => hμ (congrFun h0 μ)) (fun τ v hτ hp b c' => ?_) dense
      (z := fun j => W (eve_101 X.Ω (a j))) (fun j => (congrArg WittCoordinateLift.derivation_compatibility_of_realizations (cover (a j))).symm.trans (param j)) hQ
      (fun j => by simpa using hz j) (W w)
    · simpa using key
    · obtain ⟨x, hx⟩ : ∃ x, W (eve_101 X.Ω x) = v := ⟨R.symm (W.symm v), by rw [← hR, R.apply_symm_apply, W.apply_symm_apply]⟩
      subst hx
      simp only [W.symm_apply_apply]
      have h_loc_21455 : (τ : ℂ →+* ℂ).comp (e.comp (algebraMap K Alg_100)) = e.comp (algebraMap K Alg_100) := RingHom.ext hτ
      have h_loc_20612 : specMap_1 (τ : ℂ →+* ℂ) ≫ (Z.cover x).derivation_compatibility_of_realizations = (Z.cover x).derivation_compatibility_of_realizations := by rw [cover]; exact hp
      have h_loc_16716 : specMap_1 (τ : ℂ →+* ℂ) ≫ (Z.cover (-x)).derivation_compatibility_of_realizations = (Z.cover (-x)).derivation_compatibility_of_realizations := by
        have h1 : WittCoordinateLift.map A (τ : ℂ →+* ℂ) h_loc_21455 (Z.cover x) = Z.cover x := WittCoordinateLift.ext h_loc_20612
        rw [map_neg]
        exact congrArg WittCoordinateLift.derivation_compatibility_of_realizations ((map_neg _ _).trans (congrArg Neg.neg h1))
      let co : is_dependent_over_set.SmoothCoordinateFrame A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
      have scale (y) (hy : specMap_1 (τ : ℂ →+* ℂ) ≫ (Z.cover y).derivation_compatibility_of_realizations = (Z.cover y).derivation_compatibility_of_realizations) :
          ∃ l : ℂ, l ≠ 0 ∧ ∀ i, τ (Z.form i y) = l * Z.form i y := by
        have h1 := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.map co (τ : ℂ →+* ℂ) (Z.exists_derivation_test_family y)
        rw [hy] at h1
        obtain ⟨l, hl⟩ := (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul co (Z.exists_derivation_test_family y)).1 h1
        exact ⟨l, l.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hl i⟩
      obtain ⟨l₁, h_arg_5445, hl₁⟩ := scale x h_loc_20612
      obtain ⟨l₂, h_arg_6241, hl₂⟩ := scale (-x) h_loc_16716
      have h_loc_11058 (μ : Fin (s ^ 2) → Fin 4 → Fin m) :
          τ (pro_100 (some μ) x) = ((l₁ * l₂) ^ 2) ^ (s ^ 2) * pro_100 (some μ) x := by
        have h_loc_8128 (i : Fin 4 → Fin m) : τ (Z.embedding_comparison_of_local_bounds i x) = (l₁ * l₂) ^ 2 * Z.embedding_comparison_of_local_bounds i x := by
          simp only [PeriodCoverData.embedding_comparison_of_local_bounds, map_mul, hl₁, hl₂]
          ring
        rw [exists_projective_coordinate_factor, map_prod, Finset.prod_congr rfl fun j _ => h_loc_8128 (μ j), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hh (μ : Fin (s ^ 2) → Fin 4 → Fin m) : h (some μ) (eve_101 X.Ω x) = (E x)⁻¹ * pro_100 (some μ) x := by
        rw [value, inv_mul_cancel_left₀ (E₀ x)]
      rw [hh, hh, mul_div_mul_left _ _ (inv_ne_zero (E₀ x)), map_div₀, h_loc_11058, h_loc_11058,
        mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero h_arg_5445 h_arg_6241)))]
  have transfer : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ w, h none w = 0 → eval (fun μ => h (some μ) w) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 :=
    fun Q d hQ H => T1 Q d hQ fun j => H _ (by
      have := value none (a j)
      rw [show pro_100 none (a j) = F (a j) from rfl, zero (a j) ⟨j, rfl⟩] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (E₀ _))
  have split_permuted_configuration (x : V (Fin (dim A))) (l : (Fin (dim A) → ℤ) × (Fin (dim A) → ℤ)) :
      ∃ c : ℂ, (fun o => h o (eve_101 X.Ω (x + (k : ℝ) • exists_kernel_vector_or_bounded_multiplier l))) = c • fun o => h o (eve_101 X.Ω x) := by
    have mem : k • lattice_pair_index_1 l ∈ X.lattice := X.exponent _ (lattice_pair_index_mem l)
    have twisted_real_part_cosine_bound : chain_of_injective_reindexing (k • lattice_pair_index_1 l) = (k : ℝ) • exists_kernel_vector_or_bounded_multiplier l := by rw [reindex_nsmul_1, reindex_lattice_embedding]
    refine ⟨(E (x + (k : ℝ) • exists_kernel_vector_or_bounded_multiplier l))⁻¹ *
      (ex ((((((s + s) ^ 2 : ℕ) : ℝ) * sym ((k : ℝ) • exists_kernel_vector_or_bounded_multiplier l) x : ℝ) : ℂ)))⁻¹ * E x, funext fun o => ?_⟩
    have t := congrFun ((extended_function_family o).2 _ mem) x
    rw [twisted_real_part_cosine_bound, trdeg_of_independent_coordinate_polynomials] at t
    rw [Pi.smul_apply, smul_eq_mul, ← inv_mul_cancel_left₀ (E₀ (x + (k : ℝ) • exists_kernel_vector_or_bounded_multiplier l)) (h o _), ← value,
      ← inv_mul_cancel_left₀ (ex_ne_zero_2 _) (pro_100 o _), t, value]
    push_cast
    ring
  obtain ⟨K₀, hK₀, h_arg_12668⟩ := is_dependent_over_set.exists_compact_lattice_cover (n := Fin (dim A))
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ w ∈ Set.univ, ∃ y ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, (fun o => h o w) = c • fun o => h o y) ∧
        ∀ _ : Unit, ∃ c : ℂ, weierstrass_root_parameters 2 X.Ω w = c • weierstrass_root_parameters 2 X.Ω y := by
    refine ⟨R '' ((k : ℝ) • K₀), (hK₀.smul (k : ℝ)).image R.continuous, Set.subset_univ _, fun w _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective w
    obtain ⟨y, hy, l, hl⟩ := h_arg_12668 ((k : ℝ)⁻¹ • x)
    have hx : x = (k : ℝ) • y + (k : ℝ) • exists_kernel_vector_or_bounded_multiplier l := by rw [← smul_add, ← hl, smul_inv_smul₀ k₀]
    have h_loc_3002 : (k : ℝ) • exists_kernel_vector_or_bounded_multiplier l = exists_kernel_vector_or_bounded_multiplier ((k : ℤ) • l) := by ext i <;> simp [exists_kernel_vector_or_bounded_multiplier]
    refine ⟨R ((k : ℝ) • y), ⟨_, Set.smul_mem_smul_set hy, rfl⟩, fun _ => ?_, fun _ => ?_⟩
    · rw [hx, hR]
      exact split_permuted_configuration _ l
    · rw [hx, h_loc_3002, hR]
      exact ⟨_, by rw [normalized_complex_reduction_formula X.exi_130, X.exi_130.even_theta_lattice_translate even_two, X.exi_130.four_tuple_congr, smul_smul, smul_smul]⟩
  have conjugate_projection_add : AnalyticOnNhd ℂ (weierstrass_root_parameters 2 X.Ω) Set.univ := differentiable_period_family (Ω := fun _ => X.Ω) (z := fun z => z) isOpen_univ
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => X.exi_130) 2
  have exists_nonzero_block_orbit (w) : weierstrass_root_parameters 2 X.Ω w ≠ 0 := by
    obtain ⟨x, rfl⟩ := R.surjective w
    rw [hR, normalized_complex_reduction_formula X.exi_130]
    exact smul_ne_zero (inv_ne_zero (ex_ne_zero_2 _)) (X.exi_130.reduction_ne_zero_of_even even_two two_ne_zero x)
  have h_analytic_52 : AnalyticOnNhd ℂ (fun w o => h o w) Set.univ :=
    analytic_on_nhd_of_differentiable_on_1 isOpen_univ (differentiable_pi.2 hd).differentiableOn
  have coordinate_ne_of_ne_or_neg (w) : (fun o => h o w) ≠ 0 := fun h0 => (h_loc_21373 w).elim fun μ hμ => hμ (congrFun h0 (some μ))
  obtain ⟨S, hS⟩ := AnalyticFamilyOnDomain.uniform_bound_of_compact_cover (K := Unit) (J := Unit) (g := fun _ => weierstrass_root_parameters 2 X.Ω) (f := fun _ w o => h o w)
    ⟨isOpen_univ, isPreconnected_univ, fun _ => conjugate_projection_add, fun w _ _ => exists_nonzero_block_orbit w,
      cp.imp fun C k => ⟨k.1, k.2.1, fun w hw => (k.2.2 w hw).imp fun y hy => ⟨hy.1, hy.2.2⟩⟩,
      fun w _ t k => (k ()).elim fun c hc => X.exi_130.translation_eq_zero_of_root_scaling hc⟩ (fun _ => h_analytic_52) (fun w _ _ => coordinate_ne_of_ne_or_neg w) cp
  obtain ⟨d, Q, rel⟩ := is_fractional_ideal.exists_integral_polynomial_relation (x := fun w o => h o w)
    (fun o => analytic_on_nhd_of_differentiable_on_1 isOpen_univ (hd o).differentiableOn) hS h_loc_21373
  have F₀ := is_fractional_ideal.homogeneous_vanishing_extension (F := h none) (M := fun w μ => h (some μ) w) (hd none)
    (differentiable_pi.2 fun μ => hd (some μ)) transfer rel
  funext x
  rw [show F x = pro_100 none x from rfl, value, congrFun F₀, Pi.zero_apply, mul_zero, Pi.zero_apply]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
