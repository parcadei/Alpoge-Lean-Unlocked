import P.WittFiltrationFinsetProd_M37784
import P.ExistsActionExtension_M81736
import P.ThetaMatrixRelationRefl_M14342
import P.HeightMulLe_M76866
import P.ThetaBoundSq_M42647
import P.ApproximateTranslationWeightBound_M48846
import P.PolynomialRelationOfIndependentSubfami_M74715

namespace NumberFieldEmbeddings_1

open IdealMatrices int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap NumberField Height

theorem exists_bounded_orbit_generator {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ} (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, ArithmeticComplexityBounds (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := ind_102.IntegralExtension_3.prime_ideal_of_principal_kernel hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl, (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((w_arith.GoodReduction_1.height_le_log_of_integral_1 int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_, fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem exists_lift_complex_automorphism (e : Alg_100 →+* ℂ) (σ : RingAut ℂ) : ∃ γ : RingAut Alg_100, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ Alg_100 := IsAlgClosure.normal ℚ Alg_100
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal Alg_100).toRingEquiv, τ.restrictNormal_commutes Alg_100⟩

variable {K : Equ_100} {A : Eff_100.Abe_100 K} {e : Alg_100 →+* ℂ} {g k N M : ℕ}

theorem Com_100.product_geodesic_apply (F : Com_100 A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : Eff_100.TranslatedThresholdFamily A, N • P = 0 ∧ Eff_100.WittCoordinateLift.map A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.exp_parameter_spec.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_, (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.exponent_comparison 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : polynomial_map_family_condition g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem Com_100.uniformization_chart_degree_bound [NumberField K] (F : Com_100 A e g) {X : SeparatingFormFamily g k _ _}
    (c : F.Isc_100 X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : Eff_100.Pad_200 K) (E : Eff_100.TaggedMatrixPreservation w), n < E.p → Eff_100.iterated_derivative_bound A w) :
    ∃ (L : Equ_100) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (towerConst_1 D * (n * n.factorial + n + 1)) ∧ ∀ σ : Eff_100.bou_100 (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector (commuting_span_involution_bound A) N₀
  obtain ⟨L, _, -, deg, fix⟩ := torsion_action_of_finite_stabilizer (DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily (commuting_span_involution_bound A))) fin
    ((is_dependent_over_set.encard_ge_of_short_vector _ (commuting_span_involution_bound A) _ N₀).2.le.trans (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (indexed_polynomial_row.exists_finite_fixing_set_of_finite fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := approximate_translation_weight_bound K n
  refine ⟨L, ‹_›, deg, nat_abs_le_pow_of_log_bound hK size (log_discriminant_tower_le deg S fun w hw hf γ i => (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.product_geodesic_apply N₀ hy
  obtain ⟨γ, hγ⟩ := exists_lift_complex_automorphism e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : Eff_100.compatible_group_actions K) • P = P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine Eff_100.WittCoordinateLift.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (Eff_100.specMap_1 e) P.derivation_compatibility_of_realizations) =
    CategoryTheory.CategoryStruct.comp (Eff_100.specMap_1 e)
      (CategoryTheory.CategoryStruct.comp (Eff_100.specMap_1 (γ : Alg_100 →+* Alg_100)) P.derivation_compatibility_of_realizations)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : Alg_100 →+* Alg_100) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem SeparatingFormFamily.exists_theta_coefficient_phase {C : Type} [AddCommGroup C] {Γ} (X : SeparatingFormFamily g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.base_estimate_of_norm_transform b x = 0 ∨ ∃ (n : ℤ) (r : FiniteRelationWitnesses (Fin g) M), X.base_estimate_of_norm_transform b x = ex (1 / M ^ 2) ^ n * theta_coefficient M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = torsion_card_le_degree_pow M l := by
    rw [torsion_card_le_degree_pow, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold SeparatingFormFamily.base_estimate_of_norm_transform
  split_ifs
  · exact .inr (generic_point_eq_orbit_eval X.exi_130 _ b ▸ normalized_generic_point_eq_exp X.exi_130 M₀ d l b)
  · exact .inl rfl

theorem SeparatingFormFamily.exists_theta_preimage_of_torsion {C : Type} [AddCommGroup C] {Γ} (X : SeparatingFormFamily g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : AlgebraicPeriodData g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (theta_coefficient M X.Ω b₀)⁻¹ * X.base_estimate_of_norm_transform a x = z.i y ∧ logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := z.torsion_subgroup_reduction
  rw [eq] at hκ
  rcases X.exists_theta_coefficient_phase M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← ex_int_mul,
      AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) 1 (by push_cast; field_simp; ring), AdjointGeneratingTriple.ex_zero_2])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ infinite_place_bounds_1, mul_left_comm, inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (mul_height_div_le _ _ _)

theorem SeparatingFormFamily.is_algebraic_of_torsion {C : Type} [AddCommGroup C] {Γ} (X : SeparatingFormFamily g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {c ε θ} (dyadic_quadratic_valuation_bound : PadicComplexRealization e X.Ω c ε θ) {b₀} (n₀ : theta_coefficient M X.Ω b₀ ≠ 0) (a) {m : ℕ} (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((theta_coefficient M X.Ω b₀)⁻¹ • X.base_estimate_of_norm_transform a) x) := by
  have alg (y : Alg_100) : IsAlgebraic ℚ (e y) := ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have exists_rational_intertwiner_of_weight_vanishing (j : ℕ) (r : FiniteRelationWitnesses (Fin g) j) : theta_coefficient j X.Ω r = c * e (θ (exists_coordinate_slice_degree_lt_three r)) :=
    .trans (congrArg (EvenAutomorphicFunctionConditions X.Ω) (by ext <;> simp [field_range_le_of_ratios_generate, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three])) (dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing (exists_coordinate_slice_degree_lt_three r))
  have root (j : ℕ) : ex (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) := ((dyadic_quadratic_valuation_bound.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.exists_theta_coefficient_phase (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [exists_rational_intertwiner_of_weight_vanishing] at n₀
  rw [v, exists_rational_intertwiner_of_weight_vanishing M, exists_rational_intertwiner_of_weight_vanishing (M * m), root, mul_left_comm, inv_mul_eq_div, mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

theorem computable_ring_condition {β : ℕ → ℕ} (hβ : Computable β) (h : arithmetic_matrix_condition_15 β) : computable_algebraic_torsion_value_bound β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := log_height_le_of_orbit_approximation
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * β n)).factorial * β n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (towerConst_1 D * (n * n.factorial + n + 1)) + (number_field_degree_bound (β n + t) + 3 ^
        (towerConst_1 (number_field_degree_bound (β n + t)) * (n * n.factorial + n + 1))) + (H n t + (β n + β n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * β x.1)).factorial * β x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable number_field_degree_bound := by
      unfold number_field_degree_bound
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (towerConst_1 x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := computable_tower_constant
      generalize towerConst_1 = τ at this ⊢
      fun_prop
    exact ⟨_, val_166.add (val_166.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (val_166.add (hβ.comp .fst) .snd)))))
      (val_166.add hH (by fun_prop : Computable fun x : ℕ × ℕ => β x.1 + β x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb hg hK good k M X M₀ transform_compatible d c => ?_⟩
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
  have low := h n t K A _ _ _ _ hb hg hK good F.exp_parameter_spec X.Ω ⟨X.exi_130, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := approximate_translation_weight_bound K n
  obtain ⟨e', ε, _, _, Y, ρ, definable_vector_combination, eq', -, r⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := F.exp) rfl
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩ X.exi_130 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, scaled_ball_mean_le_integral⟩ := frobenius_lift_bound (n := β n + t) (le_add_right hb) (le_add_right hg) M₀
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

end NumberFieldEmbeddings_1
