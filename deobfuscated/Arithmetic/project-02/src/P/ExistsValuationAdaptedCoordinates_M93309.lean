import P.PowMulMemOfSpanMulLe_M44538

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

namespace ValuedFieldGeometry

theorem valuation_of_proportional_products {L : Type} [Field L] {O : ValuationSubring L} {k n₁ n₂ : ℕ} {A α : Fin n₁ → L} {B β : Fin n₂ → L}
    {γ γ' ν : L} (h0 : γ' ≠ 0) (e : O.valuation γ' = O.valuation γ) (hA : ∀ i, A i = γ ^ k * ν * α i)
    (hB : ∀ j, B j = ν * β j) (hα : (∀ i, α i ∈ O) ∧ ∃ i, O.valuation (α i) = 1)
    (hβ : (∀ j, β j ∈ O) ∧ ∃ j, O.valuation (β j) = 1) : max_valuation_eq_pow_mul_max_valuation O k A B γ' := by
  obtain ⟨m, i, hi⟩ := hα
  obtain ⟨m', j, hj⟩ := hβ
  refine ⟨h0, i, j, fun i' => ?_, fun j' => ?_, ?_⟩
  · rw [hA, hA, map_mul _ _ (α i), map_mul _ _ (α i'), hi]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m i')) _
  · rw [hB, hB, map_mul, map_mul, hj]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m' j')) _
  · rw [hA, hB, map_mul, map_mul, map_mul, map_pow, hi, hj, e, mul_assoc]

theorem is_unit_at_iff_valuation_eq_one {Y : Scheme.{0}} [IsIntegral Y] {z : Y} {O : ValuationSubring Y.functionField}
    (hO : O.toSubring = localRing_1 z) {f : Y.functionField} : is_unit_at z f ↔ O.valuation f = 1 := by
  have m : ∀ g, g ∈ localRing_1 z ↔ O.valuation g ≤ 1 := fun g => by rw [← hO, O.valuation_le_one_iff]; rfl
  rw [is_unit_at, m, m, map_inv₀]
  refine ⟨fun h => h.2.1.antisymm ((inv_le_one₀ ((Valuation.pos_iff _).2 h.1)).1 h.2.2), fun h => ⟨?_, h.le, ?_⟩⟩
  · rintro rfl
    simp at h
  · rw [h, inv_one]

variable {Φ : MarkedFamilyRationalFunctions} {K : Type} [Field K] [CharZero K] (φ : Φ.DifferentialMatrixModel K) {z : φ.C.X}
  {O : ValuationSubring φ.C.field} {d : Derivation K φ.C.field φ.C.field}

omit [CharZero K] in
theorem exists_algebraically_closed_lift (hO : O.toSubring = localRing_1 z) {f : Φ.K} (hf : f ∈ localRing_1 (φ.i z)) :
    ∃ f', has_rational_function_value φ.q f f' ∧ f' ∈ O ∧ (O.valuation f' = 1 ↔ is_unit_at (φ.i z) f) := by
  obtain ⟨f', h1, h2, h3, -⟩ := (bound_index.log_data φ.C.X Φ.X φ.i).2 z f hf
  exact ⟨f', h1, show f' ∈ O.toSubring from hO ▸ h2, (is_unit_at_iff_valuation_eq_one hO).symm.trans h3⟩

omit [CharZero K] in
theorem exists_normalized_rational_values (hO : O.toSubring = localRing_1 z) {n : ℕ} {s : Fin n → Φ.K} {u : Φ.K}
    (h : IntegralDifferentialBasis (φ.i z) s u) : ∃ α : Fin n → φ.C.field, (∀ i, has_rational_function_value φ.q (u * s i) (α i)) ∧ (∀ i, α i ∈ O) ∧
      ∃ i, O.valuation (α i) = 1 := by
  choose α h1 h2 h3 using fun i => exists_algebraically_closed_lift φ hO (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨α, h1, h2, i, (h3 i).2 hi⟩

def LocalSeparationBounds (d : Derivation K φ.C.field φ.C.field) (l : φ.C.field) : Prop := l ≠ 0 ∧
  (∀ f e f' e', Φ.ApproximateInvariantBounds (Φ.c (combine_projector_height_bounds φ.q)) f e → has_rational_function_value φ.q f f' → has_rational_function_value φ.q e e' → d f' = e' * l) ∧ ∀ z : φ.C.X, ∃ κ ≠ 0,
    has_rational_function_value φ.q (Φ.c (φ.i z) / Φ.c (combine_projector_height_bounds φ.q)) κ ∧ (∀ f ∈ localRing_1 z, ∃ e ∈ localRing_1 z, d f = e * (κ * l)) ∧
      ∃ f ∈ localRing_1 z, ∃ e, is_unit_at z e ∧ d f = e * (κ * l)

theorem exists_period_endomorphism (hd : d ≠ 0) : ∃ l, LocalSeparationBounds φ d l := by
  obtain ⟨ϑ, theta_pos_1⟩ := bound_index.intermediate_field_geometry _ K φ
  have key : ∀ f e : φ.C.field, D K φ.C.field f = e • ϑ → d f = e * d.liftKaehlerDifferential ϑ := fun f e h => by
    rw [← d.liftKaehlerDifferential_comp_D, h, map_smul, smul_eq_mul]
  refine ⟨d.liftKaehlerDifferential ϑ, fun analytic_at_of_local_condition => hd ?_, fun f e f' e' h1 h2 h3 => key _ _ (theta_pos_1.2 f e f' e' h1 h2 h3),
    fun z => ?_⟩
  · obtain ⟨-, e, he⟩ := bound_index.dedekind_domain_data_1 K φ.C
    obtain ⟨z, hz⟩ := e.surjective ⟨⊤, fun _ => trivial⟩
    obtain ⟨κ, -, -, h, -⟩ := bound_index.polynomial_lower_bound _ K φ ϑ theta_pos_1 z
    ext f
    obtain ⟨e', -, h'⟩ := h f (by rw [← (he z).1, hz]; trivial)
    rw [key _ _ h', analytic_at_of_local_condition, mul_zero, Derivation.zero_apply]
  · obtain ⟨κ, com_109, hκ, h, f, hf, e, he, h'⟩ := bound_index.polynomial_lower_bound _ K φ ϑ theta_pos_1 z
    refine ⟨κ, com_109, hκ, fun g hg => ?_, f, hf, e, he, by rw [key _ _ h', mul_assoc]⟩
    obtain ⟨e', m, h''⟩ := h g hg
    exact ⟨e', m, by rw [key _ _ h'', mul_assoc]⟩

omit [CharZero K] in
theorem exists_common_exceptional_integer (h : φ.i z ∉ Set.range Φ.z) : combine_projector_height_bounds φ.q ∉ Set.range Φ.z := fun m => by
  rw [(bound_index.log_data φ.C.X Φ.X φ.i).1] at m
  exact h (((genericPoint_specializes z).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range m)

omit [CharZero K] in
theorem exists_valuation_adapted_coordinates (x : φ.C.FieldValuedPoint) : φ.q ≫ Φ.π = spec (algebraMap K φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
  rw [Category.assoc, Category.assoc, φ.isPullback.w, ← Category.assoc, ← Category.assoc x.1, x.2, Category.id_comp,
    (bound_index.witt_field_condition K φ.C).1]

omit [CharZero K] in
theorem product_expansion_of_local_factors {l f₀ : φ.C.field} (hl : LocalSeparationBounds φ d l) (h₀ : has_rational_function_value φ.q (Φ.f (combine_projector_height_bounds φ.q)) f₀) (n₀ : f₀ ≠ 0)
    {u₀ u f g s r : Φ.K} {α β f' a b : φ.C.field} (hα : has_rational_function_value φ.q (u₀ * s) α)
    (hβ : has_rational_function_value φ.q (u₀ * Φ.log_abs_eq_neg_weight_mul_ord (combine_projector_height_bounds φ.q) ^ Φ.k * r) β) (hg : D (Base Φ.π) Φ.K f = g • Φ.θ) (hf : has_rational_function_value φ.q f f')
    (ha : has_rational_function_value φ.q (u * s) a) (hb : has_rational_function_value φ.q (u * g ^ Φ.k * r) b) : (l / f₀) ^ Φ.k * α * b = d f' ^ Φ.k * a * β := by
  obtain ⟨e, m, he⟩ := (bound_index.witt_homogeneity_condition _ (combine_projector_height_bounds φ.q)).2.2.2 f (pow_mul_mem_of_span_mul_le hf)
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := ex m
  obtain rfl : g = e * Φ.c (combine_projector_height_bounds φ.q) := smul_left_injective Φ.K Φ.ne (hg.symm.trans he)
  have n := ((lattice_condition_mul_vec_iff h₀).1 n₀).1
  have key := plane_interpolation_bound (mul hα hb) (mul (pow (mul lie_bracket_eq_zero_of_ne h₀) Φ.k) (mul ha hβ)) (by
    simp only [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord, mul_pow, div_pow]
    field_simp)
  rw [hl.2.1 f e f' e' he hf lie_bracket_eq_zero_of_ne, mul_assoc, key]
  simp only [mul_pow, div_pow]
  field_simp

omit [CharZero K] in
theorem size (hO : O.toSubring = localRing_1 z) {l f₀ κ a γ : φ.C.field} (h₀ : has_rational_function_value φ.q (Φ.f (combine_projector_height_bounds φ.q)) f₀)
    (n₀ : f₀ ≠ 0) (hκ : has_rational_function_value φ.q (Φ.c (φ.i z) / Φ.c (combine_projector_height_bounds φ.q)) κ) (com_109 : κ ≠ 0) (ha : has_rational_function_value φ.q (Φ.f (φ.i z)) a)
    (a0 : a ≠ 0) {u₀ : Φ.K} {α₀ : Fin Φ.ν → φ.C.field} {β₀ : Fin Φ.ν' → φ.C.field}
    (hα₀ : ∀ i, has_rational_function_value φ.q (u₀ * Φ.s i) (α₀ i)) {i₀ : Fin Φ.ν} (hi₀ : α₀ i₀ ≠ 0)
    (hβ₀ : ∀ j, has_rational_function_value φ.q (u₀ * Φ.log_abs_eq_neg_weight_mul_ord (combine_projector_height_bounds φ.q) ^ Φ.k * Φ.r j) (β₀ j)) (symmetric_shear_conjugation : γ ≠ 0)
    (hγ : O.valuation γ = O.valuation (κ * l / a)) : max_valuation_eq_pow_mul_max_valuation O Φ.k (fun i => (l / f₀) ^ Φ.k * α₀ i) β₀ γ := by
  obtain ⟨u, hs, hr⟩ := Φ.presentation (φ.i z)
  obtain ⟨α, hα, mα⟩ := exists_normalized_rational_values φ hO hs
  obtain ⟨β, hβ, generator_lattice_pairs⟩ := exists_normalized_rational_values φ hO hr
  have e₁ : ∀ i, α i * α₀ i₀ = α i₀ * α₀ i := fun i => plane_interpolation_bound (mul (hα i) (hα₀ i₀)) (mul (hα i₀) (hα₀ i)) (by ring)
  have n₁ := ((lattice_condition_mul_vec_iff h₀).1 n₀).1
  have n₂ := ((lattice_condition_mul_vec_iff ha).1 a0).1
  have n₃ := (bound_index.witt_homogeneity_condition Φ.toSchemeFamilyOverRationals (combine_projector_height_bounds φ.q)).1
  have e₂ : ∀ j, β j * α₀ i₀ * a ^ Φ.k = α i₀ * β₀ j * (κ * f₀) ^ Φ.k := fun j =>
    plane_interpolation_bound (mul (mul (hβ j) (hα₀ i₀)) (pow ha _)) (mul (mul (hα i₀) (hβ₀ j)) (pow (mul hκ h₀) _)) (by
      simp only [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord, mul_pow, div_pow]
      field_simp)
  have n₄ : α i₀ ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := mα.2
    have := e₁ i
    rw [e, zero_mul, mul_eq_zero, or_iff_left hi₀] at this
    simp [this] at hi
  refine valuation_of_proportional_products (ν := α₀ i₀ * a ^ Φ.k / (α i₀ * (κ * f₀) ^ Φ.k)) symmetric_shear_conjugation hγ (fun i => ?_) (fun j => ?_) mα generator_lattice_pairs
  · rw [eq_div_of_mul_eq hi₀ (e₁ i)]
    simp only [mul_pow, div_pow]
    field_simp
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n₄ (pow_ne_zero _ (mul_ne_zero com_109 n₀)))]
    linear_combination (e₂ j).symm

theorem exists_local_hypersurface_presentation (Φ : MarkedFamilyRationalFunctions) (y : Φ.X) : ∃ g : Φ.K, is_unit_at y (g / Φ.f y) ∧
    (is_unit_at y g ∨ ∃ e e', Φ.ApproximateInvariantBounds (Φ.c y) g (e * e') ∧ is_unit_at y e ∧ is_unit_at y e') := by
  have E := scheme_theoretic_result bound_index
  obtain ⟨ν, U, P, a, hU, h⟩ := scheme_local_property bound_index E (global_estimate_hypothesis_holds bound_index (polynomial_condition_of_valuation_extension bound_index) E)
    Φ.toEtaleMarkedSchemeFamily
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (show y ∈ ⨆ j, U j from hU ▸ trivial)
  obtain ⟨-, le, h1, h2⟩ := h j
  refine ⟨_, h1 y hj, h2.imp (fun h => h y hj) fun h => ⟨_, _, ?_, h y hj, (P j).unit y (le hj)⟩⟩
  have := (P j).slope (a j)
  rw [SchemeFamilyOverRationals.ApproximateInvariantBounds] at this ⊢
  rw [this, mul_assoc, div_mul_cancel₀ _ (bound_index.witt_homogeneity_condition Φ.toSchemeFamilyOverRationals y).1]

end ValuedFieldGeometry
open ValuedFieldGeometry

theorem valuation_bound_of_continuous_measure (_h : ContinuousMeasureHypotheses) : number_field_valuation_condition_198 := by
  intro Φ K _ _ φ x d hd hx
  obtain ⟨l, hl⟩ := exists_period_endomorphism φ hd
  obtain ⟨co, -, E⟩ := scheme_theoretic_result bound_index Φ.toEtaleMarkedSchemeFamily
  have gen := (bound_index.log_data φ.C.X Φ.X φ.i).1
  obtain ⟨f₀, h₀⟩ := ex (q := φ.q) (E _).1
  have n₀ := (lattice_condition_mul_vec_iff h₀).2 ((E _).2.2 (exists_common_exceptional_integer φ hx))
  obtain ⟨u₀, hs, hr⟩ := Φ.presentation (combine_projector_height_bounds φ.q)
  obtain ⟨α₀, hα₀, i₀, hi₀⟩ := valuation_comparison_of_linear_forms hs
  obtain ⟨β₀, hβ₀, j₀, degree_budget⟩ := valuation_comparison_of_linear_forms hr
  refine ⟨⟨φ.q, x.1 ≫ φ.i, fun i => (l / f₀) ^ Φ.k * α₀ i, β₀, exists_valuation_adapted_coordinates φ x, gen ▸ (bound_index.witt_number_field_valuation _ K φ).1 _, exists_common_exceptional_integer φ hx,
    Function.ne_iff.2 ⟨i₀, mul_ne_zero (pow_ne_zero _ (div_ne_zero hl.1 n₀)) hi₀⟩, Function.ne_iff.2 ⟨j₀, degree_budget⟩,
    fun u f g f' a b i j => product_expansion_of_local_factors φ hl h₀ n₀ (hα₀ i) (hβ₀ j)⟩, rfl, fun z O hO => ?_⟩
  have h_iff_61 : ∀ f, f ∈ localRing_1 z ↔ f ∈ O := fun f => by rw [← hO]; rfl
  obtain ⟨κ, com_109, hκ, h₁, f, hf, e, he, h₂⟩ := hl.2.2 z
  obtain ⟨a, ha, map_tensor_action_1, transform_germ_index⟩ := exists_algebraically_closed_lift φ hO (E (φ.i z)).1
  have sp : combine_projector_height_bounds φ.q ⤳ φ.i z := gen ▸ (genericPoint_specializes z).map φ.i.continuous
  have eventually_one_le_weighted_norm_sq : is_unit_at (combine_projector_height_bounds φ.q) (Φ.f (φ.i z) / Φ.f (combine_projector_height_bounds φ.q)) := ((co (φ.i z)).filter_mono sp).self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul ((lattice_condition_mul_vec_iff (mul ha (exi_104 h₀ n₀))).2 (div_eq_mul_inv (G := Φ.K) _ _ ▸ eventually_one_le_weighted_norm_sq))
  obtain ⟨g, hg, hg'⟩ := exists_local_hypersurface_presentation Φ (φ.i z)
  obtain ⟨w, hw, monodromy_sup, distinguished_exponent_value⟩ := exists_algebraically_closed_lift φ hO hg.2.1
  have tez_100 := distinguished_exponent_value.2 hg
  have wei_121 : w ≠ 0 := fun e => by simp [e] at tez_100
  have eg : g / Φ.f (φ.i z) * Φ.f (φ.i z) = g := div_mul_cancel₀ _ ((lattice_condition_mul_vec_iff ha).1 a0).1
  have eq_of_power_products_eq : has_rational_function_value φ.q g (w * a) := eg ▸ mul hw ha
  have weight_add : O.valuation (w * a) = O.valuation a := by rw [map_mul, tez_100, one_mul]
  refine ⟨κ * l, w * a, mul_mem monodromy_sup map_tensor_action_1, size φ hO h₀ n₀ hκ com_109 ha a0 hα₀ hi₀ hβ₀
    (div_ne_zero (mul_ne_zero com_109 hl.1) (mul_ne_zero wei_121 a0)) (by rw [map_div₀, map_div₀, weight_add]), fun f hf => ?_,
    ⟨f, (h_iff_61 f).1 hf, by rw [h₂, map_mul, (is_unit_at_iff_valuation_eq_one hO).1 he, one_mul]⟩, fun lt => ?_, ?_⟩
  · obtain ⟨e, m, h⟩ := h₁ f ((h_iff_61 f).2 hf)
    rw [h, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((h_iff_61 e).1 m))
  · rcases hg' with u | ⟨e₁, e₂, s, u₁, finite_index_system_data⟩
    · obtain ⟨g', v, -, invariant_form_functional⟩ := exists_algebraically_closed_lift φ hO u.2.1
      exact absurd (plane_interpolation_bound eq_of_power_products_eq v rfl ▸ invariant_form_functional.2 u) lt.ne
    · obtain ⟨ε₁, v₁, -, x₁⟩ := exists_algebraically_closed_lift φ hO u₁.2.1
      obtain ⟨ε₂, v₂, -, x₂⟩ := exists_algebraically_closed_lift φ hO finite_index_system_data.2.1
      rw [hl.2.1 g _ _ _ ?_ eq_of_power_products_eq (mul (mul v₁ v₂) hκ), mul_assoc, map_mul, map_mul, x₁.2 u₁, x₂.2 finite_index_system_data, one_mul, one_mul]
      rw [SchemeFamilyOverRationals.ApproximateInvariantBounds] at s ⊢
      rw [s, mul_assoc (e₁ * e₂), div_mul_cancel₀ _ (bound_index.witt_homogeneity_condition Φ.toSchemeFamilyOverRationals _).1]
  · rw [weight_add, ((O.valuation_le_one_iff _).2 map_tensor_action_1).lt_iff_ne, Ne, transform_germ_index, (E _).2, not_not]

end w_arith.UniformTestBounds.separates_subsets
