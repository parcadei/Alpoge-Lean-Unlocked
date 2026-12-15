import P.MemGeneratedSubmodule_M89282
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.G
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def exists_indicator_witnesses {G : Type} [Group G] (σ σ' : G →* GermExpressionBound g) (A : Set G) (y : HomogeneousDerivationPolynomial g ℤ) : Set (HomogeneousDerivationPolynomial g ℤ) :=
  (fun γ => germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹) '' (Submonoid.closure A : Set G)
theorem indicator_witness_conjugation {G : Type} [Group G] {σ σ' : G →* GermExpressionBound g} {A : Set G} {y : HomogeneousDerivationPolynomial g ℤ} {γ : G}
    (h : γ ∈ Submonoid.closure A) : ∀ z ∈ exists_indicator_witnesses σ σ' A y, germ_derivation_polynomial (σ γ) * z * germ_derivation_polynomial (σ' γ)⁻¹ ∈ exists_indicator_witnesses σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, germ_map_mul, mul_assoc]
theorem mem_indicator_witnesses {G : Type} [Group G] {σ σ' : G →* GermExpressionBound g} {A : Set G} {y : HomogeneousDerivationPolynomial g ℤ} : y ∈ exists_indicator_witnesses σ σ' A y :=
  ⟨1, one_mem _, by simp [germ_derivation_polynomial_one]⟩
theorem translated_subobject_le {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)

theorem commute_or_bounded_common_multiple (frobenius_semilinear_generation : polynomial_relation_condition_16) (cg : finite_variable_polynomial_degree_condition) (g : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* GermExpressionBound g) (A : Set G)
    (y : HomogeneousDerivationPolynomial g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → has_normalized_inverse_data B y → HomogeneousMonomialCircuit σ A B → HomogeneousMonomialCircuit σ' A B → lie_subspace_compatible 𝔥 τ → HomogeneousMetricData 𝔥 N v →
    (N : ℝ) ≤ B → Stab (DomainScaleBound (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ)) (exists_indicator_witnesses σ σ' A y) → (∀ z ∈ real_span_of_lattice (exists_indicator_witnesses σ σ' A y), z * etale_solution_span_pow v = etale_solution_span_pow v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ exists_indicator_witnesses σ σ' A y, Isr_100 l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, frobenius_semilinear_generation⟩ := frobenius_semilinear_generation g
  obtain ⟨c₂, cg⟩ := cg g
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := frobenius_semilinear_generation G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => germ_derivation_polynomial (σ (w i)) * y * germ_derivation_polynomial (σ' (w i))⁻¹) ⊆ exists_indicator_witnesses σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : real_span_of_lattice (Set.range fun i => germ_derivation_polynomial (σ (w i)) * y * germ_derivation_polynomial (σ' (w i))⁻¹) = real_span_of_lattice (exists_indicator_witnesses σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (map_span_mem_of_generators LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (translated_subobject_le hB _)) (hN.trans (translated_subobject_le hB _))
    (fun i => normalized_inverse_mono (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

theorem period_action_eq_conjugation (γ : GermExpressionBound g) (x : upper_half_plane_relation g ℝ) : is_term_add (period_relation_action ℝ γ x) = etale_solution_span_pow (germ_derivation_polynomial γ) * is_term_add x * etale_solution_span_pow (germ_derivation_polynomial γ⁻¹) := by
  rw [germ_action_intertwines, mul_assoc, germ_mul_inverse_eq_one, mul_one]
theorem place_specialization_cast_real {x : upper_half_plane_relation g ℤ} (h : PlaceSpecialization x) : PlaceSpecialization (x.map (Int.cast : ℤ → ℝ)) := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix h
  have blo_104 : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [map_add, map_mul, map_mul, blo_104, map_zero] at h
  exact h
theorem conjugate_sub_one_identity {G : Type} [Group G] (σ : G →* GermExpressionBound g) (γ T : G) :
    germ_derivation_polynomial (σ γ) * is_term_add ((σ T).1 - 1) * germ_derivation_polynomial (σ γ)⁻¹ = is_term_add ((σ (γ * T * γ⁻¹)).1 - 1) := by
  rw [conjugate_term, mul_sub, sub_mul, mul_one, coe_mul_inv, map_mul, map_mul, map_inv]; rfl
theorem cast_complex_matrix_sub (γ : GermExpressionBound g) : (γ.1 - 1).map (Int.cast : ℤ → ℝ) = integral_matrix_over_ring ℝ γ - 1 := by
  have := map_sub (Int.castRingHom ℝ).mapMatrix γ.1 1
  rw [map_one] at this; exact this

theorem weighted_growth_inequality : prescribed_valuation_weights_of_polynomial_data := fun l1 _ frobenius_semilinear_generation matrix_submodule_bound_combined cg g => by
  obtain ⟨c, rr⟩ := commute_or_bounded_common_multiple frobenius_semilinear_generation cg g
  obtain ⟨_, -, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g
  refine ⟨c, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := exists_indicator_witnesses (ρ false) (ρ false) A (is_term_add ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (real_span_of_lattice Λ).comap (matrix_to_derivation_polynomial ℝ), period_relation_action ℝ (ρ false γ) x ∈ (real_span_of_lattice Λ).comap (matrix_to_derivation_polynomial ℝ) := fun γ x hx => by
    change is_term_add (_ : upper_half_plane_relation g ℝ) ∈ real_span_of_lattice Λ
    rw [period_action_eq_conjugation]; exact lattice_span_mul_mem (indicator_witness_conjugation (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (map_span_mem_of_generators _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, place_specialization_cast_real h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ => ⟨m, m1, dot_product_singleton_words, fun l hl => ad_cube_apply_eq_ad_apply l ?_⟩
  · obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := F.split false
    have m := mem_generated_submodule hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [conjugate_sub_one_identity, real_cast_term_sum, cast_complex_matrix_sub] at m ⊢
    have := determinant_product_equations_of_fintype _ hU s hs _ m
    have e := map_zeta_ratio_inv_action (γ * T * γ⁻¹)
    have e' := integral_matrix_inv_mul (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [domain_scale_eq_ad_sub, ← matrix_bracket_eq_commutator]
    change is_term_add (_ : upper_half_plane_relation g ℝ) ∈ real_span_of_lattice Λ at this
    convert this using 2
    unfold period_relation_action at e
    generalize integral_matrix_over_ring ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize integral_matrix_over_ring ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (matrix_submodule_bound_combined 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change is_term_add (_ : upper_half_plane_relation g ℝ) ∈ real_span_of_lattice Λ
    rw [← real_cast_term_sum]; exact mem_generated_submodule mem_indicator_witnesses
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := place_specialization_cast_real h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := trace_transpose_mul_pos_1 a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * finite_type_of_open_fiber_point (s false) * xᵀᵀ * 1 = 0 := by
        unfold PlaceSpecialization at k
        rw [transpose_transpose, finite_type_of_open_fiber_point]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * complex_of_rooted_direction_system (s false) * h2'
          - k * complex_of_rooted_direction_system (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [conjugate_sub_one_identity] using hl γ

def exists_field_of_contains_special_linear (l : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) : Subgroup (GermExpressionBound g) where
  carrier := {δ | Isr_100 l (germ_derivation_polynomial δ * v - v * germ_derivation_polynomial δ)}
  one_mem' := fun a b => by simp [germ_derivation_polynomial_one]
  mul_mem' {a b} ha hb := by
    change Isr_100 l _
    convert eventually_transform_add_1 (relative_derivation_mul_left (germ_derivation_polynomial a) hb) (relative_derivation_mul_right ha (germ_derivation_polynomial b)) using 1
    rw [germ_map_mul]; noncomm_ring
  inv_mem' {a} ha := by
    change Isr_100 l _
    convert relative_derivation_neg (relative_derivation_mul_right (relative_derivation_mul_left (germ_derivation_polynomial a⁻¹) ha) (germ_derivation_polynomial a⁻¹)) using 1
    linear_combination (norm := noncomm_ring) germ_polynomial_inv_mul a * v * germ_derivation_polynomial a⁻¹ - germ_derivation_polynomial a⁻¹ * v * germ_matrix_mul_inv a

section
variable {G : Type} [Group G] (ρ : Bool → G →* GermExpressionBound g) (A : Set G)
def exists_field_endomorphism_of_stable_prime : Set (GermExpressionBound g × GermExpressionBound g) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
def integral_transformation_set : Set (HomogeneousDerivationPolynomial g ℤ) := exists_indicator_witnesses (MonoidHom.fst (GermExpressionBound g) (GermExpressionBound g)) (MonoidHom.snd _ _) (exists_field_endomorphism_of_stable_prime ρ A) 1
variable {ρ A}
theorem conjugate_mem_matrix_span (gen : Submonoid.closure A = ⊤) (j : Bool) (γ : G) :
    ∀ y ∈ integral_transformation_set ρ A, germ_derivation_polynomial (ρ j γ) * y * germ_derivation_polynomial (ρ false γ)⁻¹ ∈ integral_transformation_set ρ A := by
  have : Submonoid.closure A ≤ (Submonoid.closure (exists_field_endomorphism_of_stable_prime ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  have h : (ρ j γ, ρ false γ) ∈ Submonoid.closure (exists_field_endomorphism_of_stable_prime ρ A) := this (gen ▸ Submonoid.mem_top γ)
  have := indicator_witness_conjugation (σ := MonoidHom.fst (GermExpressionBound g) (GermExpressionBound g)) (σ' := MonoidHom.snd _ _) (y := 1) h
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at this
  exact this
theorem matrix_submodule_induction {P : HomogeneousDerivationPolynomial g ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ integral_transformation_set ρ A, P y → P (germ_derivation_polynomial (ρ j a) * y * germ_derivation_polynomial (ρ false a)⁻¹)) : ∀ y ∈ integral_transformation_set ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa only [map_one, inv_one, germ_derivation_polynomial_one, mul_one] using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, germ_map_mul,
      mul_assoc] at this ⊢
    exact this
theorem commutator_is_relative_derivation_1 {l : ℕ} {v v' : HomogeneousDerivationPolynomial g ℤ}
    (hl : ∀ γ, Isr_100 l (germ_derivation_polynomial (ρ true γ * (ρ false γ)⁻¹) * v - v' * germ_derivation_polynomial (ρ true γ * (ρ false γ)⁻¹))) :
    ∀ y ∈ integral_transformation_set ρ A, Isr_100 l (y * v - v * y) := by
  have h1 := hl 1
  simp only [map_one, inv_one, mul_one, germ_derivation_polynomial_one, one_mul] at h1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ exists_field_of_contains_special_linear l v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · have := homogeneous_derivative_sub_smul (hl γ) (relative_derivation_mul_right h1 (germ_derivation_polynomial (ρ true γ * (ρ false γ)⁻¹)))
      rw [sub_mul, sub_sub, add_sub_cancel] at this
      exact this
  have k := matrix_submodule_induction (ρ := ρ) (A := A) (P := fun y => ∃ δ, y = germ_derivation_polynomial δ ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ exists_field_of_contains_special_linear l v)
    ⟨1, germ_derivation_polynomial_one.symm, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, by rw [germ_map_mul, germ_map_mul], fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rw [map_one, inv_one, mul_one, one_mul] at this
  exact this
end

theorem intertwine_and_conjugate_hom : finite_variable_polynomial_coefficient_condition := fun l1 _ frobenius_semilinear_generation matrix_submodule_bound_combined cg trace_mul_nilpotent_eq_zero g => by
  obtain ⟨c, rr⟩ := commute_or_bounded_common_multiple frobenius_semilinear_generation cg g
  obtain ⟨_, -, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g
  refine ⟨c, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := conjugate_mem_matrix_span (ρ := ρ) gen
  have exists_subst_hom_preserving_constant : Stab (DomainScaleBound (complex_of_rooted_direction_system b) (complex_of_rooted_direction_system b)) (integral_transformation_set ρ A) := map_span_mem_of_generators _ _ (matrix_submodule_induction
    (by rw [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((trace_mul_nilpotent_eq_zero g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have is_semisimple_ad_of_commuting : Stab (DomainScaleBound (complex_of_rooted_direction_system (s false)) (complex_of_rooted_direction_system (s false))) (integral_transformation_set ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (exists_subst_hom_preserving_constant y hy)
    rwa [domain_scale_sub_add, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : HomogeneousMonomialCircuit (MonoidHom.fst (GermExpressionBound g) (GermExpressionBound g)) (exists_field_endomorphism_of_stable_prime ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : HomogeneousMonomialCircuit (MonoidHom.snd (GermExpressionBound g) (GermExpressionBound g)) (exists_field_endomorphism_of_stable_prime ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (normalized_inverse_mono bounded_one (by linarith)) s1 s2 hn hp hN is_semisimple_ad_of_commuting).imp
    (fun h => ⟨complex_of_rooted_direction_system (s true) - complex_of_rooted_direction_system (s false), place_specialization_sub ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (period_eq_of_valuation_comparison l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ => ⟨m, m1, dot_product_singleton_words, fun l v' hl => ad_cube_apply_eq_ad_apply l (commutator_is_relative_derivation_1 hl)⟩
  · refine (matrix_submodule_bound_combined 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [period_action_eq_conjugation]
    refine lattice_span_mul_mem (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (mem_generated_submodule mem_indicator_witnesses)
    rwa [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, ← term_map_sub, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e

end SiegelGeometry.weighted_degree_sequence_condition.G
