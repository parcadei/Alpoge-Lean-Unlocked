import P.TrdegOfIndependentCoordinatePolynomial_M65852

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Ab
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.H
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat matrix_mul_action_eq_comp_apply one_matrix_action derivation_residue_set_mono_1)
open finite_scale_index.fib_100 (transcendental_div_of_algebraic_independent)
open finite_scale_index.fib_100.bounded_integral_flat_relation (mem_centralizer_bot_iff adjoint_int_cast)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono bounded_one)
variable {D : IsHypersurfacePresentation} {G : Type} [Group G] {ρ : Bool → G →* D.norm_kronecker_eq_mul 3} {𝒯 : Set (Bool → complex_coordinate_condition D.n ℝ)} {A : Set G}

def normalized_coordinate_ratio (R : Type) [CommRing R] : D.norm_kronecker_eq_mul 3 →* transform_compatible D.n R :=
  (Int.castRingHom R).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp (D.norm_kronecker_eq_mul 3).subtype)
def exists_field_of_contains_special_linear {R : Type} [CommRing R] (v : transform_compatible D.n R) : Subgroup (D.norm_kronecker_eq_mul 3) where
  carrier := {δ | Commute (normalized_coordinate_ratio R δ) v}
  one_mem' := by change Commute _ _; rw [map_one]; exact Commute.one_left v
  mul_mem' a b := by change Commute _ _; rw [map_mul]; exact Commute.mul_left a b
  inv_mem' {a} h := Commute.units_inv_left (u := (normalized_coordinate_ratio R).toHomUnits a) h
theorem res_100 (γ : D.norm_kronecker_eq_mul 3) : etale_solution_span_pow γ⁻¹.1.1 * etale_solution_span_pow γ.1.1 = 1 := (lift_mul_inv_and_inv_mul γ.1).2
theorem m768693 (γ : D.norm_kronecker_eq_mul 3) : etale_solution_span_pow γ.1.1 * etale_solution_span_pow γ⁻¹.1.1 = 1 := (lift_mul_inv_and_inv_mul γ.1).1
theorem inverse_arithmetic_action_apply (γ : D.norm_kronecker_eq_mul 3) (x : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 γ.1 (arithmeticAction_1 γ⁻¹.1 x) = x :=
  (matrix_mul_action_eq_comp_apply _ _ _).symm.trans ((congrArg (arithmeticAction_1 · x) (mul_inv_cancel γ.1)).trans (one_matrix_action x))
theorem ad_int_cast_real_1 (a : complex_coordinate_condition D.n ℤ) : etale_solution_span_pow (ad D.L ℤ a) = ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) := by
  rw [ad_rat_cast_2, adjoint_int_cast]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem translated_subobject_le {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)
section
variable (lv : F.CanonicalHeights_1)
include lv
theorem algebraic_adjoin_of_dimension_gap (γ : D.norm_kronecker_eq_mul 3) : real_matrix_condition D.L D.y₀ γ.1 := (((lv D 3).1 _).1 γ.2).1
theorem adjoint_action_conjugation (γ : D.norm_kronecker_eq_mul 3) (x : complex_coordinate_condition D.n ℝ) : ad D.L ℝ (arithmeticAction_1 γ.1 x) = etale_solution_span_pow γ.1.1 * ad D.L ℝ x * etale_solution_span_pow γ⁻¹.1.1 := congruent_lift_transformation (algebraic_adjoin_of_dimension_gap lv γ) x
theorem domain_scale_bound_transform (γ δ : D.norm_kronecker_eq_mul 3) (a b : complex_coordinate_condition D.n ℝ) (y : transform_compatible D.n ℤ) :
    etale_solution_span_pow γ.1.1 * DomainScaleBound (arithmeticAction_1 γ⁻¹.1 a) (arithmeticAction_1 δ⁻¹.1 b) (etale_solution_span_pow y) * etale_solution_span_pow δ⁻¹.1.1 = DomainScaleBound a b (etale_solution_span_pow (γ.1.1 * y * δ⁻¹.1.1)) := by
  rw [domain_scale_eq_ad_sub, domain_scale_eq_ad_sub, adjoint_action_conjugation lv, adjoint_action_conjugation lv, inv_inv, inv_inv, homogeneous_eval_mul, homogeneous_eval_mul]
  linear_combination (norm := noncomm_ring) m768693 γ * ad D.L ℝ a * etale_solution_span_pow γ.1.1 * etale_solution_span_pow y * etale_solution_span_pow δ⁻¹.1.1 -
    etale_solution_span_pow γ.1.1 * etale_solution_span_pow y * etale_solution_span_pow δ⁻¹.1.1 * ad D.L ℝ b * m768693 δ
theorem conjugate_mem_real_lattice_span (F : Inv_100 ρ 𝒯) {i j Λ} (h : PositiveTraceInvolution (ρ j) (ρ i) Λ) {τ} (m : τ ∈ 𝒯) {y} (hy : y ∈ Λ) (e : DomainScaleBound (τ j) (τ i) (etale_solution_span_pow y) ∈ real_span_of_lattice Λ)
    (γ : G) : DomainScaleBound (τ j) (τ i) (etale_solution_span_pow ((ρ j γ).1.1 * y * (ρ i γ)⁻¹.1.1)) ∈ real_span_of_lattice Λ := by
  have k := add_mem (F.key i j Λ h _ ((F.mem τ m).2 γ⁻¹) τ m _ (mem_generated_submodule hy)) e
  rw [domain_scale_sub_add, map_inv, map_inv] at k
  exact domain_scale_bound_transform lv (ρ j γ) (ρ i γ) _ _ y ▸ lattice_span_mul_mem (h γ) _ k
theorem ad_difference_mem_residue_set (F : Inv_100 ρ 𝒯) {W : RootCorootAxioms D.n} (h : ∀ γ, ∀ a ∈ W, inv_height_bound_iff_mul_mem (ρ false γ).1 *ᵥ a ∈ W) {t t'} (ht : t ∈ 𝒯) (ht' : t' ∈ 𝒯)
    {x} (m : x ∈ derivation_residue_set W) : ad D.L ℝ (t false - t' false) *ᵥ x ∈ derivation_residue_set W := by
  obtain ⟨k, z, finite_type_countable_fibre_relations, sp⟩ := local_approximation_bound.exists_residue_spanning_family W
  have i : PositiveTraceInvolution (ρ false) (ρ false) (ad D.L ℤ '' {a | prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ W}) := by
    rintro γ _ ⟨a, q, rfl⟩
    exact ⟨(ρ false γ).1.1 *ᵥ a, show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ ∈ W by rw [int_mul_vec_cast_rat]; exact h γ _ q, congruent_lift_transformation (R := ℤ) (algebraic_adjoin_of_dimension_gap lv _) a⟩
  obtain ⟨u, hu, e⟩ := map_span_mem_of_generators LinearMap.id ((derivation_residue_set W).map (matrix_to_derivation_polynomial D.L ℝ))
    (by rintro _ ⟨a, q, rfl⟩; exact ⟨_, rational_cast_mem_real_span q, (ad_int_cast_real_1 a).symm⟩) _ (F.key false false _ i t ht t' ht' (matrix_to_derivation_polynomial D.L ℝ x)
      (Submodule.mem_comap.1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨z i, finite_type_countable_fibre_relations i, rfl⟩, ad_int_cast_real_1 _⟩) (sp m))))
  exact ad_injective_1 D.mem (e.trans (ad_mul_vec_eq_commutator _ x).symm) ▸ hu
end

def exists_indicator_witnesses (σ σ' : G →* D.norm_kronecker_eq_mul 3) (A : Set G) (y : transform_compatible D.n ℤ) : Set (transform_compatible D.n ℤ) :=
  (fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) '' (Submonoid.closure A : Set G)
theorem indicator_witness_conjugation {σ σ' : G →* D.norm_kronecker_eq_mul 3} {y : transform_compatible D.n ℤ} {γ : G} (h : γ ∈ Submonoid.closure A) :
    ∀ z ∈ exists_indicator_witnesses σ σ' A y, (σ γ).1.1 * z * (σ' γ)⁻¹.1.1 ∈ exists_indicator_witnesses σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, mul_assoc]
theorem mem_indicator_witnesses {σ σ' : G →* D.norm_kronecker_eq_mul 3} {y : transform_compatible D.n ℤ} : y ∈ exists_indicator_witnesses σ σ' A y := ⟨1, one_mem _, by simp⟩
theorem is_transcendence_basis_sum_elim {n c : ℕ} {w : Fin n → G} {o : G → transform_compatible D.n ℤ} (hw : ∀ i, GeneratedSublattice A c (w i))
    (sp : ∀ γ ∈ Submonoid.closure A, etale_solution_span_pow (o γ) ∈ real_span_of_lattice (Set.range (o ∘ w))) :
    Set.range (o ∘ w) ⊆ o '' Submonoid.closure A ∧ real_span_of_lattice (Set.range (o ∘ w)) = real_span_of_lattice (o '' Submonoid.closure A) :=
  have sub : Set.range (o ∘ w) ⊆ o '' Submonoid.closure A := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  ⟨sub, le_antisymm (Submodule.span_mono (Set.image_mono sub))
    (map_span_mem_of_generators LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))⟩
theorem homogeneous_metric_of_circuit (frobenius_semilinear_generation : polynomial_relation_condition_16) (cg : finite_variable_polynomial_degree_condition) (D : IsHypersurfacePresentation) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.norm_kronecker_eq_mul 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → has_normalized_inverse_data B y → HomogeneousMonomialCircuit σ A B → HomogeneousMonomialCircuit σ' A B → D.lie_subspace_compatible U τ → D.HomogeneousMetricData U N v → (N : ℝ) ≤ B → Stab (DomainScaleBound τ τ) (exists_indicator_witnesses σ σ' A y) →
      (∀ z ∈ real_span_of_lattice (exists_indicator_witnesses σ σ' A y), Commute z (etale_solution_span_pow v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ exists_indicator_witnesses σ σ' A y, Commute (pow_100 l z) (pow_100 l v)) → l ∣ m := by
  obtain ⟨c₁, frobenius_semilinear_generation⟩ := frobenius_semilinear_generation D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := frobenius_semilinear_generation G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := is_transcendence_basis_sum_elim hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (translated_subobject_le hB _))
    (hN.trans (translated_subobject_le hB _)) (fun i => normalized_inverse_mono (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

variable (ρ A) in
def exists_field_endomorphism_of_stable_prime : Set (D.norm_kronecker_eq_mul 3 × D.norm_kronecker_eq_mul 3) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
variable (ρ A) in
def integral_transformation_set : Set (transform_compatible D.n ℤ) := exists_indicator_witnesses (MonoidHom.fst _ _) (MonoidHom.snd _ _) (exists_field_endomorphism_of_stable_prime ρ A) 1
theorem conjugate_mem_matrix_span (gen : Submonoid.closure A = ⊤) (j : Bool) : PositiveTraceInvolution (ρ j) (ρ false) (integral_transformation_set ρ A) := fun γ =>
  have : Submonoid.closure A ≤ (Submonoid.closure (exists_field_endomorphism_of_stable_prime ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  indicator_witness_conjugation (σ := MonoidHom.fst _ _) (σ' := MonoidHom.snd _ _) (γ := (ρ j γ, ρ false γ)) (this (gen ▸ Submonoid.mem_top γ))
theorem matrix_submodule_induction {P : transform_compatible D.n ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ integral_transformation_set ρ A, P y → P ((ρ j a).1.1 * y * (ρ false a)⁻¹.1.1)) : ∀ y ∈ integral_transformation_set ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Subgroup.coe_mul,
      Units.val_mul, mul_assoc] at this ⊢
    exact this
theorem commutator_is_relative_derivation_1 {l : ℕ} {v v' : transform_compatible D.n (ZMod l)} (hl : ∀ γ, normalized_coordinate_ratio _ (ρ true γ * (ρ false γ)⁻¹) * v = v' * normalized_coordinate_ratio _ (ρ true γ * (ρ false γ)⁻¹)) :
    ∀ y ∈ integral_transformation_set ρ A, Commute (pow_100 l y) v := by
  obtain rfl : v = v' := by simpa only [map_one, inv_one, mul_one, one_mul] using hl 1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ exists_field_of_contains_special_linear v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · exact hl γ
  have k := matrix_submodule_induction (ρ := ρ) (A := A) (P := fun y => ∃ δ : D.norm_kronecker_eq_mul 3, y = δ.1.1 ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ exists_field_of_contains_special_linear v)
    ⟨1, rfl, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, rfl, fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rwa [map_one, inv_one, mul_one, one_mul] at this

theorem prime_condition_of_height_bounds : analytic_local_constraints_of_degree_bounds := fun lv eq un frobenius_semilinear_generation cg D => by
  obtain ⟨c, rr⟩ := homogeneous_metric_of_circuit frobenius_semilinear_generation cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun h_loc_730 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := conjugate_mem_matrix_span (ρ := ρ) gen
    have exists_subst_hom_preserving_constant : Stab (DomainScaleBound b b) (integral_transformation_set ρ A) := map_span_mem_of_generators _ _ (matrix_submodule_induction
      (by rw [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => conjugate_mem_real_lattice_span lv F (st j) hb hy ih a)
    refine (rr _ _ _ (exists_field_endomorphism_of_stable_prime ρ A) 1 B U _ N v hB (normalized_inverse_mono bounded_one (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_loc_730 a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => domain_scale_sub_add _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (exists_subst_hom_preserving_constant y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, ad_mul_vec_self_1, sub_zero] at k)).symm⟩) fun ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ => ⟨m, m1, dot_product_singleton_words, fun l v' hl => ad_cube_apply_eq_ad_apply l (commutator_is_relative_derivation_1 hl)⟩
    rw [adjoint_action_conjugation lv]
    refine lattice_span_mul_mem (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (mem_generated_submodule mem_indicator_witnesses)
    rwa [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, ← ad_sub_1, sub_sub_sub_cancel_right] at this
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : PositiveTraceInvolution (ρ false) (ρ false) (exists_indicator_witnesses (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => indicator_witness_conjugation (top γ)
    have exists_alg_equiv_of_fixed_values : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have is_semisimple_ad_of_commuting : Stab (DomainScaleBound (s false) (s false)) (exists_indicator_witnesses (ρ false) (ρ false) A (ρ false T).1.1) := map_span_mem_of_generators _ _ fun z hz => by
      obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := F.split
      rw [← domain_scale_sub_add _ _ Z Z]
      refine add_mem (determinant_product_equations_of_fintype _ st s hs _ (mem_generated_submodule hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := adjoint_action_conjugation lv (ρ false (γ * T * γ⁻¹)) Z
      rw [map_zeta_ratio_inv_action] at this
      simp only [exists_alg_equiv_of_fixed_values]
      rw [domain_scale_eq_ad_sub, congrArg (· * etale_solution_span_pow _) this, mul_assoc, res_100, mul_one, sub_self]
      exact zero_mem _
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN is_semisimple_ad_of_commuting).imp (fun h => ⟨s false - arithmeticAction_1 (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ => ⟨m, m1, dot_product_singleton_words, fun l hl => ad_cube_apply_eq_ad_apply l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ exists_field_of_contains_special_linear (etale_solution_span_pow v) := h _ (mem_generated_submodule ⟨γ, top γ, rfl⟩)
      have m' : Commute (etale_solution_span_pow ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (etale_solution_span_pow v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (lattice_span_mul_mem (st γ) _ (is_semisimple_ad_of_commuting _ (mem_generated_submodule mem_indicator_witnesses)))).mul_left m'
      rw [homogeneous_eval_mul, homogeneous_eval_mul, domain_scale_eq_ad_sub, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (etale_solution_span_pow (ρ false γ).1.1), res_100, mul_one,
        mul_assoc (etale_solution_span_pow (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), m768693, mul_one, ← adjoint_action_conjugation lv, ← ad_sub_1, ← adjoint_action_conjugation lv] at this
      exact this
    · rw [mulVec_sub, ad_mul_vec_self_1, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (local_approximation_bound.aeval_mem_valuation_subring_2 (algebraic_adjoin_of_dimension_gap lv _) hn.1)).1 k
      have exists_uniform_valuation_bound_of_is_algebraic : ∀ k : ℕ, s false = arithmeticAction_1 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (one_matrix_action _).symm
        | succ k ih => rw [pow_succ, matrix_mul_action_eq_comp_apply, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (exists_uniform_valuation_bound_of_is_algebraic k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [exists_alg_equiv_of_fixed_values] using hl γ

variable {U V W : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ}
theorem mem_derivation_residue_iff_ad_stable : x ∈ derivation_residue_set (transcendental_div_of_algebraic_independent D U U) ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field a ∈ derivation_residue_set U :=
  ⟨fun h a m => mem_real_span_of_rational_duals.2 fun φ => by rw [linear_map_ad_mul_vec, ad_mul_vec_eq_neg_swap]; exact neg_mem (mem_centralizer_bot_iff.1 (mem_real_span_of_rational_duals.1 h φ) a m),
    fun h => mem_real_span_of_rational_duals.2 fun φ => mem_centralizer_bot_iff.2 fun a m => by rw [ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec]; exact neg_mem (mem_real_span_of_rational_duals.1 (h a m) φ)⟩
theorem self_product_subspace : D.Sub (transcendental_div_of_algebraic_independent D U U) := fun u p u' p' => mem_centralizer_bot_iff.2 fun c k => by
  rw [exists_section_derivative_matrix, ad_mul_vec_eq_neg_swap u]
  exact add_mem (mem_centralizer_bot_iff.1 p' _ (mem_centralizer_bot_iff.1 p c k)) (neg_mem (mem_centralizer_bot_iff.1 p _ (mem_centralizer_bot_iff.1 p' c k)))
theorem ad_mem_of_subspace_descent (pf : D.aev_100 V = V) (le : V ≤ W) {z} (h : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ transcendental_div_of_algebraic_independent D W W) : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ W :=
  fun _ m => (Submodule.span_le (p := W.comap (ad D.L ℚ z).mulVecLin)).2 (by
    rintro _ ⟨b, p, c, q, rfl⟩
    change ad D.L ℚ z *ᵥ ad D.L ℚ b *ᵥ c ∈ W
    rw [exists_section_derivative_matrix, ad_mul_vec_eq_neg_swap (ad D.L ℚ z *ᵥ b)]
    exact add_mem (neg_mem (mem_centralizer_bot_iff.1 (h b p) c (le q))) (mem_centralizer_bot_iff.1 (h c q) b (le p))) (pf.ge m)
theorem paired_bounds_of_parity_reduction (a : D.SmallRangeSequence U y) (b : ∀ u ∈ U, ∀ u' ∈ U, ad D.L ℚ u *ᵥ u' ∈ W) : derivation_residue_set (transcendental_div_of_algebraic_independent D U U) ⊓ D.pp y ≤ derivation_residue_set W := fun x m => by
  rw [← neg_mem_iff, ← ad_sq_eq_neg a.1 m.2, ad_mul_vec_eq_neg_swap y x]
  exact ad_mem_of_rational_generators (fun u p u' q => rational_cast_mem_real_span (b u p u' q)) y a.2.2 _ (neg_mem (ad_mem_of_mem_derivation_residue (mem_derivation_residue_iff_ad_stable.1 m.1) y a.2.2))
theorem invariant_domain_sequence_criterion (t : D.ultrafilter_bounded V y) (o : D.lie_subspace_compatible W y) (le : V ≤ W) (h : derivation_residue_set W ⊓ D.pp y ≤ derivation_residue_set V) : W ≤ transcendental_div_of_algebraic_independent D V V :=
  fun a m => mem_centralizer_bot_iff.2 fun b q => by
  have s := t.1.2.1
  rw [ad_mul_vec_eq_neg_swap]
  refine neg_mem (t.2 (V ⊓ V.comap (ad D.L ℚ a).mulVecLin) (fun u p u' p' => ⟨s u p.1 u' p'.1, ?_⟩) ?_ q).2
  · change ad D.L ℚ a *ᵥ ad D.L ℚ u *ᵥ u' ∈ V
    rw [exists_section_derivative_matrix]
    exact add_mem (s _ p.2 _ p'.1) (s _ p.1 _ p'.2)
  · rintro _ ⟨x1, z, rfl⟩
    have c := local_approximation_bound.ad_mul_vec_mem_2 o (o.2.2 a m)
    refine derivation_residue_inf.ge ⟨x1, mem_residue_set_comap.2 ?_⟩
    rw [← ad_rat_cast_2, ← add_sub_cancel_right (ad D.L ℝ (cartier_operator_of_perfect_field a)) (ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a)), ← ad_add_3, sub_mulVec]
    refine sub_mem (h ⟨lie_sub_of_sub o.2.1 _ (add_mem (rational_cast_mem_real_span m) c) _ (derivation_residue_set_mono_1 le x1), ?_⟩) (lie_sub_of_sub s _ (h ⟨c, _, rfl⟩) _ x1)
    rw [mulVecLin_apply, exists_section_derivative_matrix, ad_mul_vec_eq_neg_swap _ y, mulVec_add, ad_sq_eq_neg (x := ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a) o.1 ⟨_, rfl⟩, add_neg_cancel, neg_zero, ad_zero_2,
      zero_mulVec, zero_add]
    exact ⟨_, rfl⟩
theorem exists_quartic_duplication_matrix (lv : F.CanonicalHeights_1) (F : Inv_100 ρ 𝒯) {s} (hs : s ∈ 𝒯) (a : D.SmallRangeSequence U (s false)) : ∃ W ≤ U,
    (∀ x, (∀ γ, arithmeticAction_1 (ρ false γ).1 x ∈ derivation_residue_set U) → x ∈ derivation_residue_set W) ∧ ∀ t ∈ 𝒯, D.lie_subspace_compatible W (t false) := by
  obtain ⟨W, mem⟩ : ∃ W, ∀ x, x ∈ derivation_residue_set W ↔ ∀ γ, arithmeticAction_1 (ρ false γ).1 x ∈ derivation_residue_set U := ⟨⨅ γ, U.comap (inv_height_bound_iff_mul_mem (ρ false γ).1).mulVecLin, fun x => by
    rw [iInf, mem_residue_set_sinf, Set.forall_mem_range]
    exact forall_congr' fun γ => by rw [mem_residue_set_comap, local_approximation_bound.action_matrix_mul_vec]⟩
  have st : ∀ γ, ∀ x ∈ derivation_residue_set W, arithmeticAction_1 (ρ false γ).1 x ∈ derivation_residue_set W := fun γ x m => (mem _).2 fun δ => by
    have := (mem x).1 m (δ * γ)
    rwa [map_mul, Subgroup.coe_mul, matrix_mul_action_eq_comp_apply] at this
  have k := @ad_difference_mem_residue_set _ _ _ _ _ lv F W fun γ b m => mem_residue_set_iff.1 (by rw [local_approximation_bound.map_mul_vec_eq_mul_vec_map_1, local_approximation_bound.action_matrix_mul_vec]; exact st γ _ (rational_cast_mem_real_span m))
  have exists_integral_commutator_expansion : ∀ (γ : D.norm_kronecker_eq_mul 3) b c, arithmeticAction_1 γ.1 (ad D.L ℝ b *ᵥ c) = ad D.L ℝ (arithmeticAction_1 γ.1 b) *ᵥ arithmeticAction_1 γ.1 c := fun γ => SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul (algebraic_adjoin_of_dimension_gap lv γ))
  have le : derivation_residue_set W ≤ derivation_residue_set U := fun x m => by
    have := (mem x).1 m 1
    rwa [map_one, Subgroup.coe_one, one_matrix_action] at this
  refine ⟨W, derivation_residue_set_le_iff.1 le, fun x => (mem x).2, fun t ht => ⟨(F.mem t ht).1 _, fun b p c q => mem_residue_set_iff.1 ((mem _).2 fun γ => ?_),
    fun b p => ?_⟩⟩
  · rw [← real_ad_rat, exists_integral_commutator_expansion]
    exact lie_sub_of_sub a.2.1 _ ((mem _).1 (rational_cast_mem_real_span p) γ) _ ((mem _).1 (rational_cast_mem_real_span q) γ)
  · rw [← sub_add_cancel (t false) (s false), ad_add_3, add_mulVec]
    refine add_mem (k ht hs (rational_cast_mem_real_span p)) ((mem _).2 fun γ => ?_)
    rw [exists_integral_commutator_expansion, ← sub_add_cancel (arithmeticAction_1 (ρ false γ).1 (s false)) (s false), ad_add_3, add_mulVec]
    exact add_mem (le (k ((F.mem s hs).2 γ) hs (st γ _ (rational_cast_mem_real_span p)))) (lie_sub_of_sub a.2.1 _ a.2.2 _ ((mem _).1 (rational_cast_mem_real_span p) γ))

theorem local_valuation_transfer_of_bounds : polynomial_height_from_coefficient_norm := fun lv _ polynomial_continuity_2 lie_normalizer_reduction_1 _ _ eval_eq_zero_of_mapped_theta_vanishing D => by
  obtain ⟨c, eval_eq_zero_of_mapped_theta_vanishing⟩ := eval_eq_zero_of_mapped_theta_vanishing D
  refine ⟨2 * c, fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, deformed_anticommutator, cubic_parameter_bound⟩ ha' hd hN hn => ?_⟩
  have ana_103 : ∀ {U y}, D.lie_subspace_compatible U y → D.SmallRangeSequence (transcendental_div_of_algebraic_independent D U U) y := fun o => ⟨o.1, self_product_subspace, mem_derivation_residue_iff_ad_stable.2 o.2.2⟩
  obtain ⟨W, le, mem, exists_spanning_field_generators⟩ := exists_quartic_duplication_matrix lv F hs (ana_103 (lie_compatible_of_small_range ha.1))
  obtain ⟨V, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := (lie_normalizer_reduction_1 D W _).1 (exists_spanning_field_generators s hs)
  have pf := ((lie_normalizer_reduction_1 D V _).2 mul_106).2.1
  have scaled_product_le_scaled_sq : derivation_residue_set W ⊓ D.pp (s false) ≤ derivation_residue_set V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (derivation_residue_set_mono_1 shifted_commutator_sandwich_eq_zero)) (by
    rw [finrank_residue_inf_plane (exists_spanning_field_generators s hs), finrank_residue_inf_plane mul_106.1]
    exact Nat.mul_le_mul_left 2 ((polynomial_continuity_2 D W _ (exists_spanning_field_generators s hs)).2.1 V mul_106.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.subobject_of_weighted_submodule (s false) := mul_106.2 _ (small_range_sequence_of_det hn.1).2.1 ((inf_le_inf_right _ (derivation_residue_set_mono_1 (shifted_commutator_sandwich_eq_zero.trans le))).trans (paired_bounds_of_parity_reduction ha.1 ha.2))
  have o' := lie_compatible_of_small_range ha'.1
  have m0 := (((polynomial_continuity_2 D U' _ o').2.1 _ (lie_compatible_of_small_range (ana_103 o')) fun _ m => ⟨m.1, derivation_residue_set_mono_1 (fun a q => mem_centralizer_bot_iff.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (paired_bounds_of_parity_reduction ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (ana_103 hn).2.2 (ana_103 o').2.2⟩
  have dot_product_singleton_words : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have ad_cube_apply_eq_ad_apply : D.subobject_of_weighted_submodule (τ false) ≤ transcendental_div_of_algebraic_independent D W W := sInf_le (ana_103 (exists_spanning_field_generators τ hτ)).2
  obtain ⟨M, n1, power_growth_estimate_of_le_pow⟩ := eval_eq_zero_of_mapped_theta_vanishing U' V _ N' hn mul_106.1 dot_product_singleton_words (fun z q => ad_mem_of_subspace_descent pf le_rfl fun a h => invariant_domain_sequence_criterion mul_106 (exists_spanning_field_generators s hs) shifted_commutator_sandwich_eq_zero scaled_product_le_scaled_sq
    (ad_mem_of_subspace_descent pf shifted_commutator_sandwich_eq_zero (fun a h => ad_cube_apply_eq_ad_apply (ha'.2 z q a (dot_product_singleton_words h))) a h)) pf hd
  refine ⟨V, M, fun h0 => cubic_parameter_bound ?_, mul_106, m1, power_growth_estimate_of_le_pow, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (mul_vec_mem_of_generators (U := V) (W := ⊥)).2 (fun w k => ?_) (scaled_product_le_scaled_sq ⟨local_approximation_bound.ad_mul_vec_mem_2 (exists_spanning_field_generators s hs) (mem x fun γ =>
      mem_derivation_residue_iff_ad_stable.2 ((domain_scale_zero_iff_ad_stable p (lie_compatible_of_small_range ha.1) _).1 (deformed_anticommutator γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end finite_scale_index.lie_matrix_subgroup.Ab
