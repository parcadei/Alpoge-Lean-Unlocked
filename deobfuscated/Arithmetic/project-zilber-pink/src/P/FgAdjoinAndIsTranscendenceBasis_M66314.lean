import P.ExistsFixedTripotentOfIdempotent_M35037
import P.PrimeQuotientSubstitutionRelations_M47962
import P.ExistsBoundedCounterexampleCondition_M38803

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LocalUnitEstimates
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open binary_lie_comparison_property (SeparatedWeightBounds IsUniformizer_1 exists_uniform_fixed_space_bounds)
variable {n l k : ℕ} {H : WeightedLieBasis n l} {R O : Type} [CommRing R] [CommRing O] {Λ : IntegralLieBracketBasis l} {ρ μ : Fin l → ℤ} {S : Set (Fin l → ℤ)}
  {g g' u w : transform_compatible n R} {y y' : complex_coordinate_condition n R} {M : transform_compatible n O} {f : O →+* R}
theorem perfect_field_interpolant : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem m768693 (group_action_of_lie_data : Function.Injective f) : Function.Injective (f.mapMatrix : transform_compatible n O → transform_compatible n R) := fun _ _ h => Matrix.map_injective group_action_of_lie_data h
theorem map_matrix_mem_circuit (f : O →+* R) (h : M ∈ HomogeneousMonomialCircuit H O S) : f.mapMatrix M ∈ HomogeneousMonomialCircuit H R S := fun i j e => by
  rw [RingHom.mapMatrix_apply, map_apply, h i j e, map_zero]
theorem homogeneous_monomial_circuit_descent (group_action_of_lie_data : Function.Injective f) (h : f.mapMatrix M ∈ HomogeneousMonomialCircuit H R S) : M ∈ HomogeneousMonomialCircuit H O S := fun i j e =>
  group_action_of_lie_data ((h i j e).trans f.map_zero.symm)
theorem map_ad_integral_lie_bracket (f : O →+* R) (y : complex_coordinate_condition n O) : f.mapMatrix (ad H.L O y) = ad H.L R (f ∘ y) := by
  ext; simp [ad, Matrix.sum_apply]
theorem parabolic_automorphism_of_map_1 (group_action_of_lie_data : Function.Injective f) (h : SurjectiveParabolicLieEndomorphism H.L (f.mapMatrix M)) : SurjectiveParabolicLieEndomorphism H.L M :=
  bounded_ratio_multiplier_of_joint_hypotheses fun i => sub_eq_zero.1 (m768693 group_action_of_lie_data (by rw [map_matrix_ad_difference, h, sub_self, map_zero]))
theorem matrix_condition_mul_1 (a : ProductFieldAutomorphism H.L g) (b : ProductFieldAutomorphism H.L g') : ProductFieldAutomorphism H.L (g * g') := ⟨a.1.mul b.1, SurjectiveParabolicLieEndomorphism.mul a.2 b.2⟩
theorem product_field_automorphism_map (f : O →+* R) (a : ProductFieldAutomorphism H.L M) : ProductFieldAutomorphism H.L (f.mapMatrix M) := ⟨a.1.map _, map_parabolic_lie_automorphism f a.2⟩
theorem product_automorphism_inv (a : ProductFieldAutomorphism H.L g) : ∃ g', ProductFieldAutomorphism H.L g' ∧ g * g' = 1 ∧ g' * g = 1 :=
  let ⟨u, e⟩ := a.1; ⟨u⁻¹.1, ⟨u⁻¹.isUnit, SurjectiveParabolicLieEndomorphism.exi_104 a.2 (e ▸ u.mul_inv)⟩, e ▸ u.mul_inv, e ▸ u.inv_mul⟩
theorem commute_weight_diagonal (h : g ∈ HomogeneousMonomialCircuit H R (homogeneous_pullback_vanishing Λ μ)) (d : ℤ → R) : (g * diagonal fun i => d (H.wt i ⬝ᵥ μ)) = (diagonal fun i => d (H.wt i ⬝ᵥ μ)) * g := by
  ext a b
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a - H.wt b ∈ homogeneous_pullback_vanishing Λ μ
  · rw [show H.wt a ⬝ᵥ μ = H.wt b ⬝ᵥ μ from sub_eq_zero.1 ((sub_dotProduct _ _ μ).symm.trans (binary_lie_comparison_property.mem_orthogonal_top_iff.1 c).2)]
  · rw [h a b c, mul_zero, mul_zero]

variable (H Λ ρ k) in
def LocalMatrixAlgebraData (g : transform_compatible n R) (y : complex_coordinate_condition n R) : Prop := ad H.L R y ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ρ k) ∧ g - 1 - ad H.L R y ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ρ (k + 1))
theorem LocalMatrixAlgebraData.fg_adjoin_and_is_transcendence_basis (h : LocalMatrixAlgebraData k H Λ ρ g y) : g - 1 ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ρ k) := by simpa using add_mem (monomial_circuit_antitone h.2 k.le_succ) h.1
theorem LocalMatrixAlgebraData.mul (h : LocalMatrixAlgebraData k H Λ ρ g y) (h' : LocalMatrixAlgebraData k H Λ ρ g' y') : LocalMatrixAlgebraData k H Λ ρ (g * g') (y + y') :=
  ⟨by rw [ad_add_3]; exact add_mem h.1 h'.1, by
    rw [ad_add_3, show g * g' - 1 - (ad H.L R y + ad H.L R y') = g - 1 - ad H.L R y + (g' - 1 - ad H.L R y') + (g - 1) * (g' - 1) by noncomm_ring]
    exact add_mem (add_mem h.2 h'.2) (monomial_circuit_antitone (monomial_circuit_mul perfect_field_interpolant h.fg_adjoin_and_is_transcendence_basis h'.fg_adjoin_and_is_transcendence_basis) (by omega))⟩
theorem LocalMatrixAlgebraData.map {y : complex_coordinate_condition n O} (h : LocalMatrixAlgebraData k H Λ ρ M y) (f : O →+* R) : LocalMatrixAlgebraData k H Λ ρ (f.mapMatrix M) (f ∘ y) :=
  ⟨map_ad_integral_lie_bracket f y ▸ map_matrix_mem_circuit f h.1, by have := map_matrix_mem_circuit f h.2; rwa [map_sub, map_sub, map_one, map_ad_integral_lie_bracket] at this⟩
theorem LocalMatrixAlgebraData.ex (γ : PairedRepresentationBounds H R) (h : SurjectiveParabolicLieEndomorphism H.L g) (e : g - 1 ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ρ k)) : ∃ y, LocalMatrixAlgebraData k H Λ ρ g y := adjoint_raises_monomial_degree γ (by simpa using h) e
theorem LocalMatrixAlgebraData.paired_splitting_comparison (γ : PairedRepresentationBounds H R) (h : LocalMatrixAlgebraData k H Λ ρ g y) (h' : LocalMatrixAlgebraData k H Λ ρ g y') {i} (hi : H.wt i ∉ arithmetic_function_family_of_intertwining Λ ρ (k + 1)) : y i = y' i :=
  sub_eq_zero.1 (γ.ultrametric_theta_torsion_criterion (y := y - y') (by have := sub_mem h'.2 h.2; rwa [sub_sub_sub_cancel_left, ← ad_sub_1] at this) hi)
theorem LocalMatrixAlgebraData.exp (γ : PairedRepresentationBounds H R) (hy : ∀ i, H.wt i ∉ arithmetic_function_family_of_intertwining Λ ρ k → y i = 0) : ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, LocalMatrixAlgebraData k H Λ ρ u y :=
  let ⟨u, a, b⟩ := γ.adjoint_remainder_mem hy; ⟨u, a, ad_mem_of_support_subset hy, b⟩

variable (H f) in
def valuation_submonoid : Submonoid (transform_compatible n R) where
  carrier := {g | ∃ M, ProductFieldAutomorphism H.L M ∧ f.mapMatrix M = g}
  one_mem' := ⟨1, ⟨isUnit_one, assemble_one_eq_one⟩, map_one _⟩
  mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, matrix_condition_mul_1 ha hb, map_mul _ _ _⟩
theorem exists_inverse_in_valuation_submonoid (h : g ∈ valuation_submonoid H f) : ∃ g' ∈ valuation_submonoid H f, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨M, a, rfl⟩ := h
  obtain ⟨M', b, c, d⟩ := product_automorphism_inv a
  exact ⟨_, ⟨M', b, rfl⟩, by rw [← map_mul, c, map_one], by rw [← map_mul, d, map_one]⟩
theorem mem_valuation_submonoid_of_mul_right (h : g * g' ∈ valuation_submonoid H f) (h' : g' ∈ valuation_submonoid H f) : g ∈ valuation_submonoid H f := by
  obtain ⟨a, b, c, -⟩ := exists_inverse_in_valuation_submonoid h'
  have := mul_mem h b
  rwa [mul_assoc, c, mul_one] at this
theorem mem_valuation_submonoid_of_range (γ : PairedRepresentationBounds H O) (group_action_of_lie_data : Function.Injective f) (h : ProductFieldAutomorphism H.L g) (e : ∀ a b, ∃ y, f y = g a b) : g ∈ valuation_submonoid H f := by
  choose M hM using e
  obtain rfl : f.mapMatrix (of M) = g := Matrix.ext hM
  obtain ⟨g', -, c, -⟩ := product_automorphism_inv h
  have := congrArg det (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration h.2 c)
  rw [det_mul, det_mul, det_transpose, ← RingHom.map_det, determinant_eq_int_cast, ← map_intCast f, ← determinant_eq_int_cast, ← map_mul, ← map_mul] at this
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right ((group_action_of_lie_data this).symm ▸ γ.scaled_mul_mem_filtration)), parabolic_automorphism_of_map_1 group_action_of_lie_data h.2⟩, rfl⟩

section
variable {φ : O →+* O} {ψ : R →+* R} {c : ℚ →+* R} (hψ : ∀ a, ψ (f a) = f (φ a))
include hψ
theorem map_mem_valuation_submonoid (h : g ∈ valuation_submonoid H f) : ψ.mapMatrix g ∈ valuation_submonoid H f := by
  obtain ⟨M, a, rfl⟩ := h
  exact ⟨_, product_field_automorphism_map φ a, Matrix.ext fun _ _ => (hψ _).symm⟩
omit hψ in
theorem map_rational_matrix_eq_1 (g : transform_compatible n ℚ) : ψ.mapMatrix (c.mapMatrix g) = c.mapMatrix g :=
  Matrix.ext fun _ _ => congrFun (congrArg DFunLike.coe (Subsingleton.elim (ψ.comp c) c)) _
variable (γ : SeparatedWeightBounds H O) (γ₀ : PairedRepresentationBounds H ℚ) (group_action_of_lie_data : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
include γ γ₀ group_action_of_lie_data as
omit hψ in
theorem con_101 (hu : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ) (hw : w ∈ valuation_submonoid H f) (e : ψ.mapMatrix u = w * u) (hk : u - 1 ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ρ k)) :
    ∃ v ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, ∃ u₀ ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ρ (k + 1)) := by
  have δ := (γ.map f).toPairedRepresentationBounds
  obtain ⟨y, hy⟩ := LocalMatrixAlgebraData.ex δ (δ.padic_subfield_iff_matrix_identities.1 hu).1 hk
  obtain ⟨u', hu', e1, -⟩ := δ.exists_right_inverse hu
  obtain ⟨W, hW, rfl⟩ := hw
  have d := sub_mem (hy.map ψ).fg_adjoin_and_is_transcendence_basis hk
  have tez_100 := add_mem d (monomial_circuit_antitone (monomial_circuit_mul perfect_field_interpolant d (δ.padic_subfield_iff_matrix_identities.1 hu').2) (by omega : k ≤ _))
  rw [e, mul_sub, mul_one, add_sub_cancel, sub_sub_sub_cancel_right, sub_mul, mul_assoc, e1, mul_one] at tez_100
  obtain ⟨y', hy'⟩ := LocalMatrixAlgebraData.ex γ.toPairedRepresentationBounds hW.2 (homogeneous_monomial_circuit_descent group_action_of_lie_data (by rw [map_sub, map_one]; exact tez_100))
  have : ∀ i, ∃ q b, (H.wt i ∉ arithmetic_function_family_of_intertwining Λ ρ k → q = 0 ∧ b = 0) ∧ (H.wt i ∉ arithmetic_function_family_of_intertwining Λ ρ (k + 1) → y i = f b + c q) := fun i => by
    by_cases h : H.wt i ∈ arithmetic_function_family_of_intertwining Λ ρ k ∧ H.wt i ∉ arithmetic_function_family_of_intertwining Λ ρ (k + 1)
    · have z := (hy'.map f).mul hy
      rw [← e] at z
      have z := LocalMatrixAlgebraData.paired_splitting_comparison δ (hy.map ψ) z h.2
      obtain ⟨q, b, a⟩ := as (y i) (y' i) (sub_eq_of_eq_add z)
      exact ⟨q, b, fun a => absurd h.1 a, fun _ => a⟩
    · exact ⟨0, 0, fun _ => ⟨rfl, rfl⟩, fun a => by rw [δ.ultrametric_theta_torsion_criterion hy.1 fun b => h ⟨b, a⟩, map_zero, map_zero, add_zero]⟩
  choose q b h0 h1 using this
  obtain ⟨v, wed_100, l1⟩ := LocalMatrixAlgebraData.exp γ.toPairedRepresentationBounds (y := -b) fun i a => neg_eq_zero.2 (h0 i a).2
  obtain ⟨u₀, h_mem_1062, exists_square_decomposition_of_quartic⟩ := LocalMatrixAlgebraData.exp γ₀ (y := -q) fun i a => neg_eq_zero.2 (h0 i a).1
  have := add_mem (((l1.map f).mul hy).mul (exists_square_decomposition_of_quartic.map c)).2 (ad_mem_of_support_subset (y := f ∘ (-b) + y + c ∘ (-q)) fun i a => by simp [h1 i a])
  exact ⟨v, wed_100, u₀, h_mem_1062, by rwa [sub_add_cancel] at this⟩
theorem peel (hu : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ) (hw : w ∈ valuation_submonoid H f) (e : ψ.mapMatrix u = w * u) :
    ∃ u₀ ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, u * c.mapMatrix u₀ ∈ valuation_submonoid H f := by
  have ia : ∀ v ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring O) ρ, f.mapMatrix v ∈ valuation_submonoid H f := fun v a => ⟨v, γ.toPairedRepresentationBounds.product_automorphism_of_fixed_vectors (mem_group_of_mem_valued_subfield a), rfl⟩
  have : ∀ k, ∃ v ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, ∃ u₀ ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 1, one_mem _, by rw [map_one, map_one, one_mul, mul_one]; exact ((γ.map f).padic_subfield_iff_matrix_identities.1 hu).2⟩
    | succ k ih =>
      obtain ⟨v, wed_100, u₀, h₀, h⟩ := ih
      obtain ⟨v', a, -, b⟩ := exists_inverse_in_valuation_submonoid (ia v wed_100)
      obtain ⟨v₁, hv₁, u₁, h₁, h⟩ := con_101 γ γ₀ group_action_of_lie_data as (mul_mem (mul_mem (map_matrix_mem_unipotent f γ.two wed_100) hu) (map_matrix_mem_unipotent c γ₀.two h₀))
        (mul_mem (mul_mem (map_mem_valuation_submonoid hψ (ia v wed_100)) hw) a) (by
          rw [map_mul, map_mul, map_rational_matrix_eq_1, e]; simp only [mul_assoc]; rw [← mul_assoc v', b, one_mul]) h
      exact ⟨_, mul_mem hv₁ wed_100, _, mul_mem h₀ h₁, by simpa only [map_mul, mul_assoc] using h⟩
  obtain ⟨B, hB⟩ := Finite.exists_le fun x : Fin n × Fin n => ((H.wt x.1 - H.wt x.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, wed_100, u₀, h₀, h⟩ := this B
  obtain ⟨v', a, -, b⟩ := exists_inverse_in_valuation_submonoid (ia v wed_100)
  have z : f.mapMatrix v * u * c.mapMatrix u₀ = 1 := sub_eq_zero.1 (Matrix.ext fun i j => h i j fun a => by
    have := a.2; have := hB (i, j); dsimp only at this; omega)
  exact ⟨u₀, h₀, by rwa [← one_mul (u * _), ← b, mul_assoc, ← mul_assoc _ u, z, mul_one]⟩
end

theorem bounded_generated_family_transfer {F : Type} [Field F] {f : O →+* F} {φ : O →+* O} {ψ : F →+* F} {c : ℚ →+* F} (hψ : ∀ a, ψ (f a) = f (φ a))
    (γ : SeparatedWeightBounds H O) (γ₀ : PairedRepresentationBounds H ℚ) (group_action_of_lie_data : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
    {V : ValuationSubring F} (hV : ∀ a, a ∈ V ↔ ∃ b, f b = a) {ϖ : ℚˣ}
    (trace_mul_nilpotent_eq_zero : ∀ a : Fˣ, ∃ (r : ℤ) (u : Oˣ), a = Units.map c ϖ ^ r * Units.map f.toMonoidHom u) {g w k : transform_compatible n F} (hg : ProductFieldAutomorphism H.L g)
    (hk : k ∈ G H ⊤ ⊤) (e1 : g = f.mapMatrix M * k) (hs : g ∈ HomogeneousMonomialCircuit H F (homogeneous_pullback_vanishing ⊤ μ)) (hw : w ∈ valuation_submonoid H f) (e : ψ.mapMatrix g = w * g) :
    ∃ m ∈ G H (homogeneous_pullback_vanishing ⊤ μ) ⊤, g * c.mapMatrix m ∈ valuation_submonoid H f := by
  have δ := (γ.map f).toPairedRepresentationBounds
  have h_loc_10659 : SeparatedWeightBounds H V.toSubring := γ.map (f.codRestrict V.toSubring fun a => (hV _).2 ⟨a, rfl⟩)
  have padic_differential_family : ∀ {Λ g}, g ∈ G H Λ V.toSubring → g ∈ valuation_submonoid H f := fun h => mem_valuation_submonoid_of_range γ.toPairedRepresentationBounds group_action_of_lie_data (δ.product_automorphism_of_fixed_vectors h) fun a b => (hV _).1 (matrix_entry_mem_1 h_loc_10659.two h a b)
  obtain ⟨ρ, tendsto_inv_pow_at_top_zero, r1, -⟩ := γ.exists_uniformization_lattice.refine μ
  obtain ⟨k', hk', transfer_of_algebraic_independent_images, -⟩ := δ.exists_right_inverse_mem hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := h_loc_10659.exists_adjoint_orbit_coordinates (μ := ρ) (fun i a _ => tendsto_inv_pow_at_top_zero i a) hk'
  have z : ∀ v ∈ homogeneous_pullback_vanishing ⊤ μ, v ∈ (⊤ : IntegralLieBracketBasis l) ∧ v ⬝ᵥ μ = 0 := fun v => binary_lie_comparison_property.mem_orthogonal_top_iff.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.exists_group_unit_factorization z (mul_mem (δ.weight_subgroup_le_theta z (fun v a b => binary_lie_comparison_property.mem_orthogonal_top_iff.2 ⟨a, b⟩) r1 hu) (δ.mem_theta_of_mem_group z (mem_group_of_mem_torus ht)))
  obtain ⟨_, ⟨K, -, rfl⟩, shifted_commutator_sandwich_eq_zero, -⟩ := exists_inverse_in_valuation_submonoid (padic_differential_family hk₀)
  have spe_100 : g * m * N = f.mapMatrix (M * K) := by
    rw [map_mul, mul_assoc, ← e2, e1, mul_assoc, ← mul_one (u * t), ← shifted_commutator_sandwich_eq_zero, ← mul_assoc (u * t), ← mul_assoc k, transfer_of_algebraic_independent_images, one_mul]
  have exists_congruent_lift_of_small_coordinates := mul_mem_homogeneous_circuit hs (binary_lie_comparison_property.mem_homogeneous_monomial_circuit_1 hm) perfect_field_interpolant
  have ist_101 : g * m ∈ valuation_submonoid H f := mem_valuation_submonoid_of_range γ.toPairedRepresentationBounds group_action_of_lie_data (matrix_condition_mul_1 hg (δ.product_automorphism_of_fixed_vectors hm)) fun a b => by
    by_cases h : H.wt a - H.wt b ∈ homogeneous_pullback_vanishing ⊤ μ
    · have := mul_mem_homogeneous_circuit (S'' := {v | 0 < v ⬝ᵥ μ}) exists_congruent_lift_of_small_coordinates (δ.padic_subfield_iff_matrix_identities.1 hN).2
        (fun v x w y => by rw [Set.mem_setOf_eq, add_dotProduct, (z v x).2, zero_add]; exact y.2) a b (z _ h).2.not_gt
      rw [mul_sub, mul_one, spe_100, Matrix.sub_apply, sub_eq_zero] at this
      exact ⟨_, this⟩
    · exact ⟨0, by rw [map_zero, exists_congruent_lift_of_small_coordinates a b h]⟩
  obtain ⟨u, hu, t, ht, k₁, hk₁, rfl⟩ := h_loc_10659.exists_adjoint_orbit_coordinates (μ := ρ) (fun i a _ => tendsto_inv_pow_at_top_zero i a) hm
  obtain ⟨τ, -, rfl⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 ht
  choose r ε hτ using fun k => trace_mul_nilpotent_eq_zero (τ k)
  have exists_unique_adic_variable_lift : exists_uniform_fixed_space_bounds H τ = H.exists_uniform_valuation_bound_of_is_algebraic r (Units.map c ϖ) * exists_uniform_fixed_space_bounds H fun k => Units.map f.toMonoidHom (ε k) := by
    rw [binary_lie_comparison_property.cocharacter_eq_diagonal_powers, binary_lie_comparison_property.germ_map_mul_1]; exact congrArg _ (funext hτ)
  obtain ⟨y, hy, finite_prime_condition_of_max_valuation_diff⟩ := binary_lie_comparison_property.torus_normalizes_unipotent (binary_lie_comparison_property.unit_parameter_mem_top (-r) (Units.map c ϖ)) hu
  have integral_polynomial_hypothesis_of_aux_conditions : u * H.exists_uniform_valuation_bound_of_is_algebraic r (Units.map c ϖ) = H.exists_uniform_valuation_bound_of_is_algebraic r (Units.map c ϖ) * y := by
    rw [← one_mul u, ← binary_lie_comparison_property.rpow_two_div_eq (H := H) r (Units.map c ϖ), mul_assoc _ _ u, finite_prime_condition_of_max_valuation_diff, mul_assoc, mul_assoc,
      mul_eq_one_comm.1 (binary_lie_comparison_property.rpow_two_div_eq (H := H) (R := F) r (Units.map (c : ℚ →* F) ϖ)), mul_one]
  rw [exists_unique_adic_variable_lift, ← mul_assoc, ← mul_assoc u, integral_polynomial_hypothesis_of_aux_conditions, ← mul_assoc, ← mul_assoc, ← map_end_pow_apply] at ist_101
  have ite_101 := mem_valuation_submonoid_of_mul_right (mem_valuation_submonoid_of_mul_right ist_101 (padic_differential_family hk₁)) (padic_differential_family (Λ := ⊤) (mem_group_of_mem_torus (binary_lie_comparison_property.mem_coordinate_space_iff.2
    ⟨_, fun k => ⟨(hV _).2 ⟨_, rfl⟩, (hV _).2 ⟨(ε k)⁻¹.1, rfl⟩⟩, rfl⟩)))
  obtain ⟨y', hy', mixed_anticommutator_eq_scaled_delta, -⟩ := δ.exists_right_inverse hy
  obtain ⟨a, ha, -, a1⟩ := exists_inverse_in_valuation_submonoid (map_mem_valuation_submonoid hψ ite_101)
  obtain ⟨u₀, h₀, ite_102⟩ := peel hψ γ γ₀ group_action_of_lie_data as hy' (mul_mem (mul_mem ha hw) ite_101) (by
    rw [← one_mul (ψ.mapMatrix y'), ← a1, mul_assoc, ← map_mul, mul_assoc _ y, mixed_anticommutator_eq_scaled_delta, mul_one, map_mul, map_rational_matrix_eq_1, e]
    simp only [mul_assoc, mixed_anticommutator_eq_scaled_delta, mul_one])
  have := mul_mem ite_101 ite_102
  rw [← mul_assoc, mul_assoc _ y, mixed_anticommutator_eq_scaled_delta, mul_one, mul_assoc, ← map_mul] at this
  exact ⟨_, mul_mem (mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_top r ϖ)) (mem_group_of_mem_valued_subfield h₀), this⟩

end finite_scale_index.LocalUnitEstimates
