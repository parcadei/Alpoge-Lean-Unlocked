import P.TaggedMatrixPreservation_M38515
import P.ExistsGeometricBoundOfGenerators_M57893
import P.FgAdjoinAndIsTranscendenceBasis_M18852

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.RationalBoxApproximation
open Matrix Complex finite_scale_index finite_scale_index.L Set
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data SeparatingFormFamily)
open SiegelGeometry.F (exists_nsmul_mem_lattice_span)

variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ s : complex_coordinate_condition n ℂ} {Γ Λ : Subgroup (matrix_transformation_group n)} {γ : matrix_transformation_group n} {W : Set (complex_coordinate_condition n ℂ)} {U : RootCorootAxioms n}
section
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {L : IntegralLieBracket n} {g : transform_compatible n R}
theorem map_matrix_ad (x : complex_coordinate_condition n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem map_mul_vec_comp_eq_comp_mul_vec (g : transform_compatible n R) (x : complex_coordinate_condition n R) : φ ∘ (g *ᵥ x) = g.map φ *ᵥ (φ ∘ x) := funext fun i => RingHom.map_mulVec φ g x i
theorem parabolic_lie_automorphism_of_map_injective (i : Function.Injective φ) (h : SurjectiveParabolicLieEndomorphism L (g.map φ)) : SurjectiveParabolicLieEndomorphism L g := fun x => Matrix.map_injective i (by
  simp only [Matrix.map_mul, map_matrix_ad, map_mul_vec_comp_eq_comp_mul_vec]; exact h _)
theorem parabolic_lie_automorphism_map (h : SurjectiveParabolicLieEndomorphism L g) : SurjectiveParabolicLieEndomorphism L (g.map φ) := LinearMap.congr_fun (f := LinearMap.mulLeft S (g.map φ) ∘ₗ matrix_to_derivation_polynomial L S)
    (g := LinearMap.mulRight S (g.map φ) ∘ₗ matrix_to_derivation_polynomial L S ∘ₗ toLin' (g.map φ)) ((Pi.basisFun S _).ext fun i => by
  have := congrArg (·.map φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul, map_matrix_ad, map_mul_vec_comp_eq_comp_mul_vec] at this
  rwa [show φ ∘ Pi.single i 1 = Pi.basisFun S _ i by ext j; simp [Pi.single_apply]] at this)
end
variable (D μ₀ γ) in
abbrev InvariantTensorStabilizer : Prop := real_matrix_condition D μ₀ (exists_congruent_lift_of_small_coordinates ℝ γ)
def ac (γ : matrix_transformation_group n) (μ : complex_coordinate_condition n ℂ) : complex_coordinate_condition n ℂ := exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ
theorem real_matrix_map_complex (γ : matrix_transformation_group n) : (exists_congruent_lift_of_small_coordinates ℝ γ).map ofReal = exists_congruent_lift_of_small_coordinates ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem action_mul (γ δ : matrix_transformation_group n) (μ) : ac (γ * δ) μ = ac γ (ac δ μ) := by rw [ac, lift_mul_eq_lift_add, ← mulVec_mulVec]; rfl
theorem matrix_combination_single (μ : complex_coordinate_condition n ℂ) : ac 1 μ = μ := by rw [ac, matrix_lift_one, one_mulVec]
theorem ac_inv_ac_cancel (γ : matrix_transformation_group n) (μ) : ac γ⁻¹ (ac γ μ) = μ := by rw [← action_mul, inv_mul_cancel, matrix_combination_single]
theorem ad_mul_vec_base_change (x y : complex_coordinate_condition n ℚ) : ad D.L ℂ (derivation_valuation_bound_mono ℂ x) *ᵥ derivation_valuation_bound_mono ℂ y = derivation_valuation_bound_mono ℂ (ad D.L ℚ x *ᵥ y) :=
  ((map_mul_vec_comp_eq_comp_mul_vec (Rat.castHom ℂ) _ y).trans (congrArg (· *ᵥ _) (map_matrix_ad _ x))).symm
theorem coordinate_map_equivariant (x : complex_coordinate_condition n ℚ) : exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ derivation_valuation_bound_mono ℂ x = derivation_valuation_bound_mono ℂ (exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ x) :=
  ((map_mul_vec_comp_eq_comp_mul_vec (Rat.castHom ℂ) _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _))).symm
theorem mem_invariant_space_of_span (u : s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ))) : s ∈ transfer_invariant_valuation_predicate D.L D.w ℂ 2 :=
  ((Submodule.span_le (p := LinearMap.eqLocus (toLin' (ad D.L ℂ (derivation_valuation_bound_mono ℂ D.w))) (((2 : ℕ) : ℂ) • LinearMap.id))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact (ad_mul_vec_base_change D.w x).trans ((congrArg (derivation_valuation_bound_mono ℂ) (D.low m)).trans (funext fun i => by simp [derivation_valuation_bound_mono]))) u :)
namespace InvariantTensorStabilizer
variable (h : InvariantTensorStabilizer D μ₀ γ)
include h
theorem rational_matrix_bound_base (R : Type) [CommRing R] : SurjectiveParabolicLieEndomorphism D.L (exists_congruent_lift_of_small_coordinates R γ) := parabolic_lie_automorphism_map (Int.castRingHom R) (parabolic_lie_automorphism_of_map_injective (Int.castRingHom ℝ) Int.cast_injective h.2.1)
theorem prime_degree_bounds_map_cast_int_matrix : ac γ '' prime_quotient_substitution_relations D μ₀ = prime_quotient_substitution_relations D μ₀ := by have := h.2.2.2; rwa [real_matrix_map_complex] at this
theorem pow_mul_mem_of_span_mul_le (u : μ ∈ prime_quotient_substitution_relations D μ₀) : ac γ μ ∈ prime_quotient_substitution_relations D μ₀ := h.prime_degree_bounds_map_cast_int_matrix.le ⟨μ, u, rfl⟩
theorem mem' (u : μ ∈ prime_quotient_substitution_relations D μ₀) : ac γ⁻¹ μ ∈ prime_quotient_substitution_relations D μ₀ := by obtain ⟨x, v, rfl⟩ := h.prime_degree_bounds_map_cast_int_matrix.ge u; rwa [ac_inv_ac_cancel]
theorem exists_base_coordinates_of_galois_stable_line (u : s ∈ transfer_invariant_valuation_predicate D.L D.w ℂ 2) : exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ s = s := by
  have p : ∀ (φ : ℂ →ₗ[ℝ] ℝ) (A : transform_compatible n ℝ), φ ∘ (A.map ofReal *ᵥ s) = A *ᵥ (φ ∘ s) := fun φ A => funext fun i => by
    simp only [Function.comp, mulVec, dotProduct, map_sum, Matrix.map_apply, ← real_smul, map_smul, smul_eq_mul]
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, φ ∘ (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ s) = φ ∘ s := fun φ => by
    rw [← real_matrix_map_complex, p]
    refine h.2.2.1 _ ((p φ _).symm.trans ?_)
    rw [← ad_complexification, show block_mem_lie_algebra_iff (derivation_valuation_bound_mono ℝ D.w) = derivation_valuation_bound_mono ℂ D.w from funext fun _ => ofReal_ratCast _, show _ *ᵥ s = _ from u]
    exact funext fun i => by simp [two_mul]
  exact funext fun i => Complex.ext (congrFun (q reLm) i) (congrFun (q imLm) i)
theorem exists_fixed_tripotent_of_idempotent (u : s ∈ transfer_invariant_valuation_predicate D.L D.w ℂ 2) : exists_congruent_lift_of_small_coordinates ℂ γ * (1 + ad D.L ℂ s) = (1 + ad D.L ℂ s) * exists_congruent_lift_of_small_coordinates ℂ γ := by
  rw [mul_add, add_mul, h.rational_matrix_bound_base ℂ s, h.exists_base_coordinates_of_galois_stable_line u, mul_one, one_mul]
theorem exists_fraction_of_adjoin_eq {B} (f : IntegralDifferentialBasis D μ₀ μ B) : IntegralDifferentialBasis D μ₀ (ac γ⁻¹ μ) ((exists_congruent_lift_of_small_coordinates ℂ γ)ᵀ * of B :) := ⟨h.mem' f.1, by
  change _ * ((exists_congruent_lift_of_small_coordinates ℂ γ)ᵀ * of B) = -((exists_congruent_lift_of_small_coordinates ℂ γ)ᵀ * of B)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.rational_matrix_bound_base ℂ, show exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ _ = μ from ac_inv_ac_cancel γ⁻¹ μ, transpose_mul, Matrix.mul_assoc, f.2.1,
    Matrix.mul_neg], (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose (exists_congruent_lift_of_small_coordinates ℂ γ) ▸ isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul γ).1)).trans f.2.2⟩
theorem filtered_piece_le_homogeneous_image (m : ∀ a, real_matrix_condition D μ₀ a → real_matrix_condition D μ₀ (a * exists_congruent_lift_of_small_coordinates ℝ γ)) (nm : ∀ s ∈ Λ, γ⁻¹ * s * γ ∈ Λ) {F} (u : F ∈ filtered_piece_le_homogeneous_image D μ₀ Λ) :
    F ∘ ac γ⁻¹ ∈ ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Λ := by
  obtain ⟨k, σ, f, a, b⟩ := u
  have e : ∀ (g : transform_compatible n ℂ) (B : DifferentialGeneratingSystem D μ₀), (exists_congruent_lift_of_small_coordinates ℂ γ)ᵀ * of (gᵀ * of B :) = (g * exists_congruent_lift_of_small_coordinates ℂ γ)ᵀ * of B := fun g B => by
    rw [transpose_mul, Matrix.mul_assoc]; rfl
  refine ⟨k, σ, fun χ B => f χ ((exists_congruent_lift_of_small_coordinates ℂ γ)ᵀ * of B :), fun χ c => ⟨?_, (a χ c).2⟩, fun μ B v => b _ _ (h.exists_fraction_of_adjoin_eq v)⟩
  have a := (a χ c).1
  refine ⟨a.holo.comp (fun B _ => AnalyticAt.analyticWithinAt (AnalyticAt.pi fun i => AnalyticAt.pi fun j => by
    simp only [mul_apply, of_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
      (ContinuousLinearMap.proj (φ := fun _ => Fin (mollify_support_and_fderiv D μ₀) → ℂ) l)).analyticAt B :)))
    fun B ⟨μ, v⟩ => ⟨_, h.exists_fraction_of_adjoin_eq v⟩, fun μ B v g d => ?_, fun t c μ B v => ?_, fun s u μ B v => ?_, fun μ B v => ?_⟩
  · exact (congrArg (f χ · * _) (Matrix.mul_assoc _ (of B) g).symm).trans (a.wt _ _ (h.exists_fraction_of_adjoin_eq v) g d)
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.inv _ (nm t c) _ _ (h.exists_fraction_of_adjoin_eq v))
    rw [← lift_mul_eq_lift_add, show t * γ = γ * (γ⁻¹ * t * γ) by group, lift_mul_eq_lift_add, transpose_mul, Matrix.mul_assoc]; rfl
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.index s u _ _ (h.exists_fraction_of_adjoin_eq v))
    rw [← h.exists_fixed_tripotent_of_idempotent u, transpose_mul, Matrix.mul_assoc]; rfl
  · exact (a.bdd μ B v).imp fun C c b t => by
      have := c _ (m b t)
      rwa [show (b * exists_congruent_lift_of_small_coordinates ℝ γ).map ofReal = b.map ofReal * (exists_congruent_lift_of_small_coordinates ℝ γ).map ofReal from Matrix.map_mul (f := ofRealHom), real_matrix_map_complex, ← e] at this
end InvariantTensorStabilizer
theorem transpose_mul_block_diagonal {ι : Type} {k χ} (t : Finset ι) {f : ι → DifferentialGeneratingSystem D μ₀ → ℂ} (h : ∀ i ∈ t, IsForm_1 D μ₀ Γ k χ (f i)) :
    IsForm_1 D μ₀ Γ k χ fun B => ∑ i ∈ t, f i B :=
  ⟨Finset.analyticOn_fun_sum _ fun i m => (h i m).holo, fun μ B v g d => (Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun i m => (h i m).wt μ B v g d), fun γ c μ B v => Finset.sum_congr rfl fun i m => (h i m).inv γ c μ B v,
    fun s u μ B v => (Finset.sum_congr rfl fun i m => (h i m).index s u μ B v).trans (Finset.mul_sum _ _ _).symm, fun μ B v => by
      choose! C c using fun i m => (h i m).bdd μ B v
      exact ⟨_, fun a b => norm_sum_le_of_le t fun i m => c i m a b⟩⟩
theorem filtered_piece_mul_mem {F F'} (u : F ∈ filtered_piece_le_homogeneous_image D μ₀ Γ) (u' : F' ∈ filtered_piece_le_homogeneous_image D μ₀ Γ) : F * F' ∈ filtered_piece_le_homogeneous_image D μ₀ Γ := by
  classical
  obtain ⟨k, σ, f, a, b⟩ := u
  obtain ⟨k', σ', f', a', b'⟩ := u'
  refine ⟨k + k', (σ ×ˢ σ').image fun p => p.1 + p.2, fun χ B => ∑ p ∈ σ ×ˢ σ' with p.1 + p.2 = χ, f p.1 B * f' p.2 B,
    fun χ c => ⟨transpose_mul_block_diagonal _ fun p m => ?_, fun χ' c' x v => ?_⟩, fun μ B v => ?_⟩
  · obtain ⟨t, rfl⟩ := Finset.mem_filter.1 m
    have g := (a _ (Finset.mem_product.1 t).1).1
    have g' := (a' _ (Finset.mem_product.1 t).2).1
    refine ⟨g.holo.mul g'.holo, fun μ B v q d => by rw [← g.wt μ B v q d, ← g'.wt μ B v q d]; ring,
      fun γ c μ B v => congrArg₂ _ (g.inv γ c μ B v) (g'.inv γ c μ B v), fun s u μ B v => ?_, fun μ B v => ?_⟩
    · rw [g.index s u μ B v, g'.index s u μ B v, show derivation_valuation_bound_mono ℂ (p.1 + p.2) = derivation_valuation_bound_mono ℂ p.1 + derivation_valuation_bound_mono ℂ p.2 from funext fun _ => Rat.cast_add _ _]
      simp only [add_dotProduct, is_admissible_matrix.eval_product_coeff_relation, mul_add, exp_add]; ring
    · obtain ⟨C, c⟩ := g.bdd μ B v
      obtain ⟨C', c'⟩ := g'.bdd μ B v
      exact ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩
  · obtain ⟨p, m, rfl⟩ := Finset.mem_image.1 c
    obtain ⟨q, m', rfl⟩ := Finset.mem_image.1 c'
    rw [Finset.mem_product] at m m'
    rw [add_dotProduct, add_dotProduct, (a _ m.1).2 _ m'.1 x v, (a' _ m.2).2 _ m'.2 x v]
  · rw [Finset.sum_fiberwise_of_maps_to fun p m => Finset.mem_image_of_mem _ m, Finset.sum_product' _ _ fun x y => f x B * f' y B,
      ← Finset.sum_mul_sum, Pi.mul_apply, mul_eq_zero, mul_eq_zero, b μ B v, b' μ B v]

variable (D W) in
def translation_domain_condition : Prop := ∀ s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ)), ∀ x ∈ W, (1 + ad D.L ℂ s) *ᵥ x ∈ W
theorem map_sub_sum_zsmul (c : γ ∈ Γ) (μ) : Eqv D Γ μ (ac γ μ) := ⟨γ, c, 0, zero_mem _, by rw [ad_zero_2, add_zero, mul_one]; rfl⟩
theorem eqv_refl (μ) : Eqv D Γ μ μ := by have := map_sub_sum_zsmul (D := D) Γ.one_mem μ; rwa [matrix_combination_single] at this
theorem subset_lattice_saturation : W ⊆ exists_nsmul_mem_lattice_span ac Γ W := fun x m => ⟨1, one_mem _, x, m, (matrix_combination_single x).symm⟩
theorem orbit_field_eq_lattice_span (h : translation_domain_condition D W) : is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) W = exists_nsmul_mem_lattice_span ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨x, m, γ, c, s, u, e⟩ => ⟨γ, c, _, h s u x m, e.trans (mulVec_mulVec _ _ _).symm⟩, fun ⟨_, c, x, m, e⟩ => ⟨x, m, e ▸ map_sub_sum_zsmul c x⟩⟩
theorem translation_domain_of_invariant (h : is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) W = W) : translation_domain_condition D W := fun s u x m =>
  h.le ⟨x, m, 1, one_mem _, s, u, by rw [show Matrix.map _ _ = _ from matrix_lift_one, one_mul]⟩
theorem subgroup_image_eq_orbit : exists_nsmul_mem_lattice_span (fun γ : Γ => ac γ.1) ⊤ W = exists_nsmul_mem_lattice_span ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, e⟩ => ⟨γ, γ.2, e⟩, fun ⟨γ, c, e⟩ => ⟨⟨γ, c⟩, trivial, e⟩⟩
theorem top_saturation_saturation (l : Λ ≤ Γ) : exists_nsmul_mem_lattice_span ac Γ (exists_nsmul_mem_lattice_span ac Λ W) = exists_nsmul_mem_lattice_span ac Γ W := Subset.antisymm (by
  rintro _ ⟨γ, c, _, ⟨δ, d, x, m, rfl⟩, rfl⟩
  exact ⟨γ * δ, mul_mem c (l d), x, m, (action_mul _ _ _).symm⟩) fun _ ⟨γ, c, x, m, e⟩ => ⟨γ, c, x, subset_lattice_saturation m, e⟩
variable (D U) in
def AbelianUniformizationData_1 : Prop := (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U
theorem specialization_bounds_eq (h : InvariantTensorStabilizer D μ₀ γ) (u : AbelianUniformizationData_1 D U) : ∃ U', AbelianUniformizationData_1 D U' ∧ ac γ '' exists_uniform_specialization_bounds D μ₀ U = exists_uniform_specialization_bounds D μ₀ U' := by
  have e : is_admissible_matrix.rational_span ℂ (U.map (exists_congruent_lift_of_small_coordinates ℚ γ).mulVecLin : Set (complex_coordinate_condition n ℚ)) = (is_admissible_matrix.rational_span ℂ (U : Set (complex_coordinate_condition n ℚ))).map (exists_congruent_lift_of_small_coordinates ℂ γ).mulVecLin := by
    rw [is_admissible_matrix.rational_span, is_admissible_matrix.rational_span, Submodule.map_span, Submodule.map_coe, image_image, image_image]
    exact congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun x => (coordinate_map_equivariant x).symm)
  refine ⟨U.map (exists_congruent_lift_of_small_coordinates ℚ γ).mulVecLin, ⟨?_, fun x m => ⟨x, u.2 m, funext fun i => Rat.cast_injective (α := ℂ) (congrFun
    ((coordinate_map_equivariant x).symm.trans (h.exists_base_coordinates_of_galois_stable_line (mem_invariant_space_of_span (Submodule.subset_span ⟨x, m, rfl⟩)))) i)⟩⟩, Subset.antisymm ?_ fun μ m => ?_⟩
  · rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, u.1 x a y b, (h.rational_matrix_bound_base ℚ).exists_integral_commutator_expansion x y⟩
  · rintro _ ⟨x, m, rfl⟩
    exact ⟨h.pow_mul_mem_of_span_mul_le m.1, e.ge ⟨x, m.2, rfl⟩⟩
  · obtain ⟨x, a, rfl⟩ := e.le m.2
    exact ⟨x, ⟨ac_inv_ac_cancel γ x ▸ h.mem' m.1, a⟩, rfl⟩
theorem lie_102 : Countable (RootCorootAxioms n) := Function.Surjective.countable
  (f := fun s : Finset (complex_coordinate_condition n ℚ) => Submodule.span ℚ (s : Set (complex_coordinate_condition n ℚ))) fun U => IsNoetherian.noetherian U
variable (aut : zilber_pink_height_bound_13) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (p : μ₀ ∈ homogeneous_system_of_integral_extension D)
include aut p
theorem translation_domain_of_specialization (u : AbelianUniformizationData_1 D U) : translation_domain_condition D (exists_uniform_specialization_bounds D μ₀ U) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (mem_invariant_space_of_span c), by
  rw [add_mulVec, one_mulVec]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (toLin' (ad D.L ℂ s)) (is_admissible_matrix.rational_span ℂ (U : Set (complex_coordinate_condition n ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap ((mulVecBilin ℂ ℂ).flip (derivation_valuation_bound_mono ℂ y) ∘ₗ matrix_to_derivation_polynomial D.L ℂ)
    (is_admissible_matrix.rational_span ℂ (U : Set (complex_coordinate_condition n ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  exact Submodule.subset_span ⟨_, u.1 z (u.2 d) y b, (ad_mul_vec_base_change z y).symm⟩⟩
theorem exists_lattice_span_presentation {S} : dyadic_derivation_condition D μ₀ Γ S ↔ ∃ U, AbelianUniformizationData_1 D U ∧ (exists_uniform_specialization_bounds D μ₀ U).Nonempty ∧ S = exists_nsmul_mem_lattice_span ac Γ (exists_uniform_specialization_bounds D μ₀ U) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by rw [orbit_field_eq_lattice_span (translation_domain_of_specialization aut p u)])
include zero_free_polydisc_iff_ring_bifiltration
theorem exists_ring_model_of_galois_rat_func (a : is_arithmetic_subgroup D μ₀ Γ) (b : is_arithmetic_subgroup D μ₀ Λ) (l : Λ ≤ Γ) (nm : ∀ γ, InvariantTensorStabilizer D μ₀ γ → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) :
    SeparatingFormFamily (fun γ : Γ => ac γ.1) (Λ.subgroupOf Γ) (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Λ) (filtered_piece_le_homogeneous_image D μ₀ Γ) := by
  classical
  have cl := (zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Λ b).1
  refine ⟨fun x u => ⟨matrix_combination_single x, fun γ _ => ⟨InvariantTensorStabilizer.pow_mul_mem_of_span_mul_le (a.1 _ γ.2) u, fun δ _ => action_mul _ _ x⟩⟩, ?_, saturation_of_divisor_data.2 ⟨empty_subset _, fun x u _ =>
    ((zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Λ b).2 x u ∅ (empty_subset _) finite_empty fun ⟨_, m, _⟩ => m)⟩, fun Y Z y z =>
      saturation_of_divisor_data.2 ⟨union_subset (saturation_of_divisor_data.1 y).1 (saturation_of_divisor_data.1 z).1, fun x u n =>
        let ⟨_, evr_100, blm_100, def_100⟩ := (saturation_of_divisor_data.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := (saturation_of_divisor_data.1 z).2 x u fun v => n (.inr v)
        ⟨_, filtered_piece_mul_mem evr_100 c1, mul_ne_zero blm_100 c2, fun σ v => mul_eq_zero.2 (v.imp (def_100 σ) (curve_point_vanishing_of_fiber_hypotheses σ))⟩⟩, fun W h γ => ?_,
    fun W h s c x m => ((cl W).1 h).2.le ⟨x, m, map_sub_sum_zsmul c x⟩, fun W => ?_⟩
  · obtain ⟨T, f, t⟩ := b.2
    have := f.to_subtype
    have : Finite (Γ ⧸ Λ.subgroupOf Γ) := .of_surjective (fun t : T => if h : ∃ g : Γ, t.1⁻¹ * g ∈ Λ then h.choose else (1 : Γ)) fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨r, m, e⟩ := t g (a.1 _ g.2)
      have h : ∃ g : Γ, r⁻¹ * g ∈ Λ := ⟨g, e⟩
      exact ⟨⟨r, m⟩, (dif_pos h).trans (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by
        simpa [mul_assoc] using mul_mem (inv_mem h.choose_spec) e)))⟩
    exact Subgroup.finiteIndex_of_finite_quotient
  · have g : InvariantTensorStabilizer D μ₀ γ := a.1 _ γ.2
    obtain ⟨h1, h2⟩ := saturation_of_divisor_data.1 h
    refine saturation_of_divisor_data.2 ⟨forall_mem_image.2 fun x u => g.pow_mul_mem_of_span_mul_le (h1 u), fun x u n => ?_⟩
    obtain ⟨f, evr_100, blm_100, def_100⟩ := h2 _ (g.mem' u) fun v => n ⟨_, v, ac_inv_ac_cancel γ.1⁻¹ x⟩
    exact ⟨_, g.filtered_piece_le_homogeneous_image (fun c d => ((aut _ D μ₀ p).1 _ _ d g).1) (nm _ (a.1 _ γ⁻¹.2)) evr_100, blm_100, forall_mem_image.2 fun y v =>
      (congrArg f (ac_inv_ac_cancel _ y)).trans (def_100 y v)⟩
  · rw [(zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ a).1, cl, subgroup_image_eq_orbit, and_assoc]
    refine and_congr_right fun _ => ⟨fun e => ?_, fun e => (orbit_field_eq_lattice_span (translation_domain_of_invariant e.1)).trans e.2⟩
    have u := translation_domain_of_invariant e
    rw [orbit_field_eq_lattice_span u] at e ⊢
    exact ⟨Subset.antisymm (subset_lattice_saturation.trans ((top_saturation_saturation l).trans e).le) subset_lattice_saturation, e⟩
theorem fin (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (power_growth_estimate_of_le_pow : SiegelGeometry.F.complex_binary_matrix) (le_pow_of_exponent_le : SiegelGeometry.F.zilber_pink_height_bound_8) (sp : analytic_matrix_condition_6) {Γ₀ N} (a₀ : is_arithmetic_subgroup D μ₀ Γ₀) (a : is_arithmetic_subgroup D μ₀ Γ)
    (n0 : SiegelGeometry.F.NoetherianHeightHypotheses (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀)) (symmetric_shear_conjugation : differential_continuity_condition.ControlledDifferentialFactorization.GeneralPosition_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀))
    (o : SiegelGeometry.F.witt_lift_matrix_differential_condition (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀) (dyadic_derivation_condition D μ₀ Γ₀))
    (d : IsGreatest (SiegelGeometry.F.exists_convex_interpolation_data (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀) (prime_quotient_substitution_relations D μ₀)) N) :
    is_admissible_matrix.SmallParameterValuation (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) (dyadic_derivation_condition D μ₀ Γ) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := exists_ring_model_of_galois_rat_func aut zero_free_polydisc_iff_ring_bifiltration p a₀ b (l.trans inf_le_right) nm
  have c' := exists_ring_model_of_galois_rat_func aut zero_free_polydisc_iff_ring_bifiltration p a b (l.trans inf_le_left) nm
  have no := c.algebra_tower_comparison n0.wf n0.bdd
  have mv : ∀ {G}, is_arithmetic_subgroup D μ₀ G → ∀ S, dyadic_derivation_condition D μ₀ Λ S → ∀ γ ∈ (⊤ : Subgroup G), dyadic_derivation_condition D μ₀ Λ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (exists_lattice_span_presentation aut p).1 h
    obtain ⟨U', u', e⟩ := specialization_bounds_eq (g.1 _ γ.2) u
    refine (exists_lattice_span_presentation aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [action_mul, ac_inv_ac_cancel, action_mul]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← action_mul]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', dyadic_derivation_condition D μ₀ G S' ↔ ∃ S, dyadic_derivation_condition D μ₀ Λ S ∧ S' = exists_nsmul_mem_lattice_span (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [exists_lattice_span_presentation aut p, subgroup_image_eq_orbit]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (top_saturation_saturation l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, top_saturation_saturation l]⟩⟩
  have := lie_102 (n := n)
  have mul_vec_eq_zero_of_det_ne_zero := differential_continuity_condition.ControlledDifferentialFactorization.exists_local_analytic_factorization (c.gen n1 no symmetric_shear_conjugation) ((countable_range fun U => is_admissible_matrix.exists_bounded_galois_extension (Eqv D Λ) (exists_uniform_specialization_bounds D μ₀ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp _ D μ₀ p Λ S b) fun x u => by
    let 𝒰 := {U | AbelianUniformizationData_1 D U ∧ x ∈ is_admissible_matrix.rational_span ℂ (U : Set (complex_coordinate_condition n ℚ))}
    have m : x ∈ exists_uniform_specialization_bounds D μ₀ (sInf 𝒰) := ⟨u, mem_rat_span_iff_forall_linear.2 fun φ => Submodule.mem_sInf.2 fun U h => mem_rat_span_iff_forall_linear.1 h.2 φ⟩
    refine ⟨_, ⟨(exists_lattice_span_presentation aut p).2 ⟨sInf 𝒰, ⟨fun y v z w => Submodule.mem_sInf.2 fun U h => h.1.1 y (sInf_le h v) z (sInf_le h w),
      le_sInf fun U h => h.1.2⟩, ⟨x, m⟩, rfl⟩, subset_lattice_saturation m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (exists_lattice_span_presentation aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := specialization_bounds_eq (b.1 _ v) a
    obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono (show sInf 𝒰 ≤ U' from sInf_le ⟨a', (e'.le ⟨y, t, e.symm⟩).2⟩)) t'.2⟩
    exact ⟨δ * γ, mul_mem v' v, z, w, (action_mul _ _ z).symm⟩
  obtain ⟨bracket_quadratic_form_le, -, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := le_pow_of_exponent_le _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (dyadic_derivation_condition D μ₀ Γ) no c'.act c'.definable_of_prime_presentations c'.cl (mv a)
    (up (l.trans inf_le_left)) mul_vec_eq_zero_of_det_ne_zero
  have op := normal_level_polynomial_bound (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) mul_vec_eq_zero_of_det_ne_zero o)
  have hl := fun W h => (((zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) Y → x ∈ Y → is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [differential_continuity_condition.ControlledDifferentialFactorization.interpolation_data_congr c.cl n1 no c.act c.definable_of_prime_presentations (differential_continuity_condition.ControlledDifferentialFactorization.orbit_subset_of_invariant c.act subset_rfl), ← eva_104] at d
  refine ⟨⟨fun x u => ⟨saturation_of_divisor_data.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, map_sub_sum_zsmul (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, eqv_refl x⟩).imp (k y) (k z)⟩, hl, definable_exists_finite_coefficient_data.1, d, definable_exists_finite_coefficient_data.2⟩, op, power_growth_estimate_of_le_pow _ _ _ _ bracket_quadratic_form_le definable_exists_finite_coefficient_data op⟩
  obtain ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := (zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ map_ring_bifiltration_exp_mul_exp x rfl⟩ m).2 F rfl⟩

end ArithmeticMatrix.RationalBoxApproximation
