import P.CutOutInWeight_M26472
import P.TrdegOfIndependentCoordinatePolynomial_M91825
import P.ExistsFixedTripotentOfIdempotent_M64916

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.IsSaturated_1
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.S Set SiegelGeometry.F
open ArithmeticMatrix.ZeroFreePolydisc (exists_fixed_tripotent_of_idempotent exp_action_zero BoundedCoefficientFamily characters_agree_on_domain characters_agree_of_dot_product mem_invariant_space_of_span abs_add_abs_le_pow_succ complexify_mem_graded eval_add_eq_mul)
open is_admissible_matrix (eval_product_coeff_relation)
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data closed_subset_cone)

section
variable {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} {GermExpressionBound IteratedIdealBounds : Set A → Prop} {c : ℕ}
theorem exists_least_closed_domain (cl : ∀ W, Closed_1 X 𝓖 W → Closed_1 X 𝓕 W) {W} (w : matrix_domain_condition X 𝓕 W) :
    ∃ W', matrix_domain_condition X 𝓖 W' ∧ W ⊆ W' ∧ ∀ Z, Closed_1 X 𝓖 Z → W ⊆ Z → W' ⊆ Z := by
  have k : ∀ Z, Closed_1 X 𝓖 Z → W ⊆ Z → {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} ⊆ Z := by
    rintro _ ⟨T, t, rfl⟩ s x m
    exact ⟨m.1, fun f u => m.2 f ⟨t u, fun y v => (s v).2 f u⟩⟩
  have s : W ⊆ {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} := fun x m => ⟨closed_subset_cone w.1 m, fun f u => u.2 x m⟩
  exact ⟨_, ⟨⟨_, fun _ u => u.1, rfl⟩, w.2.1.mono s, fun Y Z y z u =>
    (w.2.2 Y Z (cl Y y) (cl Z z) (s.trans u)).imp (k Y y) (k Z z)⟩, s, k⟩
theorem iterated_ideal_bounds_induction (cl : ∀ W, Closed_1 X 𝓖 W → Closed_1 X 𝓕 W) (exists_subst_hom_preserving_constant : ∀ W, matrix_domain_condition X 𝓖 W → matrix_domain_condition X 𝓕 W)
    (mollify_support_and_fderiv : ∀ W, matrix_domain_condition X 𝓖 W → dim X 𝓕 W = dim X 𝓖 W + c ∧ BddAbove (exists_convex_interpolation_data X 𝓕 W)) (top : IteratedIdealBounds X)
    (s1 : ∀ S, IteratedIdealBounds S → GermExpressionBound S ∧ matrix_domain_condition X 𝓖 S) (s2 : ∀ S W, GermExpressionBound S → matrix_domain_condition X 𝓖 W → W ⊆ S → IteratedIdealBounds S) {V W} (v : Closed_1 X 𝓖 V)
    (o : domain_pair_condition X 𝓖 IteratedIdealBounds V W) : domain_pair_condition X 𝓕 GermExpressionBound V W := by
  have sd : ∀ Y Y', W ⊆ Y → Y ⊆ Y' → Y' ⊆ X → (∀ Z, Closed_1 X 𝓖 Z → Y ⊆ Z → Y' ⊆ Z) →
      sInf {n | ∃ S, GermExpressionBound S ∧ Y ⊆ S ∧ dim X 𝓕 S = n} = sInf {n | ∃ S, IteratedIdealBounds S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n} + c := fun Y Y' a b x k => by
    obtain ⟨S, p, q, e⟩ := Nat.sInf_mem (s := {n | ∃ S, IteratedIdealBounds S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n}) ⟨_, X, top, x, rfl⟩
    obtain ⟨S', p', q', e'⟩ := Nat.sInf_mem (s := {n | ∃ S, GermExpressionBound S ∧ Y ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, X, (s1 X top).1, b.trans x, rfl⟩
    have t := s2 S' W p' o.1 (a.trans q')
    refine le_antisymm (Nat.sInf_le ⟨S, (s1 S p).1, b.trans q, by rw [(mollify_support_and_fderiv S (s1 S p).2).1, e]⟩) ?_
    rw [← e', (mollify_support_and_fderiv S' (s1 S' t).2).1]
    refine Nat.add_le_add_right (Nat.sInf_le ?_) c
    exact ⟨S', t, k S' (s1 S' t).2.1 q', rfl⟩
  refine ⟨exists_subst_hom_preserving_constant W o.1, o.2.1, fun W' w l m => ?_⟩
  obtain ⟨W'', u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_least_closed_domain cl w
  have := o.2.2 W'' u1 (l.trans_subset mem_subfield_of_algebraic_sequence) (triple_sub_one_mul_eq_zero V v m)
  have d : dim X 𝓕 W' ≤ dim X 𝓕 W'' := csSup_le_csSup' (mollify_support_and_fderiv _ u1).2 (differential_continuity_condition.ControlledDifferentialFactorization.interpolation_data_mono mem_subfield_of_algebraic_sequence)
  unfold SiegelGeometry.F.local_derivation_defect at this ⊢
  rw [sd W W subset_rfl subset_rfl (closed_subset_cone o.1.1) fun _ _ => id, sd W' W'' l.1 mem_subfield_of_algebraic_sequence (closed_subset_cone u1.1) triple_sub_one_mul_eq_zero, (mollify_support_and_fderiv W o.1).1]
  rw [(mollify_support_and_fderiv _ u1).1] at d
  omega
end

variable {n k δ : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ s : complex_coordinate_condition n ℂ} {Γ : Subgroup (matrix_transformation_group n)} {W Y Z S : Set (complex_coordinate_condition n ℂ)} {F : complex_coordinate_condition n ℂ → ℂ}
  {σ : Finset (complex_coordinate_condition n ℚ)} {f : complex_coordinate_condition n ℚ → ArithmeticMatrix.DifferentialGeneratingSystem D μ₀ → ℂ} {B : ArithmeticMatrix.DifferentialGeneratingSystem D μ₀}
abbrev theta_coefficient_1 (D : ApproximateRootTranslations n) : Submodule ℂ (complex_coordinate_condition n ℂ) := is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ))
def homogeneous_triple_comparison (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (Z : Set (complex_coordinate_condition n ℂ)) : Set (complex_coordinate_condition n ℂ) := {μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀ | ∀ s ∈ theta_coefficient_1 D, exists_fixed_tripotent_of_idempotent D (-s) *ᵥ μ ∈ Z}
theorem homogeneous_comparison_subset : homogeneous_triple_comparison D μ₀ Z ⊆ Z := fun μ m => by simpa [exp_action_zero] using m.2 0 (zero_mem _)
theorem subset_homogeneous_triple_comparison (w : W ⊆ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (h : RationalBoxApproximation.translation_domain_condition D W) (l : W ⊆ Z) : W ⊆ homogeneous_triple_comparison D μ₀ Z :=
  fun μ m => ⟨w m, fun _ u => l (h _ (neg_mem u) μ m)⟩
theorem exists_translation_not_mem (m : μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (h : μ ∉ homogeneous_triple_comparison D μ₀ Z) : ∃ s ∈ theta_coefficient_1 D, exists_fixed_tripotent_of_idempotent D (-s) *ᵥ μ ∉ Z := by
  by_contra! h'; exact h ⟨m, h'⟩
theorem projection_inverse_identities {χ} {f : ArithmeticMatrix.DifferentialGeneratingSystem D μ₀ → ℂ} (h : ArithmeticMatrix.IsForm_1 D.box_parametrization_bot μ₀ Γ k χ f) : ArithmeticMatrix.IsForm_1 D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem theta_family_nonvanishing (h : CutOutInWeight_1 D μ₀ Γ δ Z) : CutOutInWeight_1 D.box_parametrization_bot μ₀ Γ δ Z := h.imp fun _ t => ⟨fun _ y =>
  let ⟨k, l, σ, f, p, q⟩ := t.1 y
  ⟨k, l, σ, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1.1, (p χ o).2.1.2, (p χ o).2.1.3, (p χ o).2.1.4, (p χ o).2.1.5⟩, fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, t.2⟩
theorem lie_comparison_of_root_relations (h : μ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D) (u : s ∈ G D ℂ 2) : ad D.L ℂ s *ᵥ μ = s := by
  obtain ⟨J, v, t, h, wed_100, ht, rfl⟩ := h
  have v1 : block_mem_lie_algebra_iff v ∈ G D ℂ 1 := complexify_mem_graded wed_100
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal =
      1 + ad D.L ℂ (block_mem_lie_algebra_iff v) + (2 : ℂ)⁻¹ • (ad D.L ℂ (block_mem_lie_algebra_iff v) * ad D.L ℂ (block_mem_lie_algebra_iff v)) := by
    have a : ofRealHom.mapMatrix (ad D.L ℝ v) = ad D.L ℂ (block_mem_lie_algebra_iff v) := ArithmeticMatrix.S.map_matrix_ad ofRealHom v
    show ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, map_matrix_half_smul, map_pow, a, pow_two]
  have z : ∀ x, ad D.L ℂ s *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff v) *ᵥ x = 0 := fun x => by
    rw [exists_section_derivative_matrix, adjoint_mul_vec_zero u v1, ad_zero_2, zero_mulVec, ad_mul_vec_eq_zero_2 v1 (abs_add_abs_le_pow_succ u x), add_zero]
  have j : ad D.L ℂ s *ᵥ block_mem_lie_algebra_iff J = 0 := by
    have : ∀ x ∈ G D ℝ 2, ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ block_mem_lie_algebra_iff x = 0 := fun x m => by
      have := congrArg (fun y : complex_coordinate_condition n ℝ => ofRealHom ∘ y) (h.2.2.2 x m)
      simp only [RationalBoxApproximation.map_mul_vec_comp_eq_comp_mul_vec, RationalBoxApproximation.map_matrix_ad] at this
      exact this.trans (funext fun _ => ofReal_zero)
    obtain ⟨p, p1, q, bracket_quadratic_form_le, rfl⟩ := ArithmeticMatrix.ZeroFreePolydisc.exists_real_imaginary_decomposition u
    rw [ad_mul_vec_eq_neg_swap, mulVec_add, mulVec_smul, this p p1, this q bracket_quadratic_form_le, smul_zero, add_zero, neg_zero]
  rw [e, show (fun i => -I * J i - D.w i / 2 : complex_coordinate_condition n ℂ) = (-I) • block_mem_lie_algebra_iff J - (2 : ℂ)⁻¹ • derivation_valuation_bound_mono ℂ D.w from funext fun i => by
    simp [block_mem_lie_algebra_iff, ArithmeticMatrix.derivation_valuation_bound_mono, div_eq_inv_mul], ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, ad_mul_vec_eq_zero_of_grade_two u (abs_add_abs_le_pow_succ ht _), add_zero, add_mulVec,
    add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, z, z, smul_zero, add_zero, add_zero,
    mulVec_sub, mulVec_smul, mulVec_smul, j, adjoint_weight_vector u]
  simp [smul_smul]
theorem augmented_inverse_integrality (aut : ArithmeticMatrix.zilber_pink_height_bound_13) (p : μ₀ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D) (h : ArithmeticMatrix.dyadic_derivation_condition D μ₀ Γ S) : ArithmeticMatrix.dyadic_derivation_condition D.box_parametrization_bot μ₀ Γ S :=
  (RationalBoxApproximation.exists_lattice_span_presentation (D := D.box_parametrization_bot) aut p).2 (((RationalBoxApproximation.exists_lattice_span_presentation aut p).1 h).imp fun _ u => ⟨⟨u.1.1, bot_le⟩, u.2⟩)
theorem dyadic_derivation_of_subset (aut : ArithmeticMatrix.zilber_pink_height_bound_13) (p : μ₀ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D) (a : ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ) (h : ArithmeticMatrix.dyadic_derivation_condition D.box_parametrization_bot μ₀ Γ S) (w : RationalBoxApproximation.translation_domain_condition D W) (m : μ ∈ W)
    (d : μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (l : W ⊆ S) : ArithmeticMatrix.dyadic_derivation_condition D μ₀ Γ S := by
  obtain ⟨U, u, t, rfl⟩ := (RationalBoxApproximation.exists_lattice_span_presentation (D := D.box_parametrization_bot) aut p).1 h
  refine (RationalBoxApproximation.exists_lattice_span_presentation aut p).2 ⟨U, ⟨u.1, fun x v => ?_⟩, t, rfl⟩
  have x1 : derivation_valuation_bound_mono ℂ x ∈ theta_coefficient_1 D := Submodule.subset_span ⟨x, v, rfl⟩
  choose γ g y mixed_anticommutator_eq_scaled_delta y2 using fun t : ℂ => l (w _ (Submodule.smul_mem _ t x1) μ m)
  have : Countable (matrix_transformation_group n) := Function.Injective.countable (β := Fin n → Fin n → ℤ) (Units.val_injective (α := transform_compatible n ℤ))
  have : Uncountable ℂ := ofReal_injective.uncountable
  obtain ⟨t, t', e, ne⟩ := Function.not_injective_iff.1 (not_injective_uncountable_countable γ)
  have e2 : (t - t') • derivation_valuation_bound_mono ℂ x = y t - y t' := by
    have k : ∀ t, RationalBoxApproximation.ac (γ t) (y t) = μ + t • derivation_valuation_bound_mono ℂ x := fun t => by
      rw [← y2, add_mulVec, one_mulVec, lie_comparison_of_root_relations (connectedComponentIn_subset _ _ d) (mem_invariant_space_of_span (Submodule.smul_mem _ t x1))]
    have f := RationalBoxApproximation.InvariantTensorStabilizer.exists_base_coordinates_of_galois_stable_line (a.1 _ (inv_mem (g t))) (mem_invariant_space_of_span x1)
    rw [← RationalBoxApproximation.ac_inv_ac_cancel (γ t) (y t), ← RationalBoxApproximation.ac_inv_ac_cancel (γ t') (y t'), k, k, ← e, RationalBoxApproximation.ac, RationalBoxApproximation.ac, ← mulVec_sub, add_sub_add_left_eq_sub,
      ← sub_smul, mulVec_smul, f]
  have deformed_anticommutator : derivation_valuation_bound_mono ℂ x ∈ is_admissible_matrix.rational_span ℂ (U : Set (complex_coordinate_condition n ℚ)) :=
    (Submodule.smul_mem_iff _ (sub_ne_zero.2 ne)).1 (e2 ▸ sub_mem (mixed_anticommutator_eq_scaled_delta t).2 (mixed_anticommutator_eq_scaled_delta t').2)
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have := mem_rat_span_iff_forall_linear.1 deformed_anticommutator φ
  rwa [show φ ∘ derivation_valuation_bound_mono ℂ x = x from funext fun i => LinearMap.congr_fun hφ (x i)] at this

variable (c : BoundedCoefficientFamily D μ₀)
include c
theorem shift (p : ∀ χ ∈ σ, ArithmeticMatrix.IsForm_1 D μ₀ Γ k χ (f χ)) (q : ∀ μ B, ArithmeticMatrix.IntegralDifferentialBasis D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (y : ArithmeticMatrix.IntegralDifferentialBasis D μ₀ μ B) (u : s ∈ theta_coefficient_1 D) : F (exists_fixed_tripotent_of_idempotent D (-s) *ᵥ μ) = 0 ↔ ∑ χ ∈ σ, eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s) * f χ B = 0 :=
  (q _ _ (c.lifted_basis_action (mem_invariant_space_of_span u) y)).trans (Eq.to_iff (congrArg (· = 0) (Finset.sum_congr rfl fun χ v => (p χ v).index s (mem_invariant_space_of_span u) _ _ y)))
theorem split (p : ∀ χ ∈ σ, ArithmeticMatrix.IsForm_1 D μ₀ Γ k χ (f χ)) (q : ∀ μ B, ArithmeticMatrix.IntegralDifferentialBasis D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (m : μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (u : s ∈ theta_coefficient_1 D) (ne : F (exists_fixed_tripotent_of_idempotent D (-s) *ᵥ μ) ≠ 0) : ∃ σ' ⊆ σ, (∀ χ ∈ σ', ∀ χ' ∈ σ', characters_agree_on_domain D χ χ') ∧
      ∃ Φ : complex_coordinate_condition n ℂ → ℂ, (∀ μ B, ArithmeticMatrix.IntegralDifferentialBasis D μ₀ μ B → (Φ μ = 0 ↔ ∑ χ ∈ σ', f χ B = 0)) ∧ Φ μ ≠ 0 ∧
        ∀ μ' ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, (∀ s ∈ theta_coefficient_1 D, F (exists_fixed_tripotent_of_idempotent D (-s) *ᵥ μ') = 0) → Φ μ' = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : complex_coordinate_condition n ℚ → Multiplicative (theta_coefficient_1 D) →* ℂ, ∀ χ s, ψ χ s = eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s.toAdd.1), by simp [eval_product_coeff_relation]⟩, fun s t => by simp [eval_add_eq_mul]⟩, fun _ _ => rfl⟩
  have cont_diff_at_smul_fderiv_apply : ∀ (t : Multiplicative (theta_coefficient_1 D)) B, ∑ χ ∈ σ, eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ t.toAdd.1) * f χ B =
      ∑ j ∈ σ.image ψ, (∑ χ ∈ σ with ψ χ = j, f χ B) * j t := fun t B => by
    rw [← Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ v => by rw [← (Finset.mem_filter.1 v).2, hψ, mul_comm]
  obtain ⟨B, y⟩ := c.ex μ m
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((cont_diff_at_smul_fderiv_apply (.ofAdd ⟨s, u⟩) B).symm.trans_ne (mt (shift c p q y u).2 ne))
  have integral_projection_criterion : ∀ χ ∈ σ.filter (ψ · = j), ∀ χ' ∈ σ.filter (ψ · = j), characters_agree_on_domain D χ χ' := fun χ v χ' v' => characters_agree_of_dot_product fun s u =>
    (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by rw [(Finset.mem_filter.1 v).2.trans (Finset.mem_filter.1 v').2.symm, hψ]; rfl)
  obtain ⟨χ₁, def_101, e1⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, -, a2⟩ := c.filtered_piece_le_homogeneous_image (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = j, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, integral_projection_criterion χ v χ₁ (Finset.mem_filter.2 ⟨def_101, e1⟩)⟩)
  simp only [Finset.sum_apply] at a2
  refine ⟨_, Finset.filter_subset _ _, integral_projection_criterion, Φ, a2, mt (a2 μ B y).1 (left_ne_zero_of_mul ne), fun μ' m' z => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' m'
  refine (a2 μ' B' y').2 (linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B')
    (funext fun t => ?_) _ o)
  rw [Finset.sum_apply]
  exact (cont_diff_at_smul_fderiv_apply t B').symm.trans ((shift c p q y' t.toAdd.2).1 (z _ t.toAdd.2))
theorem closed_arithmetic_comparison (h : Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ) Z) : Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) (homogeneous_triple_comparison D μ₀ Z) :=
  saturation_of_divisor_data.2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := exists_translation_not_mem m z
    obtain ⟨F, ⟨k, σ, f, p, q⟩, blm_100, def_100⟩ := (saturation_of_divisor_data.1 h).2 _ (c.relations_stable_under_action μ m _ (neg_mem (mem_invariant_space_of_span u))) t
    obtain ⟨σ', l, integral_projection_criterion, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => projection_inverse_identities (p χ v).1) q m u blm_100
    exact ⟨Φ, ⟨k, σ', f, fun χ v => ⟨projection_inverse_identities (p χ (l v)).1, integral_projection_criterion χ v⟩, a1⟩, a2, fun μ' m' => a3 μ' m'.1 fun s u => def_100 _ (m'.2 s u)⟩⟩
theorem cut_out_homogeneous_comparison (h : CutOutInWeight_1 D.box_parametrization_bot μ₀ Γ δ Z) : CutOutInWeight_1 D μ₀ Γ δ (homogeneous_triple_comparison D μ₀ Z) :=
  (saturation_of_divisor_data (X := ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (𝓕 := bounded_degree_functions_1 D μ₀ Γ δ)).2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := exists_translation_not_mem m z
    obtain ⟨F, ⟨k, kl, σ, f, p, q⟩, blm_100, def_100⟩ := ((saturation_of_divisor_data (X := ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (𝓕 := bounded_degree_functions_1 D.box_parametrization_bot μ₀ Γ δ)).1 h).2 _
      (c.relations_stable_under_action μ m _ (neg_mem (mem_invariant_space_of_span u))) t
    obtain ⟨σ', l, integral_projection_criterion, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => projection_inverse_identities (p χ v).2.1) q m u blm_100
    exact ⟨Φ, ⟨k, kl, σ', f, fun χ v => ⟨(p χ (l v)).1, projection_inverse_identities (p χ (l v)).2.1, integral_projection_criterion χ v⟩, a1⟩, a2,
      fun μ' m' => a3 μ' m'.1 fun s u => def_100 _ (m'.2 s u)⟩⟩
theorem homogeneous_comparison_union (y : Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ) Y) (z : Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ) Z)
    (m : μ ∈ homogeneous_triple_comparison D μ₀ (Y ∪ Z)) : μ ∈ homogeneous_triple_comparison D μ₀ Y ∪ homogeneous_triple_comparison D μ₀ Z := by
  by_contra h
  obtain ⟨s, u, t⟩ := exists_translation_not_mem m.1 (mt Or.inl h)
  obtain ⟨s', u', t'⟩ := exists_translation_not_mem m.1 (mt Or.inr h)
  obtain ⟨B, b⟩ := c.ex μ m.1
  have L : ∀ t : ℂ, s + t • (s' - s) ∈ theta_coefficient_1 D := fun t => add_mem u (Submodule.smul_mem _ t (sub_mem u' u))
  have k : ∀ {Y}, Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ) Y → ∀ t₀ : ℂ, exists_fixed_tripotent_of_idempotent D (-(s + t₀ • (s' - s))) *ᵥ μ ∉ Y → ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ univ ∧ φ t₀ ≠ 0 ∧ ∀ t, exists_fixed_tripotent_of_idempotent D (-(s + t • (s' - s))) *ᵥ μ ∈ Y → φ t = 0 := fun y t₀ n => by
    obtain ⟨F, ⟨k, σ, f, p, q⟩, blm_100, def_100⟩ := (saturation_of_divisor_data.1 y).2 _ (c.relations_stable_under_action μ m.1 _ (neg_mem (mem_invariant_space_of_span (L t₀)))) n
    have sh := fun t => shift (D := D) c (f := f) (fun χ v => projection_inverse_identities (p χ v).1) q b (L t)
    refine ⟨fun t => ∑ χ ∈ σ, eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ (s + t • (s' - s))) * f χ B, fun t _ => Differentiable.analyticAt ?_ t,
      mt (sh t₀).2 blm_100, fun t v => (sh t).1 (def_100 _ v)⟩
    simp only [eval_product_coeff_relation, dotProduct_add, dotProduct_smul, smul_eq_mul]
    fun_prop
  obtain ⟨φ, a1, a2, a3⟩ := k y 0 (by rwa [zero_smul, add_zero])
  obtain ⟨φ', evr_100, blm_100, def_100⟩ := k z 1 (by rwa [one_smul, add_sub_cancel])
  rcases a1.eq_zero_or_eq_zero_of_mul_eq_zero evr_100 (fun t _ => mul_eq_zero.2 ((m.2 _ (L t)).imp (a3 t) (def_100 t))) isPreconnected_univ
    with o | o
  exacts [a2 (o 0 trivial), blm_100 (o 1 trivial)]
theorem det_valuation_bound_of_submatrix (a : ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ) (w : matrix_domain_condition (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) W) :
    matrix_domain_condition (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ) W :=
  have h := (c.exists_fixed_parametrization a W).1 w.1
  ⟨h.1, w.2.1, fun _ _ y z l => (w.2.2 _ _ (closed_arithmetic_comparison c y) (closed_arithmetic_comparison c z) fun _ m =>
    homogeneous_comparison_union c y z (subset_homogeneous_triple_comparison (closed_subset_cone w.1) (RationalBoxApproximation.translation_domain_of_invariant h.2) l m)).imp (·.trans homogeneous_comparison_subset) (·.trans homogeneous_comparison_subset)⟩

end ArithmeticAlgebra.IsSaturated_1
