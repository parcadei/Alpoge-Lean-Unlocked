import P.ExistsAdjoinCoeffsOfValuationCover_M40905
import P.MemThetaLevelOneIff_M94991
import P.ExistsUniformValuationBoundOfIsAlgebra_M56808
import P.EvalWeightedHomogeneousScale_M40370
import P.OneMatrixAction_M12715
import P.AlgebraicIndependentOfAdjoinEqTop_M38827
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101 SiegelGeometry.scalar_extension_condition_1 MvPolynomial
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses isi_100 BoundedCentralizerWitness differential_anticommutes_with_action Int compatible_level_coordinates bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {γ : matrix_transformation_group D.n} {l t : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {B k Y : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ}

theorem filtered_section_one_iff : FilteredRationalSection D Γ 1 k f ↔ f ∈ D.affine_pullback_mem ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f y := by
  simp only [FilteredRationalSection, polynomial_differentiation_condition_1.dist_le_of_observable_family_close, mem_theta_level_one_iff_1, mul_one, one_mul, forall_const]; rfl
theorem algebraic_adjoin_of_dimension_gap (h : γ ∈ D.norm_kronecker_eq_mul 3) : real_matrix_condition D.L D.y₀ γ := (((canonical_heights D 3).1 γ).1 h).1
theorem sum_imaginary_smul_eq (h : γ ∈ D.norm_kronecker_eq_mul 3) : D.OrderedFamilyIso D (pairing_condition_of_abs_det_le γ) := (canonical_heights D 3).2 γ (algebraic_adjoin_of_dimension_gap h)
theorem induced_action_eq_arithmetic_action (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : aeval_eq_zero_iff_of_prime_relation (pairing_condition_of_abs_det_le γ) y = arithmeticAction_1 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem coordinate_map_mul_vec (γ δ : matrix_transformation_group D.n) : pairing_condition_of_abs_det_le (γ * δ) = pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le δ := lift_mul_eq_lift_add γ δ
theorem inverse_factor_mul_eq_one (γ : matrix_transformation_group D.n) : pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le γ⁻¹ = 1 ∧ pairing_condition_of_abs_det_le γ⁻¹ * pairing_condition_of_abs_det_le γ = 1 := lift_mul_inv_and_inv_mul γ
theorem rational_action_mul {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : complex_coordinate_condition c ℝ) : aeval_eq_zero_iff_of_prime_relation (α * β) y = aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation β y) :=
  (congrArg (· *ᵥ y) (matrix_transform_mul_1 α β)).trans (mulVec_mulVec y _ _).symm
theorem action_mem_conjugate_level (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : arithmeticAction_1 γ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹)) := ⟨matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap h) m.1, by
  change aeval_eq_zero_iff_of_prime_relation _ _ = _
  rw [← induced_action_eq_arithmetic_action, ← rational_action_mul, mul_assoc, (inverse_factor_mul_eq_one γ).2, mul_one, rational_action_mul, show aeval_eq_zero_iff_of_prime_relation l y = y from m.2]⟩
theorem germ_bound_arithmetic_action (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : GermExpressionBound D B y) : GermExpressionBound D B (arithmeticAction_1 γ y) := by
  simpa only [one_pow, mul_one, induced_action_eq_arithmetic_action] using germ_expression_bound_transform (sum_imaginary_smul_eq h) (aeval_mul_pow_mem_int_range _) ((congrArg (rational_matrix_bound_2 1) (inv_eq_right_inv (inverse_factor_mul_eq_one γ).1)).mpr (aeval_mul_pow_mem_int_range γ⁻¹.1)) m
theorem affine_lie_morphism_conj (gp : prime_power_residue_ring) (split_frame_polynomial_bound : differential_integrality_property) (s : valuative_differential_condition D) (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : AffineLieMorphism D B t l) : AffineLieMorphism D B t (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((canonical_heights D 3).1 γ).1 h).2
  have := split_frame_polynomial_bound D _ 1 s (sum_imaginary_smul_eq h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [pairing_condition_of_abs_det_le, Matrix.one_apply, this])
  exact ⟨pairing_condition_of_abs_det_le γ * α, ⟨ordered_family_iso_mul_1 (sum_imaginary_smul_eq h) a1, (congrArg (· ∈ BoundedCentralizerWitness D) (matrix_transform_mul_1 (pairing_condition_of_abs_det_le γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ det_den_mul_1 (aeval_mul_pow_mem_int_range _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (pairing_condition_of_abs_det_le γ⁻¹), (inverse_factor_mul_eq_one γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem affine_lie_morphism_mono_1 {B' : ℕ} (m : AffineLieMorphism D B t l) (h : B ≤ B') : AffineLieMorphism D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, matrix_condition_mono a.1.2.2 h⟩, a.2⟩
def theta_locus_cardinality_criterion : Prop := local_section_map_property fun c D X _ t => ∀ Γ Y B, Sig_100 D Γ Y → ∃ s : Finset (transform_compatible D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, AffineLieMorphism D B (t i) l → (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)).Nonempty ∧ (∃ γ ∈ Γ, pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, AffineLieMorphism D B (t i) (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹)
theorem mem_of_iterate_smul_relation (gp : prime_power_residue_ring) (split_frame_polynomial_bound : differential_integrality_property) (lie_102 : intermediate_field_valuation_extension_property) (analytic_condition_of_finset : wronskian_bounded_approximation) (pushout_pushout : integral_differentiability_condition) : theta_locus_cardinality_criterion := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := pushout_pushout D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := analytic_condition_of_finset n, lie_102 n
  obtain ⟨c, hc⟩ : Int_100 fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, exists_rational_intertwiner_of_weight_vanishing, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, shifted_commutator_sandwich_eq_zero, -, k⟩ := k i
  obtain ⟨ist_101, -, ite_101⟩ := k B l m
  have x : ∃ x, x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := m.elim fun α a => ⟨aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation ι y₀), a.1.1.2.2.2 _ exists_rational_intertwiner_of_weight_vanishing.1, by
    change aeval_eq_zero_iff_of_prime_relation _ _ = _
    rw [← rational_action_mul l, a.2, rational_action_mul, shifted_commutator_sandwich_eq_zero]⟩
  obtain ⟨y₁, mixed_anticommutator_eq_scaled_delta, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ ist_101 ite_101 x.choose_spec
  obtain ⟨γ, g, q, bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := s2 l y₁ ist_101 (matrix_condition_mono ite_101 (by omega)) mixed_anticommutator_eq_scaled_delta.2 (wronskian_valuation_bounds_mono y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, bracket_quadratic_form_le, by rw [← definable_formula_exists_arrays, mul_assoc, (inverse_factor_mul_eq_one γ).1, mul_one]⟩⟩,
    fun γ g => affine_lie_morphism_conj gp split_frame_polynomial_bound s (L.1 g) m⟩
theorem weighted_value_action_invariant (cn : smooth_continuity_condition_2) (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : y ∈ D.X) (e : g (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f y) :
    isi_100 D k g (arithmeticAction_1 γ y) = isi_100 D k f y := by
  rw [isi_100, isi_100, e, ← (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem minimal_relation_of_independent_eval (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (D : IsHypersurfacePresentation) : D.root_algebra_compatibility D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_derivation_residue_set_top : D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀ = D.X) ▸
  (count_le_succ_height_mul_pi D ⊤ _ ⟨exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩).2.2.2.2.2.2.2.1
theorem exists_differential_index_succ (s : valuative_differential_condition D) : ∃ e, differential_anticommutes_with_action D = e + 1 := Nat.exists_eq_succ_of_ne_zero fun z => s.1 (eq_zero_of_ad_eq_zero D.mem (by
  have := finrank_residue_inf_plane (D := D) (U := ⊤) ⟨exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
  rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, (eq_top_iff.2 fun _ _ => mem_derivation_residue_set_top : derivation_residue_set ⊤ = ⊤), top_inf_eq, show Module.finrank ℝ (D.pp D.y₀) / 2 = 0 from z] at this
  exact toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 this))))
theorem differential_index_le_dimension : differential_anticommutes_with_action D ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
theorem aeval_substitution_eq_aeval_bind {κ A : Type} (s : A → κ → ℂ) (P : MvPolynomial κ ℂ) (y : A) : aeval (fun i y => s y i) P y = eval (s y) P :=
  comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) y) P
theorem eval_mem_weight_filtration {κ A : Type} (S : Subalgebra ℂ (A → ℂ)) {s : A → κ → ℂ} (h : ∀ i, (s · i) ∈ S) (P : MvPolynomial κ ℂ) :
    (fun y => eval (s y) P) ∈ S := funext (aeval_substitution_eq_aeval_bind s P) ▸ eval₂_mem (fun _ _ => S.algebraMap_mem _) h

variable (D Γ)
def exists_residue_specialization : (complex_coordinate_condition D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1
def complex_function_subalgebra : Subalgebra ℂ (D.X → ℂ) := (intertwining_condition D).map (exists_residue_specialization D)
def block_sum_equiv (k : ℕ) : Submodule ℂ (complex_function_subalgebra D) where
  carrier := {g | ∀ γ ∈ Γ, ∀ y y' : D.X, y'.1 = arithmeticAction_1 γ y → g.1 y' = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * g.1 y}
  add_mem' a b γ m y y' e := (congrArg₂ (· + ·) (a γ m y y' e) (b γ m y y' e)).trans (mul_add _ _ _).symm
  zero_mem' _ _ _ _ _ := (mul_zero _).symm
  smul_mem' c _ a γ m y y' e := (congrArg (c * ·) (a γ m y y' e)).trans (mul_left_comm _ _ _)
instance : AddCommGroup (block_sum_equiv D Γ k) := (block_sum_equiv D Γ k).addCommGroup
instance : Module.Free ℂ (block_sum_equiv D Γ k) := Module.Free.of_divisionRing ℂ _
variable {D Γ}
def mk (h : FilteredRationalSection D Γ 1 k f) : complex_function_subalgebra D := ⟨exists_residue_specialization D f, f, (filtered_section_one_iff.1 h).1, rfl⟩
theorem adjoin_root_mem_change_basis (h : FilteredRationalSection D Γ 1 k f) : mk h ∈ block_sum_equiv D Γ k := fun γ m y y' e => (congrArg f e).trans ((filtered_section_one_iff.1 h).2 γ m y y.2)
theorem exists_section_of_mem (L : Γ ≤ D.norm_kronecker_eq_mul 3) {g : complex_function_subalgebra D} (h : g ∈ block_sum_equiv D Γ k) : ∃ (f : _) (s : FilteredRationalSection D Γ 1 k f), g = mk s := by
  obtain ⟨_, f, m, rfl⟩ := g
  exact ⟨f, filtered_section_one_iff.2 ⟨m, fun γ a y b => h γ a ⟨y, b⟩ ⟨_, matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (L a)) b⟩ rfl⟩, rfl⟩
theorem graded_block_mul_mem {a b : ℕ} {x z : complex_function_subalgebra D} (p : x ∈ block_sum_equiv D Γ a) (q : z ∈ block_sum_equiv D Γ b) : x * z ∈ block_sum_equiv D Γ (a + b) := fun γ m y y' e =>
  (congrArg₂ (· * ·) (p γ m y y' e) (q γ m y y' e)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)
theorem prime_quotient_substitution_relations (i : D.root_algebra_compatibility D.X) : IsDomain (complex_function_subalgebra D) := by
  haveI : Nonempty D.X := ⟨⟨_, exists_bounded_polynomial_coefficients⟩⟩
  haveI : NoZeroDivisors (complex_function_subalgebra D) := ⟨by
    rintro ⟨_, f, a, rfl⟩ ⟨_, g, b, rfl⟩ h
    exact (i f g a.1 b.1 fun y m => congrFun (congrArg Subtype.val h) ⟨y, m⟩).imp
      (fun z => Subtype.ext (funext fun y => z y y.2)) fun z => Subtype.ext (funext fun y => z y y.2)⟩
  exact NoZeroDivisors.to_isDomain _
theorem finite_and_finrank_le_of_independent (L : Γ ≤ D.norm_kronecker_eq_mul 3) {N : ℕ} (h : ∀ j (f : Fin j → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, FilteredRationalSection D Γ 1 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ N) : Module.Finite ℂ (block_sum_equiv D Γ k) ∧ Module.finrank ℂ (block_sum_equiv D Γ k) ≤ N := by
  have : Module.rank ℂ (block_sum_equiv D Γ k) ≤ N := rank_le fun s i => by
    choose f p q using fun j => exists_section_of_mem L (s.equivFin.symm j).1.2
    refine h _ f p ?_
    convert (i.comp _ s.equivFin.symm.injective).map' ((complex_function_subalgebra D).val.toLinearMap ∘ₗ (block_sum_equiv D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => (congrArg Subtype.val (q j)).symm
  exact ⟨Module.rank_lt_aleph0_iff.1 (this.trans_lt (Cardinal.natCast_lt_aleph0)), Module.finrank_le_of_rank_le this⟩
theorem exists_independent_section_coordinates (L : Γ ≤ D.norm_kronecker_eq_mul 3) {r : ℕ} (b : Module.Basis (Fin r) ℂ (block_sum_equiv D Γ k)) : ∃ z : complex_coordinate_condition D.n ℝ → Fin r → ℂ,
    Span D D.X (FilteredRationalSection D Γ 1 k) z ∧ LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ ∀ i (y : D.X), z y i = (b i).1.1 y := by
  choose f p q using fun j => exists_section_of_mem L (b j).2
  have e : ∀ i (y : D.X), f i y = (b i).1.1 y := fun i y => (congrFun (congrArg Subtype.val (q i)) y).symm
  refine ⟨fun y i => f i y, ⟨p, fun g m => ⟨b.repr ⟨_, adjoin_root_mem_change_basis m⟩, fun y a => ?_⟩⟩, ?_, e⟩
  · have := congrArg (fun x : block_sum_equiv D Γ k => x.1.1 ⟨y, a⟩) (b.sum_repr ⟨_, adjoin_root_mem_change_basis m⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, ← e] at this
    exact this.symm
  · convert b.linearIndependent.map' ((complex_function_subalgebra D).val.toLinearMap ∘ₗ (block_sum_equiv D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => funext (e j)
def prime_power_condition_of_eigenvalue_bound (y : D.X) : complex_function_subalgebra D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (complex_function_subalgebra D).val
theorem comp_aeval_eq_eval {κ : Type} {s : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ i, FilteredRationalSection D Γ 1 k (s · i)) (y : D.X) :
    (prime_power_condition_of_eigenvalue_bound y).toRingHom.comp (aeval fun i => mk (h i)).toRingHom = eval (s y) :=
  RingHom.ext fun P => comp_aeval_apply _ (prime_power_condition_of_eigenvalue_bound y) P
theorem g_of_lefschetz_and_symmetric_operators {e w Δ : ℕ} {s : complex_coordinate_condition D.n ℝ → Fin (e + 1) → ℂ} (L : Γ ≤ D.norm_kronecker_eq_mul 3) (wei_121 : 0 < w) (h : ∀ i, FilteredRationalSection D Γ 1 w (s · i)) (ist_101 : compatible_level_coordinates D.X s)
    (ite_101 : ∀ k f, FilteredRationalSection D Γ 1 (w * k) f → Int D.X Set.univ k f s) (d : ∀ k j (f : Fin j → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, FilteredRationalSection D Γ 1 k (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ Δ * (k + 1) ^ e) : PairedRepresentationBounds (block_sum_equiv D Γ) (fun i => mk (h i)) w Δ where
  one _ _ _ _ _ := by simp
  mul := graded_block_mul_mem
  mem := ⟨wei_121, fun i => adjoin_root_mem_change_basis (h i)⟩
  ind j P p z := ist_101 j P p fun y m => (RingHom.congr_fun (comp_aeval_eq_eval h ⟨y, m⟩) P).symm.trans ((congrArg (prime_power_condition_of_eigenvalue_bound _) z).trans (map_zero _))
  dim k := finite_and_finrank_le_of_independent L (d k)
  int k g m := by
    obtain ⟨f, q, rfl⟩ := exists_section_of_mem L m
    obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := ite_101 k f q
    exact ⟨P, p1, fun m => (p2 m).1, Subtype.ext (funext fun y => (Polynomial.hom_eval₂ P _ (prime_power_condition_of_eigenvalue_bound y).toRingHom _).trans
      (by rw [comp_aeval_eq_eval]; exact projection_eq_of_bracket_eq_zero y y.2))⟩
end finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
