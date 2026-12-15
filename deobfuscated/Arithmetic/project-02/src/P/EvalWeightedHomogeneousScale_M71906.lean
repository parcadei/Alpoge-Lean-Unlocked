import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.ValuationRestriction_5
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

class BlockMatrixModel {K : Type} [Field K] (W : ValuationSubring K) : Prop where
  h : UniformPolynomialTestHypotheses
  rat : ∀ q : ℚ, (q : K) ∈ W
  alg : IsAlgClosed (ResidueField W)
  char : CharZero (ResidueField W)

attribute [instance] BlockMatrixModel.alg BlockMatrixModel.char

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K}

theorem exists_block_matrix_of_scale_conditions (L : Type) [Field L] [Algebra K L] [Mie_100 K L] (h : UniformPolynomialTestHypotheses) (r : ∀ q : ℚ, (q : K) ∈ W) : BlockMatrixModel W :=
  ⟨h, r, (h.basic K L W r).1, (h.basic K L W r).2.1⟩

theorem valuation_le_iff_inv_mul_mem_comap {U : ValuationSubring L} {x : L} : U.valuation x ≤ 1 ↔ x ∈ U := U.valuation_le_one_iff x

theorem algebra_map_mem_approximation {R : Subring K} {f : L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ preserves_product_and_polynomial_of_approx R f :=
  isIntegral_algebraMap (x := (⟨_, algebra_map_mem_gen_1 h⟩ : gen R {f}))

theorem mem_approximation_ring {R : Subring K} {f : L} : f ∈ preserves_product_and_polynomial_of_approx R f :=
  isIntegral_algebraMap (x := (⟨_, coordinate_mem_generated_field rfl⟩ : gen R {f}))

theorem valuation_algebra_map_lt_one {U : ValuationSubring L} (h : UniformSectionFrameBounds W U) {a : K} :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have := h a⁻¹
  rw [← valuation_le_iff_inv_mul_mem_comap, ← W.valuation_le_one_iff, map_inv₀, map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff]),
    inv_le_one₀ (by simpa [zero_lt_iff])] at this
  rw [← not_le, ← not_le, this]

variable [H : BlockMatrixModel W] {f x y : L} {U U' : ValuationSubring L} {b b' : PolynomialIdentityWitness L W} {V : ValuationExtensionWithFrame L W}

instance (V : ValuationExtensionWithFrame L W) : Mie_100 (ResidueField W) V.extended_coordinate_values := ((H.h.basic K L W H.rat).2.2.1 V).1

theorem period_uniformization_eq (h : TranslatedFrame K V.V x) : Transcendental (ResidueField W) (V.dist_le_of_rare_residue_error x) :=
  (((H.h.basic K L W H.rat).2.2.1 V).2.2.1 x).1 h

theorem uniform_frame_bounds_of_polynomial_identity (b : PolynomialIdentityWitness L W) : UniformSectionFrameBounds W b.ring := ((H.h.basic K L W H.rat).2.2.2.1 b).1

theorem not_translated_frame (b : PolynomialIdentityWitness L W) (x : L) : ¬ TranslatedFrame K b.ring x := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).1

theorem mem_of_valuation_tests : x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) ≤ 1 := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.1

theorem composite_valuation_lt_one_iff : b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.2

theorem valuation_eq_one_iff_residue_unit : b.ring.valuation x = 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_le_iff_inv_mul_mem_comap, mem_of_valuation_tests, ← not_lt (a := b.ring.valuation x), composite_valuation_lt_one_iff,
    ← not_lt (a := b.2.1 _) (b := 1)]
  tauto

variable (W) in
theorem uniform_section_frame_of_valuation (Q : PadicComplexValuation K L) : UniformSectionFrameBounds W (exists_etale_factorization_1 W Q) := ((H.h.basic K L W H.rat).2.2.2.2 Q).1

variable (W) in
theorem not_translated_frame_of_etale_factorization (Q : PadicComplexValuation K L) (x : L) : ¬ TranslatedFrame K (exists_etale_factorization_1 W Q) x := (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).1

theorem mem_etale_factorization_iff {Q : PadicComplexValuation K L} : x ∈ exists_etale_factorization_1 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.1

theorem valuation_lt_one_of_extension_1 {Q : PadicComplexValuation K L} (h : Q.1 x < 1) : (exists_etale_factorization_1 W Q).valuation x < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.2.2 ⟨h.le, by simp [(Q.ev_eq_zero_iff_valuation_lt_one h.le).2 h]⟩

variable (hf : Transcendental K f)
include hf

theorem finite_exceptional_places_2 : (exists_bounded_irreducible_cover W f).Finite := (H.h.closure K L W H.rat f hf).1

include H in
theorem subfield_condition_top : x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f ↔ ∀ Q : PadicComplexValuation K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 :=
  (H.h.closure K L W H.rat f hf).2.2.2.1 x

theorem sum_smul_div_pow_mem : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f ↔ (∀ Q : PadicComplexValuation K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V := by
  rw [← subfield_condition_top (W := W) hf]; exact (H.h.closure K L W H.rat f hf).2.2.2.2.1 x

theorem weighted_log_prime_bound (hV : V ∈ exists_bounded_irreducible_cover W f) (h : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) : x ∈ V.V := ((sum_smul_div_pow_mem hf).1 h).2 V hV

theorem mem_of_uniform_section_bounds (hU : UniformSectionFrameBounds W U) (h : f ∈ U) :
    x ∈ exists_column_choice_for_det_product W f U ↔ ∃ s ∈ preserves_product_and_polynomial_of_approx W.toSubring f, U.valuation s = 1 ∧ s * x ∈ preserves_product_and_polynomial_of_approx W.toSubring f :=
  (H.h.integral_valuation_test K L W H.rat f hf U hU).1 f (.inl rfl) h x

theorem approximation_le_column_bound (hU : UniformSectionFrameBounds W U) (h : f ∈ U) : preserves_product_and_polynomial_of_approx W.toSubring f ≤ exists_column_choice_for_det_product W f U := fun x hx =>
  (mem_of_uniform_section_bounds hf hU h).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩

theorem log_height_le_of_local_bounds (hU : UniformSectionFrameBounds W U) (h : x ∈ exists_column_choice_for_det_product W f U) : x ∈ U := (H.h.integral_valuation_test K L W H.rat f hf U hU).2.2.1 h

theorem inv_mem_of_valuation_eq_one_1 (hU : UniformSectionFrameBounds W U) (h : x ∈ exists_column_choice_for_det_product W f U) (h' : U.valuation x = 1) : x⁻¹ ∈ exists_column_choice_for_det_product W f U :=
  (H.h.integral_valuation_test K L W H.rat f hf U hU).2.2.2.1 x h h'

theorem exists_local_coordinate_inverse (hU : UniformSectionFrameBounds W U) : exists_column_choice_for_det_product W f⁻¹ U = exists_column_choice_for_det_product W f U := (H.h.integral_valuation_test K L W H.rat f hf U hU).2.1

theorem general_position_valuation_estimate (hU : UniformSectionFrameBounds W U) (hU' : UniformSectionFrameBounds W U') (e : exists_column_choice_for_det_product W f U = exists_column_choice_for_det_product W f U') (h : x ∈ exists_column_choice_for_det_product W f U)
    (h' : U.valuation x < 1) : U'.valuation x < 1 :=
  ((((H.h.integral_valuation_test K L W H.rat f hf U hU).2.2.2.2.2.2.2.1 U' hU').1 e) x h).2 h'

theorem sign_product_identity (hU : UniformSectionFrameBounds W U) (hU' : UniformSectionFrameBounds W U') (e : exists_column_choice_for_det_product W f U = exists_column_choice_for_det_product W f U') (h : x ∈ exists_column_choice_for_det_product W f U)
    (h' : U.valuation x = 1) : U'.valuation x = 1 :=
  (valuation_le_iff_inv_mul_mem_comap.2 (log_height_le_of_local_bounds hf hU' (e ▸ h))).antisymm (not_lt.1 fun c => (general_position_valuation_estimate hf hU' hU e.symm (e ▸ h) c).ne h')

theorem mem_of_equal_column_choice (hU : UniformSectionFrameBounds W U) (hU' : UniformSectionFrameBounds W U') (e : exists_column_choice_for_det_product W f U = exists_column_choice_for_det_product W f U') (h : f ∈ U) : f ∈ U' :=
  log_height_le_of_local_bounds hf hU' (e ▸ approximation_le_column_bound hf hU h mem_approximation_ring)

theorem residue_value_le_one (h : f ∈ b.ring) (hx : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) : b.2.1 (b.1.dist_le_of_rare_residue_error x) ≤ 1 :=
  (mem_of_valuation_tests.1 (log_height_le_of_local_bounds hf (uniform_frame_bounds_of_polynomial_identity b) (approximation_le_column_bound hf (uniform_frame_bounds_of_polynomial_identity b) h hx))).2

omit hf in
theorem residue_sub_algebra_map (h : x ∈ V.V) (a : W) :
    V.dist_le_of_rare_residue_error (x - algebraMap K L a) = V.dist_le_of_rare_residue_error x - algebraMap _ _ (residue W a) := by
  rw [V.red_sub h ((V.above _).2 a.2), V.map_algebra_map_eq_algebra_map_residue]

omit hf in
theorem evaluation_commutes_with_aeval (h : x ∈ b.ring) : ∃ a : W, b.ring.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨h1, h2⟩ := mem_of_valuation_tests.1 h
  obtain ⟨a, e⟩ := residue_surjective (b.2.ev (b.1.dist_le_of_rare_residue_error x))
  exact ⟨a, composite_valuation_lt_one_iff.2 ⟨sub_mem h1 ((b.1.above _).2 a.2), by rw [residue_sub_algebra_map h1, e]; exact b.2.from_spec_eval_of_is_affine_open h2⟩⟩

theorem exists_open_evaluation_neighborhood (h : f ∈ b.ring) (e : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f) (hx : x ∈ b.exists_column_choice_for_det_product f) :
    b.2.ev (b.1.dist_le_of_rare_residue_error x) = b'.2.ev (b'.1.dist_le_of_rare_residue_error x) := by
  have m := log_height_le_of_local_bounds hf (uniform_frame_bounds_of_polynomial_identity b) hx
  have m' := log_height_le_of_local_bounds hf (uniform_frame_bounds_of_polynomial_identity b') (show x ∈ b'.exists_column_choice_for_det_product f from e ▸ hx)
  obtain ⟨a, ha⟩ := evaluation_commutes_with_aeval m
  have ha' := general_position_valuation_estimate hf (uniform_frame_bounds_of_polynomial_identity b) (uniform_frame_bounds_of_polynomial_identity b') e
    (sub_mem hx (approximation_le_column_bound hf (uniform_frame_bounds_of_polynomial_identity b) h (algebra_map_mem_approximation a.2))) ha
  have h1 := (composite_valuation_lt_one_iff.1 ha).2
  have h2 := (composite_valuation_lt_one_iff.1 ha').2
  rw [residue_sub_algebra_map (mem_of_valuation_tests.1 m).1] at h1
  rw [residue_sub_algebra_map (mem_of_valuation_tests.1 m').1] at h2
  rw [b.2.eval_eq_quadratic_remainder h1, b'.2.eval_eq_quadratic_remainder h2]

theorem eval_quotient_congr (h : f ∈ b.ring) (e : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f) (hx : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) (hy : y ∈ preserves_product_and_polynomial_of_approx W.toSubring f)
    (hu : b.2.1 (b.1.dist_le_of_rare_residue_error y) = 1) : b.2.ev (b.1.dist_le_of_rare_residue_error x / b.1.dist_le_of_rare_residue_error y) = b'.2.ev (b'.1.dist_le_of_rare_residue_error x / b'.1.dist_le_of_rare_residue_error y) := by
  have x1 := approximation_le_column_bound hf (uniform_frame_bounds_of_polynomial_identity b) h hx
  have mixed_anticommutator_eq_scaled_delta := approximation_le_column_bound hf (uniform_frame_bounds_of_polynomial_identity b) h hy
  have u1 := valuation_eq_one_iff_residue_unit.2 ⟨(mem_of_valuation_tests.1 (log_height_le_of_local_bounds hf (uniform_frame_bounds_of_polynomial_identity b) mixed_anticommutator_eq_scaled_delta)).1, hu⟩
  have mem_subfield_of_algebraic_sequence := (valuation_eq_one_iff_residue_unit.1 (sign_product_identity hf (uniform_frame_bounds_of_polynomial_identity b) (uniform_frame_bounds_of_polynomial_identity b') e mixed_anticommutator_eq_scaled_delta u1)).2
  rw [← b.1.reduction_div_of_unit (mem_of_valuation_tests.1 (log_height_le_of_local_bounds hf (uniform_frame_bounds_of_polynomial_identity b) x1)).1 (b.1.residue_ne_zero_iff_valuation_eq_one.1 fun c => by simp [c] at hu),
    ← b'.1.reduction_div_of_unit (mem_of_valuation_tests.1 (log_height_le_of_local_bounds hf (uniform_frame_bounds_of_polynomial_identity b') (show x ∈ b'.exists_column_choice_for_det_product f from e ▸ x1))).1
      (b'.1.residue_ne_zero_iff_valuation_eq_one.1 fun c => by simp [c] at mem_subfield_of_algebraic_sequence), div_eq_mul_inv]
  exact exists_open_evaluation_neighborhood hf h e (mul_mem x1 (inv_mem_of_valuation_eq_one_1 hf (uniform_frame_bounds_of_polynomial_identity b) mixed_anticommutator_eq_scaled_delta u1))

theorem eval_weighted_homogeneous_scale (x0 : x ≠ 0) (hx : ∀ Q : PadicComplexValuation K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) : ∃ μ : K, μ ≠ 0 ∧
    (∃ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation x = V.V.valuation (algebraMap K L μ)) ∧
      x / algebraMap K L μ ∈ preserves_product_and_polynomial_of_approx W.toSubring f := by
  choose a ha using fun V : ValuationExtensionWithFrame L W => ((H.h.basic K L W H.rat).2.2.1 V).2.1 x
  have a0 (V) : a V ≠ 0 := fun c => x0 (by simpa [c] using ha V)
  obtain ⟨V₀, h₀, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) (finite_exceptional_places_2 (W := W) hf)
    (H.h.closure K L W H.rat f hf).2.1
  refine ⟨a V₀, a0 _, ⟨V₀, h₀, ha _⟩, (sum_smul_div_pow_mem hf).2 ⟨fun Q hQ => ?_, fun V hV => ?_⟩⟩
  · rw [map_div₀, Q.2.2 _ (a0 _), div_one]; exact hx Q hQ
  · rw [← valuation_le_iff_inv_mul_mem_comap, map_div₀, ha, ← map_div₀, ← map_div₀, valuation_le_iff_inv_mul_mem_comap, V.above, ← W.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hm V hV) zero_le

theorem local_height_family_bound (hx : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) (h : ∀ V ∈ exists_bounded_irreducible_cover W f, V.dist_le_of_rare_residue_error x = 0) :
    ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ preserves_product_and_polynomial_of_approx W.toSubring f, x = algebraMap K L μ * r := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp, 0, zero_mem _, by simp⟩
  obtain ⟨μ, mu_ne_zero, ⟨V, hV, e⟩, m⟩ := eval_weighted_homogeneous_scale (W := W) hf x0 ((sum_smul_div_pow_mem hf).1 hx).1
  have := (valuation_algebra_map_lt_one V.above).1 (e ▸ (V.valuation_bound_of_cusp_coeffs (weighted_log_prime_bound hf hV hx)).1 (h V hV))
  exact ⟨⟨μ, (W.valuation_le_one_iff _).1 this.le⟩, this, _, m, (mul_div_cancel₀ _ (by simpa)).symm⟩

end w_arith.UniformTestBounds.ValuationRestriction_5
