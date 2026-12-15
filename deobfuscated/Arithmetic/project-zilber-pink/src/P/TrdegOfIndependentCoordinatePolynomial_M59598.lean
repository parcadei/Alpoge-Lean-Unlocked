import P.ValuationOfLieReduction_M18732
import P.ExistsUniformTraceBound_M07346
import P.ToRealMul_M53340

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {t : upper_half_plane_relation g ℝ} {τ τ' : WittCoordinateLift g}

def PeriodGrowthBounds (ε : ℝ) (t : upper_half_plane_relation g ℝ) : Prop := 0 < ε ∧ (-(J (Fin g) ℝ * t) - ε • 1).PosSemidef
def matrix_period_relation (t : upper_half_plane_relation g ℝ) (τ : WittCoordinateLift g) : Prop := τ ∈ exi_130 g ∧ complex_of_rooted_direction_system τ * t = t * complex_of_rooted_direction_system τ

theorem sum_vanishes_iff_on_uniqueness_sets {A B : upper_half_plane_relation g ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (Y : upper_half_plane_relation g ℝ) :
    0 ≤ (Yᵀ * A * Y * B).trace ∧ (A.PosDef → (Yᵀ * A * Y * B).trace = 0 → Y = 0) := by
  obtain ⟨R, rfl⟩ := IntegralMatrixLattices.local_implicit_function_estimate B hB
  rw [show (Yᵀ * A * Y * (Rᵀ * R)).trace = ((Y * Rᵀ)ᵀ * A * (Y * Rᵀ)).trace by
    rw [← mul_assoc, trace_mul_comm, transpose_mul, transpose_transpose]; simp only [mul_assoc]]
  exact ⟨(hA.conjTranspose_mul_mul_same (Y * Rᵀ)).trace_nonneg, fun h e => hB.isUnit.mul_right_cancel (by
    rw [← mul_assoc, eq_zero_of_trace_transpose_mul_self h e, zero_mul, zero_mul])⟩

theorem flat_condition_transpose (A : upper_half_plane_relation g ℝ) (ε : ℝ) : (J (Fin g) ℝ)ᴴ * (-(J (Fin g) ℝ * A) - ε • 1) * J (Fin g) ℝ = -(A * J (Fin g) ℝ) - ε • 1 := by
  rw [conjTranspose_eq_transpose_of_trivial, J_transpose]
  simp [mul_sub, add_mul, ← mul_assoc, J_squared, sub_eq_add_neg, mul_add]

theorem pos_def_neg_mul_symplectic {A : upper_half_plane_relation g ℝ} (h : (-(J (Fin g) ℝ * A)).PosDef) : (-(A * J (Fin g) ℝ)).PosDef := by
  have := flat_condition_transpose A 0
  simp only [zero_smul, sub_zero] at this
  exact this ▸ h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)))

theorem PeriodGrowthBounds.localized_indicator_weight_sub_eq {ε : ℝ} (h : PeriodGrowthBounds ε t) : (-(J (Fin g) ℝ * t)).PosDef := by
  simpa using PosDef.posSemidef_add h.2 (PosDef.one.smul h.1)

theorem PeriodGrowthBounds.map_aeval_eq_zero_of_ker_le {ε : ℝ} (h : PeriodGrowthBounds ε t) : PlaceSpecialization t := by
  have := h.localized_indicator_weight_sub_eq.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg] at this
  rw [PlaceSpecialization, this, neg_add_cancel]

theorem prime_quotient_substitution_relations {A : upper_half_plane_relation g ℝ} (hs : Aᵀ = A) {a ε : ℝ} (h : ∀ i j, |A i j| ≤ a) (hε : Fintype.card (power_series_order_ideal g) * a ≤ ε) :
    (A + ε • 1).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨by simp [IsHermitian, hs], fun x => ?_⟩
  have h1 : ∑ i, ∑ j, -(a / 2 * (x i * x i) + a / 2 * (x j * x j)) ≤ x ⬝ᵥ A *ᵥ x := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (mul_self_nonneg (x i + x j)),
      mul_nonneg (sub_nonneg.2 this.2) (mul_self_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at h1
  have h2 : 0 ≤ ∑ i, x i * x i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [show x ⬝ᵥ x = ∑ i, x i * x i from rfl]
  linarith [mul_le_mul_of_nonneg_right hε h2]

theorem abs_mul_symplectic_le {A : upper_half_plane_relation g ℝ} {a : ℝ} (h : ∀ i j, |A i j| ≤ a) (i j) : |(J (Fin g) ℝ * A) i j| ≤ a ∧ |(A * J (Fin g) ℝ) i j| ≤ a := by
  constructor
  · rcases i with i | i <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _
  · rcases j with j | j <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _

theorem PeriodGrowthBounds.add {ε δ a : ℝ} (h : PeriodGrowthBounds (ε + δ) t) (h0 : 0 < ε) {u : upper_half_plane_relation g ℝ} (hu : PlaceSpecialization u) (ha : ∀ i j, |u i j| ≤ a)
    (hδ : Fintype.card (power_series_order_ideal g) * a ≤ δ) : PeriodGrowthBounds ε (t + u) := by
  refine ⟨h0, ?_⟩
  convert h.2.add (prime_quotient_substitution_relations (A := -(J (Fin g) ℝ * u)) (by
    rw [transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg, eq_neg_of_add_eq_zero_left hu])
    (fun i j => (abs_neg _).trans_le (abs_mul_symplectic_le ha i j).1) hδ) using 1
  rw [mul_add]
  module

theorem PeriodGrowthBounds.conv {ε δ a b : ℝ} {u : upper_half_plane_relation g ℝ} (h : PeriodGrowthBounds ε t) (h' : PeriodGrowthBounds δ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < a + b) :
    PeriodGrowthBounds (a * ε + b * δ) (a • t + b • u) := by
  refine ⟨by nlinarith [h.1, h'.1, mul_nonneg ha h.1.le, mul_nonneg hb h'.1.le, mul_pos e (mul_pos h.1 h'.1),
    mul_nonneg ha (mul_self_nonneg ε), mul_nonneg hb (mul_self_nonneg δ)], ?_⟩
  convert (h.2.smul ha).add (h'.2.smul hb) using 1
  rw [mul_add, mul_smul_comm, mul_smul_comm]
  module

theorem continuous_at_period_matrix {α : Type} [TopologicalSpace α] {a b : α → Matrix (Fin g) (Fin g) ℝ} (ha : Continuous a)
    (hb : Continuous b) {x : α} (u : IsUnit (b x).det) :
    ContinuousAt (fun x => (a x * (b x)⁻¹).map ofReal + I • (b x)⁻¹.map ofReal) x := by
  have c1 : ContinuousAt (fun x => (b x)⁻¹) x :=
    (continuousAt_matrix_inv (b x) (NormedRing.inverse_continuousAt u.unit)).comp hb.continuousAt
  have c2 : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map ofReal := continuous_id.matrix_map continuous_ofReal
  exact (c2.continuousAt.comp (ha.continuousAt.mul c1)).add ((c2.continuousAt.comp c1).const_smul I)

variable (h1 : coefficientNorm_1)
include h1

theorem period_growth_bounds_inv (h : τ ∈ exi_130 g) {a c : ℝ} (ha : ∀ i j, |complex_of_rooted_direction_system τ i j| ≤ a) (c0 : 0 < c)
    (hc : Fintype.card (power_series_order_ideal g) * a ≤ c) : PeriodGrowthBounds c⁻¹ (complex_of_rooted_direction_system τ) := by
  obtain ⟨derivation_coordinate_eq_sum, -, tensor_valuation_bound, -⟩ := (h1 g).1 τ h
  have p := pos_def_neg_mul_symplectic tensor_valuation_bound
  have s : (complex_of_rooted_direction_system τ * J (Fin g) ℝ)ᵀ = complex_of_rooted_direction_system τ * J (Fin g) ℝ := neg_injective p.1.eq
  have e : finite_type_of_open_fiber_point τ * (complex_of_rooted_direction_system τ * J (Fin g) ℝ) = -1 := by
    rw [finite_type_of_open_fiber_point]; linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ - J (Fin g) ℝ * derivation_coordinate_eq_sum * J (Fin g) ℝ
  have e' : complex_of_rooted_direction_system τ * J (Fin g) ℝ * finite_type_of_open_fiber_point τ = -1 := by rw [mul_assoc, symplectic_matrix_mul, derivation_coordinate_eq_sum]
  refine ⟨inv_pos.2 c0, ?_⟩
  convert ((p.posSemidef.conjTranspose_mul_mul_same (finite_type_of_open_fiber_point τ - c⁻¹ • 1)).add
    ((prime_quotient_substitution_relations s (fun i j => (abs_mul_symplectic_le ha i j).2) hc).smul (mul_self_nonneg c⁻¹))) using 1
  rw [conjTranspose_sub, tensor_valuation_bound.1.eq, conjTranspose_smul, conjTranspose_one, star_trivial, ← finite_type_of_open_fiber_point]
  simp only [sub_mul, mul_sub, mul_neg, neg_mul, e, e', smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
    smul_smul, inv_mul_cancel_right₀ c0.ne']
  module

theorem exists_field_with_factorial_unit {ε : ℝ} (h : PeriodGrowthBounds ε t) (f : matrix_period_relation t τ) {A : upper_half_plane_relation g ℝ} (hA : A * t = t * A) : complex_of_rooted_direction_system τ * A = A * complex_of_rooted_direction_system τ := by
  obtain ⟨derivation_coordinate_eq_sum, -, tensor_valuation_bound, -⟩ := (h1 g).1 τ f.1
  have a := sum_vanishes_iff_on_uniqueness_sets h.localized_indicator_weight_sub_eq.posSemidef (pos_def_neg_mul_symplectic tensor_valuation_bound) (complex_of_rooted_direction_system τ * A - A * complex_of_rooted_direction_system τ)
  have b := sum_vanishes_iff_on_uniqueness_sets tensor_valuation_bound.posSemidef (pos_def_neg_mul_symplectic h.localized_indicator_weight_sub_eq) (complex_of_rooted_direction_system τ * A - A * complex_of_rooted_direction_system τ)
  refine sub_eq_zero.1 (a.2 h.localized_indicator_weight_sub_eq (le_antisymm (le_of_le_of_eq (le_add_of_nonneg_right b.1) ?_) a.1))
  rw [← trace_add, finite_type_of_open_fiber_point, ← trace_zero (power_series_order_ideal g) ℝ]
  generalize (complex_of_rooted_direction_system τ * A - A * complex_of_rooted_direction_system τ)ᵀ = Z
  congr 1
  linear_combination (norm := noncomm_ring) Z * J (Fin g) ℝ * (derivation_coordinate_eq_sum * A * t - t * A * derivation_coordinate_eq_sum - hA - f.2 * A * complex_of_rooted_direction_system τ -
    complex_of_rooted_direction_system τ * hA * complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ * A * f.2) * J (Fin g) ℝ

theorem eq_of_valuation_equality (h : τ ∈ exi_130 g) (h' : τ' ∈ exi_130 g) (k : complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ' = complex_of_rooted_direction_system τ' * complex_of_rooted_direction_system τ) : τ' = τ := by
  obtain ⟨derivation_coordinate_eq_sum, -, deriv_eq_sub_base_value, -⟩ := (h1 g).1 τ h
  obtain ⟨tensor_valuation_bound, -, coordinate_ratio_bound, -⟩ := (h1 g).1 τ' h'
  refine (h1 g).2.1 h' h ((deriv_eq_sub_base_value.add coordinate_ratio_bound).isUnit.mul_left_cancel ?_)
  rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (derivation_coordinate_eq_sum - tensor_valuation_bound - k)

theorem valuation_comparison_of_local_agreement (ht : PlaceSpecialization t) (f : matrix_period_relation t τ) : 2 * |(complex_of_rooted_direction_system τ * t).trace| ≤ Fintype.card (power_series_order_ideal g) - (t * t).trace := by
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, -⟩ := (h1 g).1 τ f.1
  have k : ∀ u : upper_half_plane_relation g ℝ, PlaceSpecialization u → complex_of_rooted_direction_system τ * u = u * complex_of_rooted_direction_system τ → 2 * (complex_of_rooted_direction_system τ * u).trace ≤ Fintype.card (power_series_order_ideal g) - (u * u).trace :=
    fun u (hu : _ = _) e => by
      have := (sum_vanishes_iff_on_uniqueness_sets tensor_valuation_bound.posSemidef (pos_def_neg_mul_symplectic tensor_valuation_bound) (complex_of_rooted_direction_system τ + u)).1
      rw [PlaceSpecialization] at deriv_eq_sub_base_value
      rw [show (complex_of_rooted_direction_system τ + u)ᵀ * finite_type_of_open_fiber_point τ * (complex_of_rooted_direction_system τ + u) * -(complex_of_rooted_direction_system τ * J (Fin g) ℝ) = J (Fin g) ℝ * (complex_of_rooted_direction_system τ * u + complex_of_rooted_direction_system τ * u - 1 + u * u) * J (Fin g) ℝ by
        rw [finite_type_of_open_fiber_point, transpose_add]
        linear_combination (norm := noncomm_ring) (deriv_eq_sub_base_value + hu) * complex_of_rooted_direction_system τ * (complex_of_rooted_direction_system τ + u) * complex_of_rooted_direction_system τ * J (Fin g) ℝ +
          J (Fin g) ℝ * (derivation_coordinate_eq_sum - e - (complex_of_rooted_direction_system τ + u) * (derivation_coordinate_eq_sum * complex_of_rooted_direction_system τ + e * complex_of_rooted_direction_system τ + u * derivation_coordinate_eq_sum)) * J (Fin g) ℝ,
        trace_mul_comm, ← mul_assoc, J_squared] at this
      simp only [neg_mul, one_mul, trace_neg, trace_add, trace_sub, trace_one] at this
      linarith
  have a := k t ht f.2
  have b := k (-t) (by rw [PlaceSpecialization, transpose_neg, neg_mul, mul_neg, ← neg_add, show _ = _ from ht, neg_zero]) (by simp [f.2])
  simp only [mul_neg, neg_mul, neg_neg, trace_neg] at b
  cases abs_cases (complex_of_rooted_direction_system τ * t).trace <;> linarith

theorem PeriodGrowthBounds.trdeg_of_independent_coordinate_polynomials {ε : ℝ} (h : PeriodGrowthBounds ε t) (f : τ ∈ exi_130 g) : ε * (finite_type_of_open_fiber_point τ).trace ≤ (-(t * complex_of_rooted_direction_system τ)).trace := by
  have := (sum_vanishes_iff_on_uniqueness_sets (flat_condition_transpose t ε ▸ h.2.conjTranspose_mul_mul_same _) ((h1 g).1 τ f).2.2.1 1).1
  rwa [transpose_one, one_mul, mul_one, sub_mul, neg_mul, mul_assoc, symplectic_matrix_mul, smul_mul_assoc, one_mul, trace_sub,
    trace_smul, sub_nonneg] at this

theorem PeriodGrowthBounds.norm_sq_mul_pow_le_sum_of_squares {ε : ℝ} (h : PeriodGrowthBounds ε t) (f : matrix_period_relation t τ) :
    2 * (ε * (finite_type_of_open_fiber_point τ).trace) ≤ Fintype.card (power_series_order_ideal g) - (t * t).trace := by
  have := h.trdeg_of_independent_coordinate_polynomials h1 f.1
  rw [← f.2, trace_neg] at this
  linarith [valuation_comparison_of_local_agreement h1 h.map_aeval_eq_zero_of_ker_le f, neg_abs_le (complex_of_rooted_direction_system τ * t).trace]

theorem exists_finite_valuation_cover_2 (b : ℝ) : IsCompact {τ ∈ exi_130 g | (finite_type_of_open_fiber_point τ).trace ≤ b} := by
  let K : Set (upper_half_plane_relation g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧ J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ Q.trace ≤ b}
  have hK : IsCompact K := (isCompact_Icc (a := -b) (b := b)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and (isClosed_le (by fun_prop) continuous_const)))
    fun Q hQ i j => abs_le.1 ((residue_bound_le_log_mean_abs (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2)
  have k : ∀ Q ∈ K, ∃ τ ∈ exi_130 g, finite_type_of_open_fiber_point τ = Q := fun Q hQ =>
    (surjective_aeval_of_presentation_equiv (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1).imp fun τ h =>
      ⟨h.1, by simp [finite_type_of_open_fiber_point, h.2, ← mul_assoc, J_squared]⟩
  let y : upper_half_plane_relation g ℝ → Matrix (Fin g) (Fin g) ℝ := fun Q => (J (Fin g) ℝ * Q).toBlocks₂₁⁻¹
  let φ : upper_half_plane_relation g ℝ × Matrix (Fin g) (Fin g) ℝ → WittCoordinateLift g := fun p =>
    ((J (Fin g) ℝ * p.1).toBlocks₁₁ * p.2).map ofReal + I • p.2.map ofReal
  have u : ∀ τ ∈ exi_130 g, IsUnit (τ.map im).det := fun τ h => (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have e : ∀ τ ∈ exi_130 g, φ (finite_type_of_open_fiber_point τ, y (finite_type_of_open_fiber_point τ)) = τ := fun τ h => by
    simp only [φ, y, symplectic_matrix_mul, complex_of_rooted_direction_system, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ (u τ h),
      nonsing_inv_mul_cancel_right _ _ (u τ h)]
    ext i j
    simp [mul_comm I]
  have c : ∀ a b : Fin g → power_series_order_ideal g, Continuous fun Q : upper_half_plane_relation g ℝ => (J (Fin g) ℝ * Q).submatrix a b := fun a b => by fun_prop
  convert hK.image_of_continuousOn (f := fun Q => φ (Q, y Q)) fun Q hQ => ContinuousAt.continuousWithinAt ?_
  · ext τ
    refine ⟨fun h => ⟨_, ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ h.1).2.2.1.posSemidef,
      by rw [symplectic_matrix_mul, ((h1 g).1 τ h.1).1], h.2⟩, e τ h.1⟩, ?_⟩
    rintro ⟨Q, hQ, rfl⟩
    obtain ⟨τ, h, rfl⟩ := k Q hQ
    simp only [e τ h]
    exact ⟨h, hQ.2.2⟩
  · obtain ⟨τ, h, rfl⟩ := k Q hQ
    have c1 : Continuous fun Q : upper_half_plane_relation g ℝ => (J (Fin g) ℝ * Q).toBlocks₁₁ := c .inl .inl
    have c2 : Continuous fun Q : upper_half_plane_relation g ℝ => (J (Fin g) ℝ * Q).toBlocks₂₁ := c .inr .inl
    refine continuous_at_period_matrix c1 c2 ?_
    rw [symplectic_matrix_mul, complex_of_rooted_direction_system, toBlocks_fromBlocks₂₁]
    exact isUnit_nonsing_inv_det _ (u τ h)

theorem period_condition_iff_matrix_vanishes (h : τ ∈ exi_130 g) : matrix_period_relation t τ ↔ derivation_to_triples τ * t.map ofReal * stacked_period_matrix τ = 0 := by
  obtain ⟨-, deriv_eq_sub_base_value, -, -, h_loc_22924⟩ := (h1 g).1 τ h
  have a : (complex_of_rooted_direction_system τ).map ofReal * stacked_period_matrix τ = I • stacked_period_matrix τ := (h_loc_22924 _).2 rfl
  have mm : ∀ A B : upper_half_plane_relation g ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal := fun A B =>
    Matrix.map_mul (f := ofRealHom)
  refine ⟨fun f => ?_, fun e => ⟨h, ?_⟩⟩
  · have b : derivation_to_triples τ = (stacked_period_matrix τ)ᵀ * (J (Fin g) ℝ).map ofReal := by
      rw [show (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ from Matrix.map_J _ ofRealHom]
      simp [derivation_to_triples, stacked_period_matrix, J, transpose_fromRows, h.1.eq, fromCols_mul_fromBlocks]
    have c : derivation_to_triples τ * (complex_of_rooted_direction_system τ).map ofReal = -I • derivation_to_triples τ := by
      rw [b, Matrix.mul_assoc, ← mm, eq_neg_of_add_eq_zero_right deriv_eq_sub_base_value, Matrix.map_neg _ ofReal_neg, mm, Matrix.mul_neg,
        ← Matrix.mul_assoc, transpose_map, ← transpose_mul, a, transpose_smul, Matrix.smul_mul, neg_smul]
    have := congrArg (fun A : upper_half_plane_relation g ℝ => derivation_to_triples τ * A.map ofReal * stacked_period_matrix τ) f.2
    simp only [mm, ← Matrix.mul_assoc, c] at this
    rw [Matrix.mul_assoc _ ((complex_of_rooted_direction_system τ).map ofReal), a, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, neg_smul,
      neg_eq_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
    exact this.resolve_left (by simp)
  · rw [Matrix.mul_assoc, ← fromRows_toRows (_ * stacked_period_matrix τ), derivation_to_triples, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at e
    have b : t.map ofReal * stacked_period_matrix τ = stacked_period_matrix τ * (t.map ofReal * stacked_period_matrix τ).toRows₂ := by
      nth_rw 2 [stacked_period_matrix]
      rw [fromRows_mul, ← e, Matrix.one_mul, fromRows_toRows]
    refine sub_eq_zero.1 (add_eq_left.1 ((h_loc_22924 _).1 (show _ * stacked_period_matrix τ = I • stacked_period_matrix τ from ?_)))
    rw [Matrix.map_add _ ofReal_add, Matrix.map_sub _ ofReal_sub, mm, mm, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, a, Matrix.mul_smul, b, ← Matrix.mul_assoc, a, Matrix.smul_mul, sub_self,
      add_zero]

theorem lie_residue_comparison (abv_100 : mv_polynomial_continuity_condition) (h7 : PadicLieComparison) (h_loc_9582 : continuous_polynomial_bound) {𝔫 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔫 τ)
    (hm : ∀ τ' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ, (-(t * complex_of_rooted_direction_system τ)).trace ≤ (-(t * complex_of_rooted_direction_system τ')).trace) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ derivation_residue_set 𝔫)
    (ha : complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0) : 0 ≤ (t * (complex_of_rooted_direction_system τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, le_one_sub_inv_mul⟩ := abv_100 g τ h.1
  obtain ⟨-, evr_100, blm_100, def_100⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := evr_100 Y ha (specialization_of_upper_half_plane h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ scaled_ball_mean_le_integral τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp le_one_sub_inv_mul fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have curve_point_vanishing_of_fiber_hypotheses := ge_of_tendsto (((by fun_prop : Continuous fun A : upper_half_plane_relation g ℝ =>
    (t * (complex_of_rooted_direction_system τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr tendsto_inv_pow_at_top_zero
    have d1 := hm _ ((h_loc_9582 g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((def_100 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (blm_100 _ hr).1
    rw [show siegel_transition_matrix τ ((r : ℂ) • s) = r • Y by
      rw [← s2, siegel_transition_matrix, siegel_transition_matrix, hermitian_pairing_eq_twice_norm_sq, hermitian_pairing_eq_twice_norm_sq, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [Function.comp_apply] at d1 ⊢
    generalize complex_of_rooted_direction_system (translate_witt_lift τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = complex_of_rooted_direction_system τ - r • (complex_of_rooted_direction_system τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) tendsto_inv_pow_at_top_zero)
  rw [mul_add, trace_add] at curve_point_vanishing_of_fiber_hypotheses
  linarith

theorem exists_continuous_matrix_representative (h5 : lie_trace_nondegeneracy) (abv_100 : mv_polynomial_continuity_condition) (h7 : PadicLieComparison) (h_loc_9582 : continuous_polynomial_bound) (h_loc_102 : polynomial_continuity_condition_17) {𝔫 : Lie g} (h : lie_subspace_compatible 𝔫 τ) {ε : ℝ}
    (c : PeriodGrowthBounds ε t) (ht : t ∈ derivation_residue_set 𝔫) : ∃ τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ, matrix_period_relation t τ₁ := by
  have K := exists_finite_valuation_cover_2 (g := g) h1 ((-(t * complex_of_rooted_direction_system τ)).trace / ε)
  have cc := (h1 g).2.2.1.mono (Set.sep_subset _ fun τ' => (finite_type_of_open_fiber_point τ').trace ≤ (-(t * complex_of_rooted_direction_system τ)).trace / ε)
  have hm : ∀ τ' ∈ exi_130 g, (-(t * complex_of_rooted_direction_system τ')).trace ≤ (-(t * complex_of_rooted_direction_system τ)).trace → (finite_type_of_open_fiber_point τ').trace ≤ _ := fun τ' a b =>
    (le_div_iff₀' c.1).2 ((c.trdeg_of_independent_coordinate_polynomials h1 a).trans b)
  obtain ⟨τ₁, m1, m0⟩ := (K.of_isClosed_subset (cc.preimage_isClosed_of_isClosed K.isClosed
    ((derivation_residue_set 𝔫).closed_of_finiteDimensional.preimage (continuous_sub_right (complex_of_rooted_direction_system τ)))) Set.inter_subset_left).exists_isMinOn
    ⟨τ, ⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩ (f := fun τ => (-(t * complex_of_rooted_direction_system τ)).trace)
    ((by fun_prop : Continuous fun A : upper_half_plane_relation g ℝ => (-(t * A)).trace).comp_continuousOn (cc.mono Set.inter_subset_left))
  have dot_product_singleton_words : ∀ τ' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ, (-(t * complex_of_rooted_direction_system τ₁)).trace ≤ (-(t * complex_of_rooted_direction_system τ')).trace := fun τ' h' => (le_total _ _).elim
    (fun a => m0 ⟨⟨h'.1, hm τ' h'.1 a⟩, h'.2⟩) (le_trans (m0 ⟨⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩))
  obtain ⟨n1, e, -⟩ := (h_loc_102 g 𝔫 τ h).2.1 τ₁ ⟨m1.1.1, m1.2⟩
  rw [← e] at dot_product_singleton_words
  obtain ⟨derivation_coordinate_eq_sum, -⟩ := (h1 g).1 τ₁ n1.1
  have ana_103 : ∀ B, complex_of_rooted_direction_system τ₁ * (complex_of_rooted_direction_system τ₁ * B - B * complex_of_rooted_direction_system τ₁) + (complex_of_rooted_direction_system τ₁ * B - B * complex_of_rooted_direction_system τ₁) * complex_of_rooted_direction_system τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) derivation_coordinate_eq_sum * B - B * derivation_coordinate_eq_sum
  have mul_106 : ∀ Y ∈ derivation_residue_set 𝔫, complex_of_rooted_direction_system τ₁ * Y + Y * complex_of_rooted_direction_system τ₁ = 0 → (t * Y).trace = 0 := fun Y hY ha => by
    have e : complex_of_rooted_direction_system τ₁ * (complex_of_rooted_direction_system τ₁ * Y - Y * complex_of_rooted_direction_system τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) derivation_coordinate_eq_sum * (Y + Y) - complex_of_rooted_direction_system τ₁ * ha
    have c1 := lie_residue_comparison h1 abv_100 h7 h_loc_9582 n1 dot_product_singleton_words (ad_stable_of_generators n1 hY) (ana_103 Y)
    have c2 := lie_residue_comparison h1 abv_100 h7 h_loc_9582 n1 dot_product_singleton_words (neg_mem (ad_stable_of_generators n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, ana_103, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith

  exact ⟨τ₁, ⟨m1.1.1, m1.2⟩, n1.1, (sub_eq_zero.1 ((h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (ad_stable_of_generators n1 ht))
    fun Z int_109 => by rw [trace_commutator_mul, mul_106 _ (ad_stable_of_generators n1 int_109) (ana_103 Z)])).symm⟩

end SiegelGeometry.finite_place_chordal_distance_properties.T
