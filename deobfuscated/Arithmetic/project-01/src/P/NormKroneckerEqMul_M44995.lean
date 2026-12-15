module

public import P.ExistsResidueSpecialization_M99512
import P.TwoPointTestFunction_M29647
import P.PowMulMemOfSpanMulLe_M01774

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

def galois_weight_type {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace galois_weight_type
variable {p : ℕ}
theorem measurable_const_and_bdd_above (c : ℝ≥0) : Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
def const (c : ℝ≥0) : galois_weight_type (p := p) := ⟨fun _ => c, measurable_const_and_bdd_above c⟩
theorem galois_weight_add_measurable_and_bdd_above (γ γ' : galois_weight_type (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  refine ⟨γ.2.1.add γ'.2.1, C + C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
def add (γ γ' : galois_weight_type (p := p)) : galois_weight_type (p := p) := ⟨_, galois_weight_add_measurable_and_bdd_above γ γ'⟩
theorem scale_root_estimate (c : ℝ≥0) (γ : galois_weight_type (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.const_mul c, c * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) c
def smul (c : ℝ≥0) (γ : galois_weight_type (p := p)) : galois_weight_type (p := p) := ⟨_, scale_root_estimate c γ⟩
theorem galois_weight_pair_relation (γ γ' : galois_weight_type (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.sub γ'.2.1, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hC ⟨μ, hμ, rfl⟩)
def galois_weight_pairing (γ γ' : galois_weight_type (p := p)) : galois_weight_type (p := p) := ⟨_, galois_weight_pair_relation γ γ'⟩
def integral_kernel_3 (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem prime_galois_weight_condition [Fact p.Prime] (γ : galois_weight_type (p := p)) : Measurable (fun μ => (integral_kernel_3 p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (integral_kernel_3 p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, p * C, ?_⟩
  · refine Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
    exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp
      (((hγ.div measurable_id).log.div_const _).ceil)
  · rintro _ ⟨μ, hμ, rfl⟩
    have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
    rw [Real.toNNReal_le_iff_le_coe, integral_kernel_3]
    split_ifs with h
    · exact NNReal.coe_nonneg _
    · have h₁ := LogarithmicBounds.pow_mul_mem_of_span_mul_le hp (lt_of_le_of_ne (γ.1 μ).2 (Ne.symm h)) (one_pos.trans_le hμ.1)
      exact h₁.2.le.trans (mul_le_mul_of_nonneg_left hle (by linarith))
def bounded_sum_nat_ceil [Fact p.Prime] (γ : galois_weight_type (p := p)) : galois_weight_type (p := p) := ⟨_, prime_galois_weight_condition γ⟩
def root_enumeration_certificate_at_scale_1 [Fact p.Prime] (γ : galois_weight_type (p := p)) : galois_weight_type (p := p) := γ.bounded_sum_nat_ceil.galois_weight_pairing (γ.smul ((p + 1) / 2))
def galois_weight_kernel [Fact p.Prime] (γ : galois_weight_type (p := p)) : galois_weight_type (p := p) := (γ.smul ((p + 1) / 2)).galois_weight_pairing γ.bounded_sum_nat_ceil
def galois_weight_expression (γ : galois_weight_type (p := p)) (m : Measure ℝ) : ℝ := ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - integral_kernel_3 p (γ.1 μ) μ) ^ 2 ∂m
end galois_weight_type
def measure_scale_condition (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | galois_weight_type.integral_kernel_3 p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
structure FundamentalIntervalMeasure (X : EquivariantVectorCovectorFamily a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  frame_vanishing_and_independence : galois_weight_type (p := p) → EquivariantVectorCovectorFamily a
  add : ∀ γ γ' h_arg_8510 : galois_weight_type, (∀ μ, h_arg_8510.1 μ = γ.1 μ + γ'.1 μ) → (frame_vanishing_and_independence γ).ScalarRetractionFamily (frame_vanishing_and_independence γ') (frame_vanishing_and_independence h_arg_8510)
  smul : ∀ (c : ℝ≥0) (γ γ' : galois_weight_type), (∀ μ, γ'.1 μ = c * γ.1 μ) → (frame_vanishing_and_independence γ').Eqv (c • frame_vanishing_and_independence γ)
  independent_sum_matrix_estimate : ∀ γ γ', (frame_vanishing_and_independence γ).has_line_deriv_at_pairing (frame_vanishing_and_independence γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (frame_vanishing_and_independence (.const 1)).Eqv X
  indicator_weight_condition : ∀ (I : Set ℝ) (γ : galois_weight_type), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (frame_vanishing_and_independence γ).equivariant_pair_condition
namespace FundamentalIntervalMeasure
open EquivariantVectorCovectorFamily LocalIntegration_2
variable {X : EquivariantVectorCovectorFamily a} (B : FundamentalIntervalMeasure X)
theorem local_sections_of_radial_contraction (γ γ') : theta_transformation_law (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ') := (B.add γ γ' (γ.add γ') fun _ => rfl).1
theorem constant_frame_equiv_smul (l : ℝ≥0) : (B.frame_vanishing_and_independence (.const l)).Eqv (l • X) :=
  eqv_trans (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (frame_smul_equiv B.one l)
theorem aeval_mem_adjoin_of_coeff_mem : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.supp
theorem integral_congr_on_fundamental_interval {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.aeval_mem_adjoin_of_coeff_mem.mono h)
theorem mem_lp_two_of_bounded_on_interval (γ : galois_weight_type (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.aeval_mem_adjoin_of_coeff_mem.mono fun μ hμ => ?_)
  rw [NNReal.norm_eq]
  exact hC ⟨μ, hμ, rfl⟩
theorem int_101 (γ γ' : galois_weight_type (p := p)) : Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.mem_lp_two_of_bounded_on_interval γ).integrable_mul (B.mem_lp_two_of_bounded_on_interval γ')
theorem galois_weight_pair_estimate (s t : ℝ) (γ γ' : galois_weight_type (p := p)) : ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * has_line_deriv_at_pairing (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ) + t ^ 2 * has_line_deriv_at_pairing (B.frame_vanishing_and_independence γ') (B.frame_vanishing_and_independence γ') -
      2 * s * t * has_line_deriv_at_pairing (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ') := by
  have h₁ := (B.int_101 γ γ).const_mul (s ^ 2)
  have h₂ := (B.int_101 γ' γ').const_mul (t ^ 2)
  have h₃ := (B.int_101 γ γ').const_mul (2 * s * t)
  simp only [B.independent_sum_matrix_estimate, ← integral_const_mul]
  rw [← integral_add h₁ h₂]
  exact (B.integral_congr_on_fundamental_interval fun μ _ => by ring).trans (integral_sub (h₁.add h₂) h₃)
theorem integral_sq_sub_eq (γ γ' : galois_weight_type (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    has_line_deriv_at_pairing (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ) + has_line_deriv_at_pairing (B.frame_vanishing_and_independence γ') (B.frame_vanishing_and_independence γ') - 2 * has_line_deriv_at_pairing (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ') := by
  simpa using B.galois_weight_pair_estimate 1 1 γ γ'
theorem frame_dist_sq_eq_integral (γ γ') : dist ((B.frame_vanishing_and_independence γ).f 0) ((B.frame_vanishing_and_independence γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.frame_vanishing_and_independence γ).h 0) ((B.frame_vanishing_and_independence γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [initial_dist_eq (B.local_sections_of_radial_contraction γ γ'), sq_distance_eq_pairing_expansion, integral_sq_sub_eq, and_self]
theorem frame_pair_estimate {γ γ' : galois_weight_type} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ') := by
  refine equivalent_of_pairing_bound (B.local_sections_of_radial_contraction γ γ') (le_of_eq ?_)
  rw [← integral_sq_sub_eq]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem frame_pair_relation {γ γ' h_arg_8510 : galois_weight_type} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_arg_8510.1 μ = γ.1 μ + γ'.1 μ) :
    ScalarRetractionFamily (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ') (B.frame_vanishing_and_independence h_arg_8510) :=
  scalar_retraction_family_congr (B.add γ γ' (γ.add γ') fun _ => rfl) (valuation_transfer_equiv_refl _) (valuation_transfer_equiv_refl _)
    (B.frame_pair_estimate (B.aeval_mem_adjoin_of_coeff_mem.mono fun μ hμ => (h μ hμ).symm))
theorem frame_equiv_smul {c : ℝ≥0} {γ γ' : galois_weight_type} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.frame_vanishing_and_independence γ') (c • B.frame_vanishing_and_independence γ) :=
  eqv_trans (B.frame_pair_estimate (γ' := γ.smul c) (B.aeval_mem_adjoin_of_coeff_mem.mono h)) (B.smul c γ _ fun _ => rfl)
theorem frame_mono {γ γ' : galois_weight_type} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) : Le (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ') :=
  ⟨B.frame_vanishing_and_independence (γ'.galois_weight_pairing γ), B.frame_pair_relation fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def norm_kronecker_eq_mul (γ γ' : galois_weight_type (p := p)) (i : ℕ) : M.F := (B.frame_vanishing_and_independence γ).f i ⊞₂ (B.frame_vanishing_and_independence γ').h i
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem bilinear_form_eq_neg_derivative {A C : EquivariantVectorCovectorFamily a} (h : theta_transformation_law A C) (i : ℕ) : matrix_family_bilinear_form (A.f i) (C.h i) = -has_line_deriv_at_pairing A C := by
  rw [h.theta_pairing_eq_ite (coordinate_functional_condition i) (exponent_ne_zero_1 i), ite_eq_right (by simp)]
theorem kronecker_pair_compatible (γ γ' i) : Mri_100.compatible_ring_filtrations (B.norm_kronecker_eq_mul γ γ' i) (B.norm_kronecker_eq_mul γ' γ i) := by
  have hc := B.local_sections_of_radial_contraction γ γ'
  have adj_100 : ∀ A : EquivariantVectorCovectorFamily a, Mri_100.compatible_ring_filtrations (A.f i) (A.h i) := fun A => A.compatible_pair_of_eval_ne_zero (coordinate_functional_condition i) (by simp)
  rw [Mri_100.compatible_ring_filtrations, norm_kronecker_eq_mul, norm_kronecker_eq_mul, binary_sum_comm ((B.frame_vanishing_and_independence γ').f i)]
  refine (orthogonal_sum_compatibility (adj_100 _).symm (adj_100 _) ?_ ?_).1
  · rw [HomogeneousEliminationData, bilinear_form_eq_neg_derivative hc, hc.bilinear_form_eq_integral_mul (exponent_ne_zero_1 i), neg_add_cancel]
  · rw [HomogeneousEliminationData, hc.pairing_eq_integral_mul (coordinate_functional_condition i), matrix_family_pairing_comm, bilinear_form_eq_neg_derivative hc.symm, pairing_comm_1, add_neg_cancel]
theorem norm_sq_eq_integral_weight_sub_sq (γ γ' i) : isi_100 (B.norm_kronecker_eq_mul γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [norm_kronecker_eq_mul, norm_add_sq_1, residue_model_values_eq _ (exponent_ne_zero_1 i), chart_height_eq _ (coordinate_functional_condition i), bilinear_form_eq_neg_derivative (B.local_sections_of_radial_contraction γ γ'), integral_sq_sub_eq,
    tendsto_self_pairing, tendsto_self_pairing]
  ring
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
private def map_of_equiv_add_smul {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} (Φ : EquivariantVectorCovectorFamily a → EquivariantVectorCovectorFamily b) (eqv : ∀ {A C}, Eqv A C → Eqv (Φ A) (Φ C))
    (sum : ∀ {A C D}, ScalarRetractionFamily A C D → ScalarRetractionFamily (Φ A) (Φ C) (Φ D)) (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (pairing_eq_inner_of_limit : ∀ {A C}, theta_transformation_law A C → has_line_deriv_at_pairing (Φ A) (Φ C) = has_line_deriv_at_pairing A C) (place_outside : ∀ {A}, A.equivariant_pair_condition → (Φ A).equivariant_pair_condition) :
    FundamentalIntervalMeasure (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  frame_vanishing_and_independence γ := Φ (B.frame_vanishing_and_independence γ)
  add γ γ' h_arg_8510 h := sum (B.add γ γ' h_arg_8510 h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  independent_sum_matrix_estimate γ γ' := (pairing_eq_inner_of_limit (B.local_sections_of_radial_contraction γ γ')).trans (B.independent_sum_matrix_estimate γ γ')
  one := eqv B.one
  indicator_weight_condition I γ h := place_outside (B.indicator_weight_condition I γ h)
include hM in
theorem exists_hom_of_period_map (i : AdmissibleActionHom a b) :
    ∃ B' : FundamentalIntervalMeasure (X.coordinate_le_of_le i), B'.m = B.m ∧ ∀ γ, B'.frame_vanishing_and_independence γ = (B.frame_vanishing_and_independence γ).coordinate_le_of_le i :=
  ⟨B.map_of_equiv_add_smul (·.coordinate_le_of_le i) (fun h => ⟨congrArg i.adjoint_sub_eq_smul_imaginary_unit h.1, congrArg i.adjoint_sub_eq_smul_imaginary_unit h.2⟩)
    (fun h => ⟨(transformation_law_reindex_iff i).2 h.1, (congrArg i.adjoint_sub_eq_smul_imaginary_unit h.2.1).trans (map_binary_sum _ _ _ _),
      (congrArg i.adjoint_sub_eq_smul_imaginary_unit h.2.2).trans (map_binary_sum _ _ _ _)⟩)
    (coordinate_map_smul_1 i) (fun _ => map_preserves_bilinear_form_1 _ (i.eta_100 Unit) _ _) (equivariant_pair_coordinate_iff hM i).2, rfl, fun _ => rfl⟩
include hM in
theorem exists_integral_trace_denominator : ∃ B' : FundamentalIntervalMeasure X.exists_dual_coordinate_expansion, B'.m = B.m ∧ ∀ γ, B'.frame_vanishing_and_independence γ = (B.frame_vanishing_and_independence γ).exists_dual_coordinate_expansion :=
  ⟨B.map_of_equiv_add_smul EquivariantVectorCovectorFamily.exists_dual_coordinate_expansion (fun h => ⟨by simpa using h.2, by simpa using h.1⟩)
    (fun h => ⟨h.1.exists_dual_coordinate_expansion, by simpa using h.2.2, by simpa using h.2.1⟩) dual_expansion_smul
    (fun h => by rw [has_line_deriv_at_pairing, derivation_lift_fst, derivation_lift_fst, h.pairing_eq_integral_mul (coordinate_functional_condition 0)]) (equivariant_pair_condition.exists_dual_coordinate_expansion hM), rfl, fun _ => rfl⟩
include hM in
theorem exists_subquotient_order_hom (ι) : ∃ B' : FundamentalIntervalMeasure (X.exists_residue_specialization ι), B'.m = B.m ∧ ∀ γ, B'.frame_vanishing_and_independence γ = (B.frame_vanishing_and_independence γ).exists_residue_specialization ι :=
  ⟨B.map_of_equiv_add_smul (·.exists_residue_specialization ι) (fun h => ⟨by simpa using h.F (exponent_ne_zero_1 _), by simpa using h.H (coordinate_functional_condition _)⟩)
    (fun h => ⟨h.1.exists_residue_specialization ι, by simpa using h.F (exponent_ne_zero_1 _), by simpa using h.H (coordinate_functional_condition _)⟩)
    (fun c A => residue_specialization_smul c A ι) (fun h => by rw [has_line_deriv_at_pairing, residue_mul_basis_eq_sum, residue_mul_basis_eq_sum, h.bilinear_form_eq_integral_mul (exponent_ne_zero_1 _)])
    (fun h => h.exists_residue_specialization hM ι), rfl, fun _ => rfl⟩
def map (i : AdmissibleActionHom a b) : FundamentalIntervalMeasure (X.coordinate_le_of_le i) := (B.exists_hom_of_period_map hM i).choose
def exists_dual_coordinate_expansion : FundamentalIntervalMeasure X.exists_dual_coordinate_expansion := (B.exists_integral_trace_denominator hM).choose
def exists_residue_specialization (ι : ℕ ↪ ℕ) : FundamentalIntervalMeasure (X.exists_residue_specialization ι) := (B.exists_subquotient_order_hom hM ι).choose
@[simp] theorem map_preserves_index (i : AdmissibleActionHom a b) : (B.map hM i).m = B.m := (B.exists_hom_of_period_map hM i).choose_spec.1
@[simp] theorem frame_coordinate_commutes (i : AdmissibleActionHom a b) (γ) : (B.map hM i).frame_vanishing_and_independence γ = (B.frame_vanishing_and_independence γ).coordinate_le_of_le i :=
  (B.exists_hom_of_period_map hM i).choose_spec.2 γ
@[simp] theorem dual_expansion_dimension : (B.exists_dual_coordinate_expansion hM).m = B.m := (B.exists_integral_trace_denominator hM).choose_spec.1
@[simp] theorem dual_expansion_commutes_with_frame (γ) : (B.exists_dual_coordinate_expansion hM).frame_vanishing_and_independence γ = (B.frame_vanishing_and_independence γ).exists_dual_coordinate_expansion := (B.exists_integral_trace_denominator hM).choose_spec.2 γ
@[simp] theorem specialization_measure_eq (ι) : (B.exists_residue_specialization hM ι).m = B.m := (B.exists_subquotient_order_hom hM ι).choose_spec.1
@[simp] theorem frame_reindex_eq (ι γ) : (B.exists_residue_specialization hM ι).frame_vanishing_and_independence γ = (B.frame_vanishing_and_independence γ).exists_residue_specialization ι := (B.exists_subquotient_order_hom hM ι).choose_spec.2 γ
end FundamentalIntervalMeasure

end Ari_102.PrimeLocalAnalysis
