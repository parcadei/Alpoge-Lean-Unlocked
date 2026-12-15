module

public import P.PolynomialAtlasHypotheses_M31764

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.IntegrableFunctions_4

theorem pi_with_density {ι : Type} [Fintype ι] {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (f : ι → E → ℝ) (h₀ : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Integrable (f i) μ) :
    (Measure.pi fun i => μ.withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi fun _ : ι => μ).withDensity fun ω => ENNReal.ofReal (∏ i, f i (ω i)) := by
  have : ∀ i, IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f i x)) := fun i =>
    isFiniteMeasure_withDensity_ofReal (hf i).2
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun ω : ι → E => ∏ i, f i (ω i)) (Measure.pi fun i => μ.restrict (s i)) :=
    Integrable.fintype_prod fun i => (hf i).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω => Finset.prod_nonneg fun i _ => h₀ i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h₀ i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hf i).restrict (.of_forall (h₀ i))]

variable {B : Type} [Fintype B]

def integral_kernel_2 (i : ℕ) (κ : ℝ) (u : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.1 * gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.2
def vanishing_of_torsion_vanishing (j : B → ℕ) (κ : ℝ) (ω : Ari_100 B) : ℝ := ∏ β, integral_kernel_2 (j β) κ (ω β)

theorem index_scale_positive (i : ℕ) {κ : ℝ} (hκ : 0 < κ) : 0 < ((i : ℝ) + 1) * κ := by positivity

theorem inner_product_matrix_criterion (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) :
    admissible_polynomial_family_estimate j κ = (volume : Measure (Ari_100 B)).withDensity fun ω => ENNReal.ofReal (vanishing_of_torsion_vanishing j κ ω) := by
  have eva_108 : ∀ i : ℕ, ((i + 1) * κ).toNNReal ≠ 0 := fun i => (Real.toNNReal_pos.2 (index_scale_positive i hκ)).ne'
  have h₁ : ∀ i : ℕ, (gaussianReal 0 ((i + 1) * κ).toNNReal).prod (gaussianReal 0 ((i + 1) * κ).toNNReal) =
      (volume : Measure (ℝ × ℝ)).withDensity fun u => ENNReal.ofReal (integral_kernel_2 i κ u) := fun i => by
    rw [gaussianReal_of_var_ne_zero _ (eva_108 i),
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), Measure.volume_eq_prod]
    congr 1
    funext u
    rw [integral_kernel_2, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    rfl
  unfold admissible_polynomial_family_estimate
  simp only [h₁]
  refine pi_with_density volume (fun β => integral_kernel_2 (j β) κ)
    (fun β u => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)) fun β => ?_
  exact (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _)

theorem gaussian_density_formula (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) :
    integral_kernel_2 i κ u = (2 * Real.pi * ((i + 1) * κ))⁻¹ * Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ))) := by
  have wed_100 := index_scale_positive i hκ
  have hpos : 0 ≤ 2 * Real.pi * ((i + 1) * κ) := by positivity
  simp only [integral_kernel_2, gaussianPDFReal, Real.coe_toNNReal _ wed_100.le, sub_zero]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hpos, ← Real.exp_add]
  congr 2
  ring

theorem kernel_value_pos (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) : 0 < integral_kernel_2 i κ u := by
  rw [gaussian_density_formula i hκ]
  positivity

theorem scale_variance_eq_div_sq (i : ℕ) {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    integral_kernel_2 i (σ ^ 2) (A * σ, 0) = integral_kernel_2 i 1 (A, 0) / σ ^ 2 := by
  rw [gaussian_density_formula i (by positivity), gaussian_density_formula i one_pos]
  have h : -((A * σ) ^ 2 + (0 : ℝ) ^ 2) / (2 * ((i + 1) * σ ^ 2)) = -(A ^ 2 + (0 : ℝ) ^ 2) / (2 * ((i + 1) * 1)) := by
    field_simp
    ring
  simp only [h]
  field_simp

theorem exists_small_real_perturbation (i : ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hA : 0 ≤ A)
    (hAN : A * N = ε * κ) (hN : N ^ 2 ≤ ε ^ 2 * κ) {u : ℝ × ℝ} (h₁ : |u.1 - A| ≤ 4 * N) (h₂ : |u.2| ≤ 4 * N) :
    ∃ t, |t| ≤ 5 * ε ∧ integral_kernel_2 i κ u = integral_kernel_2 i κ (A, 0) * Real.exp t := by
  have wed_100 := index_scale_positive i hκ
  refine ⟨-(u.1 ^ 2 - A ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ)), ?_, ?_⟩
  · have hN₀ : 0 ≤ 4 * N := (abs_nonneg _).trans h₁
    have e₁ : (u.1 - A) ^ 2 ≤ (4 * N) ^ 2 := sq_le_sq' (abs_le.1 h₁).1 (abs_le.1 h₁).2
    have e₂ : u.2 ^ 2 ≤ (4 * N) ^ 2 := sq_le_sq' (abs_le.1 h₂).1 (abs_le.1 h₂).2
    have e₃ : A * (u.1 - A) ≤ A * (4 * N) := mul_le_mul_of_nonneg_left (abs_le.1 h₁).2 hA
    have e₄ : A * -(4 * N) ≤ A * (u.1 - A) := mul_le_mul_of_nonneg_left (abs_le.1 h₁).1 hA
    have e₅ : ε ^ 2 * κ ≤ 1 / 100 * (ε * κ) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hε' (by positivity)
    have e₆ : ε * κ ≤ ε * ((i + 1) * κ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hκ.le (by simp)) hε.le
    have e₇ : 0 < ε * κ := by positivity
    rw [abs_div, abs_neg, abs_of_pos (mul_pos two_pos wed_100), div_le_iff₀ (mul_pos two_pos wed_100), abs_le]
    constructor
    · nlinarith [sq_nonneg (u.1 - A), sq_nonneg u.2]
    · nlinarith
  · rw [gaussian_density_formula i hκ, gaussian_density_formula i hκ, mul_assoc _ _ (Real.exp _), ← Real.exp_add]
    congr 2
    simp only
    ring

theorem arithmetic_family_local_bound (j : B → ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hA : 0 ≤ A) (hAN : A * N = ε * κ) (hN : N ^ 2 ≤ ε ^ 2 * κ)
    {ω : Ari_100 B} (h : ∀ β, |(ω β).1 - A| ≤ 4 * N ∧ |(ω β).2| ≤ 4 * N) :
    |vanishing_of_torsion_vanishing j κ ω - vanishing_of_torsion_vanishing j κ fun _ => (A, 0)| ≤ 10 * Fintype.card B * ε * vanishing_of_torsion_vanishing j κ fun _ => (A, 0) := by
  have hb : (0 : ℝ) ≤ Fintype.card B * ε := by positivity
  choose t ht hd using fun β => exists_small_real_perturbation (j β) hκ hε (by nlinarith) hA hAN hN (h β).1 (h β).2
  have hsum : |∑ β, t β| ≤ Fintype.card B * (5 * ε) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun β _ => ht β
  have hpos : 0 < vanishing_of_torsion_vanishing j κ fun _ => (A, 0) := Finset.prod_pos fun β _ => kernel_value_pos _ hκ _
  have heq : vanishing_of_torsion_vanishing j κ ω = (vanishing_of_torsion_vanishing j κ fun _ => (A, 0)) * Real.exp (∑ β, t β) := by
    simp only [vanishing_of_torsion_vanishing, hd, Finset.prod_mul_distrib, Real.exp_sum]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := Real.abs_exp_sub_one_le (x := ∑ β, t β) (by nlinarith)
  rw [heq, ← mul_sub_one, abs_mul, abs_of_pos hpos, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hpos.le

theorem measure_error_le (j : B → ℕ) {κ ϱ η : ℝ} (hκ : 0 < κ) {S : Set (Ari_100 B)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (h : ∀ ω ∈ S, |vanishing_of_torsion_vanishing j κ ω - ϱ| ≤ η) :
    |(admissible_polynomial_family_estimate j κ).real S - ϱ * volume.real S| ≤ η * volume.real S := by
  have hmeas : Measurable (vanishing_of_torsion_vanishing j κ) := by
    unfold vanishing_of_torsion_vanishing integral_kernel_2
    fun_prop
  have h₀ : ∀ ω, 0 ≤ vanishing_of_torsion_vanishing j κ ω := fun ω => Finset.prod_nonneg fun β _ => (kernel_value_pos _ hκ _).le
  have hc : ∀ c : ℝ, IntegrableOn (fun _ => c) S volume := fun c => integrableOn_const hfin
  have hint : IntegrableOn (vanishing_of_torsion_vanishing j κ) S volume :=
    Measure.integrableOn_of_bounded (M := η + |ϱ|) hfin hmeas.aestronglyMeasurable
      ((ae_restrict_iff' hS).2 (.of_forall fun ω hω => by
        have := abs_sub_abs_le_abs_sub (vanishing_of_torsion_vanishing j κ ω) ϱ
        have := h ω hω
        rw [Real.norm_eq_abs]
        linarith))
  have h_loc_17422 : (admissible_polynomial_family_estimate j κ).real S = ∫ ω in S, vanishing_of_torsion_vanishing j κ ω := by
    rw [inner_product_matrix_criterion j hκ, Measure.real, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall h₀), ENNReal.toReal_ofReal (integral_nonneg h₀)]
  have hsub : ∫ ω in S, (vanishing_of_torsion_vanishing j κ ω - ϱ) = (admissible_polynomial_family_estimate j κ).real S - ϱ * volume.real S := by
    rw [integral_sub hint (hc ϱ), h_loc_17422, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hsub]
  exact norm_setIntegral_le_of_norm_le_const (f := fun ω => vanishing_of_torsion_vanishing j κ ω - ϱ) hfin.lt_top h

theorem measure_coordinate_tail_le (j : B → ℕ) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    (admissible_polynomial_family_estimate j κ).real {ω | ∃ β, R ≤ (ω β).2} ≤ (∑ β, ((j β : ℝ) + 1)) * κ / R ^ 2 := by
  have : IsProbabilityMeasure (admissible_polynomial_family_estimate j κ) := by unfold admissible_polynomial_family_estimate; infer_instance
  have h₁ : ∀ β, (admissible_polynomial_family_estimate j κ).real {ω | R ≤ (ω β).2} ≤ (j β + 1) * κ / R ^ 2 := fun β => by
    have wed_100 := index_scale_positive (j β) hκ
    have hmp : MeasurePreserving (fun ω : Ari_100 B => (ω β).2) (admissible_polynomial_family_estimate j κ) (gaussianReal 0 ((j β + 1) * κ).toNNReal) :=
      measurePreserving_snd.comp (measurePreserving_eval _ β)
    have hch := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := 0) (v := ((j β + 1) * κ).toNNReal) 2) hR
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ wed_100.le] at hch
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ hch)
    refine (hmp.measure_preimage (measurableSet_Ici (a := R)).nullMeasurableSet).le.trans (measure_mono ?_)
    intro x hx
    simpa using le_trans hx (le_abs_self x)
  rw [Set.ofPred_exists, Finset.sum_mul, Finset.sum_div]
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun β _ => h₁ β)

end Ari_102.Pri_101.prime_power_bound_condition.IntegrableFunctions_4
