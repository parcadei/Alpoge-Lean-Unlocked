import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)


namespace regularity_of_measure_estimates

variable {X : Type} {n : ℕ}

theorem vector_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_sq_le_sum_sq_1 {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ exists_bounded_radical_certificate v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem differentiable_point_germ_congr_2 [TopologicalSpace X] (U : BoundaryClosedFlags X n) {f g : X → ℂ}
    (hfg : ∀ x ∈ U.Ω, f x = g x) (hf : U.DifferentiablePointGerm f) :
    U.DifferentiablePointGerm g := by
  intro O σ hσ
  refine (hf O σ hσ).congr ?_
  intro ξ hξ
  exact (hfg _ (hσ.2.2 ξ hξ).1).symm

theorem differentiable_point_germ_mul_1 [TopologicalSpace X] (U : BoundaryClosedFlags X n) {f g : X → ℂ} (hf : U.DifferentiablePointGerm f)
    (hg : U.DifferentiablePointGerm g) : U.DifferentiablePointGerm (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem differentiable_point_germ_const [TopologicalSpace X] (U : BoundaryClosedFlags X n) (c : ℂ) : U.DifferentiablePointGerm fun _ => c :=
  fun _ _ _ => differentiableOn_const c

def flag_function_space [TopologicalSpace X] (U : BoundaryClosedFlags X n) : Submodule ℂ (X → ℂ) where
  carrier := {f | U.DifferentiablePointGerm f ∧ ∀ x ∉ U.Ω, f x = 0}
  add_mem' := fun {f g} hf hg =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).add (hg.1 O σ hσ), fun x hx => by
      simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl⟩
  smul_mem' := fun c {f} hf =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).const_smul c, fun x hx => by simp [hf.2 x hx]⟩

theorem paired_integrals_congr (U : BoundaryClosedFlags X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.paired_integrals_eq_diagonal g = U.paired_integrals_eq_diagonal g' := by
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  congr 1
  funext ξ
  exact tsum_congr fun x => h x x.2.1

theorem weighted_integral_mono (U : BoundaryClosedFlags X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.paired_integrals_eq_diagonal g ≤ U.paired_integrals_eq_diagonal g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x x.2.1

theorem integral_const_mul_1 (U : BoundaryClosedFlags X n) (c : ℝ≥0∞) (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.paired_integrals_eq_diagonal (fun x => c * g x) = c * U.paired_integrals_eq_diagonal g := by
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem independent_ratios_polynomial_congr [TopologicalSpace X] (U : BoundaryClosedFlags X n) {w w' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, w x = w' x) :
    U.exists_polynomial_of_independent_ratios w = U.exists_polynomial_of_independent_ratios w' := by
  ext f
  simp only [BoundaryClosedFlags.exists_polynomial_of_independent_ratios, Set.mem_ofPred_eq]
  rw [paired_integrals_congr U (g' := fun x => ‖f x‖ₑ ^ 2 * w' x) (fun x hx => by rw [h x hx])]

theorem exponential_norm_product_coercion (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem vanishing_weight_eq_exp {ι : Type} [Fintype ι] (V : BoundaryClosedFlags X n) (W : ι → X → ℂ) (B : X → ℝ)
    (k : ℕ) (x : X)    (hpos : 0 < sq_le_sum_norm_pow_sq W x) (hB : B x = Real.log (sq_le_sum_norm_pow_sq W x)) :
    V.vanishing_of_torsion_vanishing W 1 k x = ENNReal.ofReal (Real.exp (-(B + (k : ℝ) • V.α) x)) := by
  have ht : 0 < 1 + exists_bounded_radical_certificate (V.p x) := by linarith [vector_bound_nonneg (V.p x)]
  simp only [BoundaryClosedFlags.vanishing_of_torsion_vanishing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, BoundaryClosedFlags.α, hB]
  rw [ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos hpos, ← Real.log_pow, ← Real.log_mul
    hpos.ne' (pow_pos ht k).ne', Real.exp_neg, Real.exp_log (mul_pos hpos (pow_pos ht k)), mul_inv,
    ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]

variable [TopologicalSpace X]

theorem mul_mem_shifted_space (U : BoundaryClosedFlags X n) {h g : X → ℂ} {φ : X → ℝ} (hh : U.DifferentiablePointGerm h)
    (hle : ∀ x ∈ U.Ω, ‖h x‖ ^ 2 ≤ 1 + exists_bounded_radical_certificate (U.p x)) (hg : g ∈ U.exists_spanning_families_of_power_bound φ) :
    h * g ∈ U.exists_spanning_families_of_power_bound (φ + U.α) := by
  obtain ⟨hgh, hg0, hgm⟩ := hg
  refine ⟨differentiable_point_germ_mul_1 U hh hgh, fun x hx => by simp [hg0 x hx],
    lt_of_le_of_lt (weighted_integral_mono U fun x hx => ?_) hgm⟩
  have hpos : 0 < 1 + exists_bounded_radical_certificate (U.p x) := by linarith [vector_bound_nonneg (U.p x)]
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [exponential_norm_product_coercion, exponential_norm_product_coercion]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + exists_bounded_radical_certificate (U.p x)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), BoundaryClosedFlags.α, Real.exp_log hpos]
    ring
  rw [e, norm_mul, mul_pow]
  calc ‖h x‖ ^ 2 * ‖g x‖ ^ 2 * (Real.exp (-φ x) / (1 + exists_bounded_radical_certificate (U.p x)))
      = (‖h x‖ ^ 2 / (1 + exists_bounded_radical_certificate (U.p x))) * (‖g x‖ ^ 2 * Real.exp (-φ x)) := by ring
    _ ≤ 1 * (‖g x‖ ^ 2 * Real.exp (-φ x)) :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (hle x hx) hpos.le) (by positivity)
    _ = ‖g x‖ ^ 2 * Real.exp (-φ x) := one_mul _

theorem differentiable_point_germ_of_restriction (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_condition) (i : Fin n) :
    U.DifferentiablePointGerm fun x => U.p x i := by
  have := ((l.germ_control_of_bounded_norm n X U hU).1 (MvPolynomial.X i)).1
  simpa using this

theorem meromorphic_unit_of_separated_basis (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_condition) {B : X → ℝ} (hB : U.SeparatedBasisData B)
    (c : ℝ) :
    U.IsMeromorphicUnitAtCusp (B + c • U.α) :=
  Submodule.add_mem _ (Submodule.subset_span hB)
    (Submodule.smul_mem _ c (Submodule.subset_span (l.germ_control_of_bounded_norm n X U hU).2.2.2.2.2.2.1))

theorem continuous_on_of_meromorphic_unit (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_condition) {φ : X → ℝ}
    (hφ : U.IsMeromorphicUnitAtCusp φ) :
    ContinuousOn φ U.Ω :=
  ((l.germ_control_of_bounded_norm n X U hU).2.2.2.2.2.2.2.2 φ hφ).1

theorem continuous_on_norm_sq_mul_exp (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_condition) {f : X → ℂ} (hf : U.DifferentiablePointGerm f)
    {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun x => ‖f x‖ ^ 2 * Real.exp (-φ x)) U.Ω :=
  ((((l.analytic_family_specialization_1 n X U hU).2.2.2.2.2.1 f hf).norm).pow 2).mul
    (Real.continuous_exp.comp_continuousOn hφ.neg)

theorem spanning_family_coe (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_condition) {φ : X → ℝ}
    (hφ : U.IsMeromorphicUnitAtCusp φ) :
    (Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ) : Set (X → ℂ)) = U.exists_spanning_families_of_power_bound φ :=
  (l.mass n X U hU).2.1 _ (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn (continuous_on_of_meromorphic_unit l U hU hφ).neg))

theorem mem_spanning_family_iff (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_condition) {φ : X → ℝ}
    (hφ : U.IsMeromorphicUnitAtCusp φ) (f : X → ℂ) :
    f ∈ Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ) ↔ f ∈ U.exists_spanning_families_of_power_bound φ := by
  rw [← SetLike.mem_coe, spanning_family_coe l U hU hφ]

theorem integral_comparison_of_nonneg (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_condition) {ι : Type} (s : Finset ι)
    (F : ι → X → ℝ) (hF : ∀ i, ContinuousOn (F i) U.Ω) :
    U.paired_integrals_eq_diagonal (fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) =
      ∑ i ∈ s, U.paired_integrals_eq_diagonal fun x => ENNReal.ofReal (F i x) := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (l.mass n X U hU).1.2.2.2
  have hm : ∀ i, Measurable (U.Ω.domRestrict fun x => ENNReal.ofReal (F i x)) := fun i =>
    (continuousOn_iff_continuous_domRestrict.1
      (ENNReal.continuous_ofReal.comp_continuousOn (hF i))).measurable
  have hms : Measurable (U.Ω.domRestrict fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) := by
    have := Finset.measurable_sum s (fun i _ => hm i)
    convert this using 1
    funext x
    simp [Set.domRestrict_apply]
  rw [(hμ _ hms).2]
  simp only [fun i => (hμ _ (hm i)).2]
  exact lintegral_finsetSum s fun i _ => hm i

theorem coordinate_mul_mem_spanning_family (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_condition) {φ : X → ℝ} (hφ : U.IsMeromorphicUnitAtCusp φ)
    {g : X → ℂ} (hg : U.DifferentiablePointGerm g) (hg0 : ∀ x ∉ U.Ω, g x = 0) (h1 : g ∈ U.exists_spanning_families_of_power_bound (φ + U.α))
    (hp : ∀ i, (fun x => U.p x i * g x) ∈ U.exists_spanning_families_of_power_bound (φ + U.α)) : g ∈ U.exists_spanning_families_of_power_bound φ := by
  refine ⟨hg, hg0, ?_⟩
  have hα : ContinuousOn (φ + U.α) U.Ω := continuous_on_of_meromorphic_unit l U hU
    (Submodule.add_mem _ hφ (Submodule.subset_span (l.germ_control_of_bounded_norm n X U hU).2.2.2.2.2.2.1))
  let F : Option (Fin n) → X → ℝ := fun i x =>
    ‖Option.elim i (g x) (fun j => U.p x j * g x)‖ ^ 2 * Real.exp (-(φ + U.α) x)
  have hF : ∀ i, ContinuousOn (F i) U.Ω := by
    intro i
    cases i with
    | none => exact continuous_on_norm_sq_mul_exp l U hU hg hα
    | some j => exact continuous_on_norm_sq_mul_exp l U hU (differentiable_point_germ_mul_1 U (differentiable_point_germ_of_restriction l U hU j) hg) hα
  have heq : U.paired_integrals_eq_diagonal (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.paired_integrals_eq_diagonal (fun x => ∑ i ∈ Finset.univ, ENNReal.ofReal (F i x)) := by
    congr 1
    funext x
    have hpos : 0 < 1 + exists_bounded_radical_certificate (U.p x) := by linarith [vector_bound_nonneg (U.p x)]
    rw [exponential_norm_product_coercion, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    congr 1
    have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + exists_bounded_radical_certificate (U.p x)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), BoundaryClosedFlags.α, Real.exp_log hpos]
      ring
    have hs : ∑ j, ‖U.p x j‖ ^ 2 = exists_bounded_radical_certificate (U.p x) := rfl
    simp only [F, Fintype.sum_option, Option.elim_none, Option.elim_some, norm_mul, mul_pow,
      Pi.add_apply, e]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hs]
    field_simp
  rw [heq, integral_comparison_of_nonneg l U hU _ F hF]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  cases i with
  | none => exact lt_of_eq_of_lt (congrArg U.paired_integrals_eq_diagonal (funext fun x => (exponential_norm_product_coercion _ _).symm)) h1.2.2
  | some j =>
    exact lt_of_eq_of_lt (congrArg U.paired_integrals_eq_diagonal (funext fun x => (exponential_norm_product_coercion _ _).symm)) (hp j).2.2

theorem radial_slice_integral_identity (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X (n + 1)) (hU : U.radial_contraction_condition) (a : Space_1 (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (m : ℕ) {F : X → ℂ}
    (hF : F ∈ U.exists_spanning_families_of_power_bound (B + ((m + 1 : ℕ) : ℝ) • U.α))
    (h_loc_18941 : (U.slice a).paired_integrals_eq_diagonal (fun x => ‖F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + exists_bounded_radical_certificate ((U.slice a).p x))) < ⊤) :
    (U.slice a).Ω.indicator F ∈ (U.slice a).exists_spanning_families_of_power_bound (B + (m : ℝ) • (U.slice a).α) := by
  have h_loc_7240 := (l.slice n X U hU).2 a ha
  refine ⟨differentiable_point_germ_congr_2 _ (fun x hx => (Set.indicator_of_mem hx F).symm) (h_loc_7240.2.2.1 F hF.1),
    fun x hx => Set.indicator_of_notMem hx F, ?_⟩
  obtain ⟨C, hC⟩ := h_loc_7240.2.2.2.2.2.1
  refine lt_of_le_of_lt (weighted_integral_mono _ (g' := fun x => ENNReal.ofReal (Real.exp ((m + 1) * C)) *
    (‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
      ENNReal.ofReal (1 + exists_bounded_radical_certificate ((U.slice a).p x)))) fun x hx => ?_) ?_
  · rw [Set.indicator_of_mem hx, exponential_norm_product_coercion]
    have projection_relations_vanish : ENNReal.ofReal (Real.exp ((m + 1) * C) * ((‖F x‖ ^ 2 *
        Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) * (1 + exists_bounded_radical_certificate ((U.slice a).p x)))) =
        ENNReal.ofReal (Real.exp ((m + 1) * C)) * (‖F x‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
            ENNReal.ofReal (1 + exists_bounded_radical_certificate ((U.slice a).p x))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), exponential_norm_product_coercion]
    rw [← projection_relations_vanish]
    apply ENNReal.ofReal_le_ofReal
    have h_loc_16694 := hC x hx
    have ht : 0 < 1 + exists_bounded_radical_certificate ((U.slice a).p x) := by linarith [vector_bound_nonneg ((U.slice a).p x)]
    have logarithmic_error_bound_1 : 1 + exists_bounded_radical_certificate ((U.slice a).p x) = Real.exp ((U.slice a).α x) := (Real.exp_log ht).symm
    rw [logarithmic_error_bound_1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(B x + m * (U.slice a).α x)) ≤ Real.exp (((m : ℝ) + 1) * C +
        (-(B x + ((m : ℝ) + 1) * U.α x) + (U.slice a).α x)) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left h_loc_16694 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    rw [Real.exp_add, Real.exp_add] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    calc _ ≤ ‖F x‖ ^ 2 * (Real.exp (((m : ℝ) + 1) * C) *
          (Real.exp (-(B x + ((m : ℝ) + 1) * U.α x)) * Real.exp ((U.slice a).α x))) :=
        mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul_1 _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_loc_18941

theorem log_sum_norm_sq_of_differentiable (ext : GermEmbedding) (U : BoundaryClosedFlags X (n + 1)) (hU : U.radial_contraction_condition) (a : Space_1 (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {r : ℕ} (W : Fin r → X → ℂ) (h_loc_23711 : ∀ i, U.is_differentiable_function (W i))
    {B : X → ℝ} (hW : ∀ x ∈ U.Ω, 0 < sq_le_sum_norm_pow_sq W x ∧ B x = Real.log (sq_le_sum_norm_pow_sq W x)) (m : ℕ)
    (hm : 1 ≤ m)
    {f : X → ℂ} (hf : f ∈ (U.slice a).exists_spanning_families_of_power_bound (B + (m : ℝ) • (U.slice a).α)) :
    ∃ F ∈ U.exists_spanning_families_of_power_bound (B + ((m + 1 : ℕ) : ℝ) • U.α), (U.slice a).Ω.indicator F = f := by
  obtain ⟨C, hC⟩ := ext n
  have hf' : f ∈ (U.slice a).exists_polynomial_of_independent_ratios ((U.slice a).vanishing_of_torsion_vanishing W 1 m) := by
    rw [independent_ratios_polynomial_congr (U.slice a)
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + (m : ℝ) • (U.slice a).α) x)))
      (fun x hx => vanishing_weight_eq_exp _ W B m x (hW x hx.1).1 (hW x hx.1).2)]
    exact hf
  obtain ⟨F, hF, h_loc_5482, -⟩ := hC X U a (Fin r) W 1 m hU ha (fun i => (h_loc_23711 i).1)
    zero_le_one hm f hf'
  refine ⟨F, ?_, ?_⟩
  · rw [independent_ratios_polynomial_congr U
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)))
      (fun x hx => vanishing_weight_eq_exp _ W B (m + 1) x (hW x hx).1 (hW x hx).2)] at hF
    exact hF
  · funext x
    by_cases hx : x ∈ (U.slice a).Ω
    · rw [Set.indicator_of_mem hx, h_loc_5482 hx]
    · rw [Set.indicator_of_notMem hx, hf.2.1 x hx]

theorem eval_smul_of_homogeneous_4 {σ : Type} {P : MvPolynomial σ ℂ} {e : ℕ} (hP : P.IsHomogeneous e)
    (t : ℂ) (u : σ → ℂ) : MvPolynomial.eval (t • u) P = t ^ e * MvPolynomial.eval u P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem ae_eval_ne_zero (l : EquivariantRadialContraction) (k : ℕ) (Q : MvPolynomial (Fin k) ℂ) (hQ : Q ≠ 0) :
    ∀ᵐ a : Space_1 k, MvPolynomial.eval a Q ≠ 0 := by
  let T : BoundaryClosedFlags (Space_1 k) k := ⟨Set.univ, id, 1⟩
  have hcov : IsCoveringMapOn (T.Ω.domRestrict T.p) {ξ | MvPolynomial.eval ξ T.Δ ≠ 0} := by
    have h : T.Ω.domRestrict T.p = Homeomorph.Set.univ (Space_1 k) := by
      funext x
      rfl
    rw [h]
    exact (Homeomorph.Set.univ (Space_1 k)).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => (Set.finite_singleton x).preimage (Homeomorph.injective _).injOn)
      (Homeomorph.isLocalHomeomorph _).isLocalHomeomorphOn
  have hT : T.radial_contraction_condition := ⟨one_ne_zero, fun x _ => by simp [T], hcov,
    fun ξ => (Set.finite_singleton ξ).subset fun x hx => hx.2⟩
  have h_loc_23680 : T.DifferentiablePointGerm fun a => MvPolynomial.eval a Q := ((l.germ_control_of_bounded_norm k _ T hT).1 Q).1
  have eva_108 : ∃ x ∈ T.Ω, MvPolynomial.eval x Q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hQ (MvPolynomial.funext fun x => by simpa using h x trivial)
  have := ((l.analytic_family_specialization_1 k _ T hT).2.2.2.2.2.2.1 isPreconnected_univ _ h_loc_23680 eva_108).2
  rw [MeasureTheory.ae_iff]
  convert this using 2
  ext a
  simp [T]

def wt {k : ℕ} (a : Space_1 (k + 1)) : Option (Fin (k + 1)) → ℂ :=
  fun v => Option.elim v (-a 0) fun j => if j = 0 then 1 else -a j

def optional_coordinate_polynomial {k : ℕ} : Option (Fin (k + 1)) → MvPolynomial (Fin (k + 1)) ℂ :=
  fun v => Option.elim v (-MvPolynomial.X 0) fun j => if j = 0 then 1 else -MvPolynomial.X j

theorem eval_weight_variable {k : ℕ} (a : Space_1 (k + 1)) (v : Option (Fin (k + 1))) :
    MvPolynomial.eval a (optional_coordinate_polynomial v) = wt a v := by
  cases v with
  | none => simp [optional_coordinate_polynomial, wt]
  | some j => by_cases hj : j = 0 <;> simp [optional_coordinate_polynomial, wt, hj]

theorem eval_aeval_eq_eval_weight {k : ℕ} (P : MvPolynomial (Option (Fin (k + 1))) ℂ) (a : Space_1 (k + 1)) :
    MvPolynomial.eval a (MvPolynomial.aeval optional_coordinate_polynomial P) = MvPolynomial.eval (wt a) P := by
  induction P using MvPolynomial.induction_on <;> simp_all [eval_weight_variable]

theorem homogeneous_substitution_ne_zero {k : ℕ} {P : MvPolynomial (Option (Fin (k + 1))) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) (hP0 : P ≠ 0) : MvPolynomial.aeval optional_coordinate_polynomial P ≠ 0 := by
  intro hQ
  have hz : ∀ a, MvPolynomial.eval (wt a) P = 0 := fun a => by
    rw [← eval_aeval_eq_eval_weight, hQ, map_zero]
  apply hP0
  have h2 : MvPolynomial.X (some 0) * P = 0 := MvPolynomial.funext fun v => by
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases ht : v (some 0) = 0
    · simp [ht]
    · let a : Space_1 (k + 1) := fun j =>
        if j = 0 then -(v none) / v (some 0) else -(v (some j)) / v (some 0)
      have wed_100 : v = v (some 0) • wt a := by
        funext w
        cases w with
        | none =>
          simp only [wt, a, Option.elim_none, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          field_simp
        | some j =>
          by_cases hj : j = 0
          · subst hj
            simp [wt]
          · simp only [wt, a, Option.elim_some, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
            field_simp
      have : MvPolynomial.eval v P = 0 := by
        rw [wed_100, eval_smul_of_homogeneous_4 hP, hz, mul_zero]
      rw [this, mul_zero]
  exact (mul_eq_zero.1 h2).resolve_left (MvPolynomial.X_ne_zero _)

def complex_parameter_condition_1 (U : BoundaryClosedFlags X (n + 1)) : Option (Fin (n + 1)) → X → ℂ :=
  fun v => Option.elim v 1 fun j x => U.p x j

theorem differentiable_parameter_germ (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X (n + 1)) (hU : U.radial_contraction_condition) (i : Option (Fin (n + 1))) :
    U.DifferentiablePointGerm (complex_parameter_condition_1 U i) := by
  cases i with
  | none => exact differentiable_point_germ_const U 1
  | some j => exact differentiable_point_germ_of_restriction l U hU j

omit [TopologicalSpace X] in
theorem norm_parameter_sq_le (U : BoundaryClosedFlags X (n + 1)) (i : Option (Fin (n + 1))) (x : X) :
    ‖complex_parameter_condition_1 U i x‖ ^ 2 ≤ 1 + exists_bounded_radical_certificate (U.p x) := by
  cases i with
  | none => simp [complex_parameter_condition_1, vector_bound_nonneg (U.p x)]
  | some j => simp only [complex_parameter_condition_1, Option.elim_some]; linarith [norm_sq_le_sum_sq_1 (U.p x) j]

omit [TopologicalSpace X] in
theorem sum_over_compatible_places (U : BoundaryClosedFlags X (n + 1)) (a : Space_1 (n + 1)) :
    (∑ i, wt a i • complex_parameter_condition_1 U i) = U.gram_form_eq_quadratic_of_sum a := by
  funext x
  simp [Finset.sum_apply, Fintype.sum_option, Fin.sum_univ_succ, complex_parameter_condition_1, wt, BoundaryClosedFlags.gram_form_eq_quadratic_of_sum,
    Fin.succ_ne_zero]
  ring

omit [TopologicalSpace X] in
theorem eq_zero_of_homogeneous_flat (U : BoundaryClosedFlags X (n + 1)) (a : Space_1 (n + 1)) {x : X} (hx : x ∈ (U.slice a).Ω) :
    U.gram_form_eq_quadratic_of_sum a x = 0 :=
  sub_eq_zero.2 hx.2

end regularity_of_measure_estimates

theorem regularity_of_measure_estimates : continuous_differential_condition_15 := by
  intro l ext sat div cont_diff_at_smul_fderiv_apply valuation_eval_degree_bound n X _ U B m hU hB hm
  have hBf : U.SeparatedBasisData B := hB
  obtain ⟨r, W, h_loc_23711, hW⟩ := hB
  have t1 := regularity_of_measure_estimates.meromorphic_unit_of_separated_basis l U hU hBf ((m + 1 : ℕ) : ℝ)
  have t0 := regularity_of_measure_estimates.meromorphic_unit_of_separated_basis l U hU hBf (m : ℝ)
  have h_finite_24 := (l.module_condition (n + 1) X U hU).2
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (B + ((m + 1 : ℕ) : ℝ) • U.α))) :=
    (h_finite_24 _ t1).1
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (B + (m : ℝ) • U.α))) := (h_finite_24 _ t0).1
  obtain ⟨χ, hχ, hlo_142⟩ := valuation_eval_degree_bound n X U (B + ((m + 1 : ℕ) : ℝ) • U.α) hU t1
  have exists_square_parameter_configuration : ∀ k : ℕ,
      B + ((m + (k + 1) : ℕ) : ℝ) • U.α = (B + ((m + k : ℕ) : ℝ) • U.α) + U.α := by
    intro k
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have integer_matrix_certificate_spec : ∀ k : ℕ, U.IsMeromorphicUnitAtCusp (B + ((m + k : ℕ) : ℝ) • U.α) := fun k =>
    regularity_of_measure_estimates.meromorphic_unit_of_separated_basis l U hU hBf _
  obtain ⟨P, e, hP0, h_loc_15897, h_loc_2631⟩ := sat (X → ℂ) (Option (Fin (n + 1))) (regularity_of_measure_estimates.complex_parameter_condition_1 U)
    (regularity_of_measure_estimates.flag_function_space U) (Submodule.span ℂ (U.derivation_coordinate_valuation χ))
    (fun k => Submodule.span ℂ (U.exists_spanning_families_of_power_bound (B + ((m + k : ℕ) : ℝ) • U.α)))
    (fun i g hg => ⟨regularity_of_measure_estimates.differentiable_point_germ_mul_1 U (regularity_of_measure_estimates.differentiable_parameter_germ l U hU i) hg.1,
      fun x hx => by simp [hg.2 x hx]⟩)
    (fun k i g hg => by
      have hg' := (regularity_of_measure_estimates.mem_spanning_family_iff l U hU (integer_matrix_certificate_spec k) g).1 hg
      refine (regularity_of_measure_estimates.mem_spanning_family_iff l U hU (integer_matrix_certificate_spec (k + 1)) _).2 ?_
      rw [exists_square_parameter_configuration k]
      exact regularity_of_measure_estimates.mul_mem_shifted_space U (regularity_of_measure_estimates.differentiable_parameter_germ l U hU i)
        (fun x _ => regularity_of_measure_estimates.norm_parameter_sq_le U i x) hg')
    (fun k g hg hi => by
      refine (regularity_of_measure_estimates.mem_spanning_family_iff l U hU (integer_matrix_certificate_spec k) g).2 ?_
      have hi' : ∀ i,
          regularity_of_measure_estimates.complex_parameter_condition_1 U i * g ∈ U.exists_spanning_families_of_power_bound ((B + ((m + k : ℕ) : ℝ) • U.α) + U.α) :=
        fun i => by
          rw [← exists_square_parameter_configuration k]
          exact (regularity_of_measure_estimates.mem_spanning_family_iff l U hU (integer_matrix_certificate_spec (k + 1)) _).1 (hi i)
      have h1 := hi' none
      simp only [regularity_of_measure_estimates.complex_parameter_condition_1, Option.elim_none, one_mul] at h1
      exact regularity_of_measure_estimates.coordinate_mul_mem_spanning_family l U hU (integer_matrix_certificate_spec k) hg.1 hg.2 h1 (fun j => hi' (some j)))
    (Submodule.span_le.2 fun f hf => ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (h_finite_24 χ hχ).2.1)
  let b := Module.finBasis ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (B + ((m + 1 : ℕ) : ℝ) • U.α)))
  have h_loc_13594 : ∀ j, (b j : X → ℂ) ∈ U.exists_spanning_families_of_power_bound (B + ((m + 1 : ℕ) : ℝ) • U.α) := fun j =>
    (regularity_of_measure_estimates.mem_spanning_family_iff l U hU t1 _).1 (b j).2
  have h_loc_8748 : ∀ᵐ a : Space_1 (n + 1), ∀ j,
      (U.slice a).paired_integrals_eq_diagonal (fun x => ‖(b j : X → ℂ) x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + exists_bounded_radical_certificate ((U.slice a).p x))) < ⊤ := by
    refine ae_all_iff.2 fun j => cont_diff_at_smul_fderiv_apply n X U _ hU ?_ (h_loc_13594 j).2.2
    exact (ENNReal.continuous_ofReal.comp_continuousOn (regularity_of_measure_estimates.continuous_on_norm_sq_mul_exp l U hU
      (h_loc_13594 j).1 (regularity_of_measure_estimates.continuous_on_of_meromorphic_unit l U hU t1))).congr
      fun x _ => regularity_of_measure_estimates.exponential_norm_product_coercion _ _
  have h_loc_13895 : ∀ᵐ a : Space_1 (n + 1), MvPolynomial.eval (regularity_of_measure_estimates.wt a) P ≠ 0 := by
    filter_upwards [regularity_of_measure_estimates.ae_eval_ne_zero l (n + 1) _ (regularity_of_measure_estimates.homogeneous_substitution_ne_zero h_loc_15897 hP0)]
      with a ha
    rwa [regularity_of_measure_estimates.eval_aeval_eq_eval_weight] at ha
  filter_upwards [(l.slice n X U hU).1, h_loc_8748, h_loc_13895] with a ha h_loc_18941 hPa
  have h_loc_7240 := (l.slice n X U hU).2 a ha
  have residue_parameter_endomorphism := regularity_of_measure_estimates.meromorphic_unit_of_separated_basis l (U.slice a) h_loc_7240.1 (h_loc_7240.2.2.2.2.1 B hBf) (m : ℝ)
  let r₀ : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f => (U.slice a).Ω.indicator f
      map_add' := fun f g => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx]
      map_smul' := fun c f => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx] }
  let r' := r₀.comp (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (B + ((m + 1 : ℕ) : ℝ) • U.α))).subtype
  have hrange : LinearMap.range r' =
      Submodule.span ℂ ((U.slice a).exists_spanning_families_of_power_bound (B + (m : ℝ) • (U.slice a).α)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      show r₀ (v : X → ℂ) ∈ _
      rw [← b.sum_repr v, Submodule.coe_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Submodule.coe_smul, map_smul]
      refine Submodule.smul_mem _ _ ((regularity_of_measure_estimates.mem_spanning_family_iff l _ h_loc_7240.1 residue_parameter_endomorphism _).2 ?_)
      exact regularity_of_measure_estimates.radial_slice_integral_identity l U hU a ha m (h_loc_13594 j) (h_loc_18941 j)
    · intro f hf
      obtain ⟨F, hF, hFf⟩ := regularity_of_measure_estimates.log_sum_norm_sq_of_differentiable ext U hU a ha W h_loc_23711 hW m hm
        ((regularity_of_measure_estimates.mem_spanning_family_iff l _ h_loc_7240.1 residue_parameter_endomorphism f).1 hf)
      exact ⟨⟨F, (regularity_of_measure_estimates.mem_spanning_family_iff l U hU t1 F).2 hF⟩, hFf⟩
  have hei_103 : B + ((m + 1 : ℕ) : ℝ) • U.α = (B + (m : ℝ) • U.α) + U.α := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  let μ₀ := LinearMap.mulLeft ℂ (U.gram_form_eq_quadratic_of_sum a)
  have h_loc_21540 : ∀ g : Submodule.span ℂ (U.exists_spanning_families_of_power_bound (B + (m : ℝ) • U.α)),
      (μ₀.comp (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (B + (m : ℝ) • U.α))).subtype) g ∈
        Submodule.span ℂ (U.exists_spanning_families_of_power_bound (B + ((m + 1 : ℕ) : ℝ) • U.α)) := by
    intro g
    have hg := (regularity_of_measure_estimates.mem_spanning_family_iff l U hU t0 g).1 g.2
    show U.gram_form_eq_quadratic_of_sum a * (g : X → ℂ) ∈ _
    rw [← regularity_of_measure_estimates.sum_over_compatible_places U a, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ ((regularity_of_measure_estimates.mem_spanning_family_iff l U hU t1 _).2 ?_)
    rw [hei_103]
    exact regularity_of_measure_estimates.mul_mem_shifted_space U (regularity_of_measure_estimates.differentiable_parameter_germ l U hU i)
      (fun x _ => regularity_of_measure_estimates.norm_parameter_sq_le U i x) hg
  let μ := (μ₀.comp (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (B + (m : ℝ) • U.α))).subtype).codRestrict
    (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (B + ((m + 1 : ℕ) : ℝ) • U.α))) h_loc_21540
  have hinj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hg' : U.gram_form_eq_quadratic_of_sum a * (g : X → ℂ) = 0 := congrArg Subtype.val hg
    have hgm := (regularity_of_measure_estimates.mem_spanning_family_iff l U hU t0 g).1 g.2
    have h0 := (div n X U a g hU hgm.1).1 (fun x _ => by simpa using congrFun hg' x)
    apply Subtype.ext
    funext x
    show (g : X → ℂ) x = 0
    by_cases hx : x ∈ U.Ω
    · exact h0 x hx
    · exact hgm.2.1 x hx
  have exists_det_difference_representation : LinearMap.range μ = LinearMap.ker r' := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker]
      show (U.slice a).Ω.indicator (U.gram_form_eq_quadratic_of_sum a * (g : X → ℂ)) = 0
      funext x
      by_cases hx : x ∈ (U.slice a).Ω
      · rw [Set.indicator_of_mem hx, Pi.mul_apply, regularity_of_measure_estimates.eq_zero_of_homogeneous_flat U a hx, zero_mul]
        rfl
      · rw [Set.indicator_of_notMem hx]
        rfl
    · intro F hF
      rw [LinearMap.mem_ker] at hF
      have h_monic_9 := (regularity_of_measure_estimates.mem_spanning_family_iff l U hU t1 F).1 F.2
      have hF0 : ∀ x ∈ (U.slice a).Ω, (F : X → ℂ) x = 0 := fun x hx => by
        have := congrFun hF x
        rwa [show r' F = (U.slice a).Ω.indicator (F : X → ℂ) from rfl,
          Set.indicator_of_mem hx] at this
      obtain ⟨g, hg, constantH_1⟩ := (div n X U a F hU h_monic_9.1).2.1 hF0
      have hg' : U.DifferentiablePointGerm (U.Ω.indicator g) :=
        regularity_of_measure_estimates.differentiable_point_germ_congr_2 U (fun x hx => (Set.indicator_of_mem hx g).symm) hg
      have h_lt_1145 : U.gram_form_eq_quadratic_of_sum a * U.Ω.indicator g = (F : X → ℂ) := by
        funext x
        by_cases hx : x ∈ U.Ω
        · rw [Pi.mul_apply, Set.indicator_of_mem hx]
          exact (constantH_1 x hx).symm
        · rw [Pi.mul_apply, Set.indicator_of_notMem hx, mul_zero]
          exact (h_monic_9.2.1 x hx).symm
      have h_mem_126 : U.Ω.indicator g ∈ U.derivation_coordinate_valuation χ :=
        hlo_142 a _ hg' (fun x hx => Set.indicator_of_notMem hx g) (by rw [h_lt_1145]; exact h_monic_9)
      have hg0 := h_loc_2631 (regularity_of_measure_estimates.wt a) hPa _ (Submodule.subset_span h_mem_126)
        (by rw [regularity_of_measure_estimates.sum_over_compatible_places, h_lt_1145]; exact F.2)
      refine ⟨⟨U.Ω.indicator g, hg0⟩, ?_⟩
      apply Subtype.ext
      exact h_lt_1145
  have hrn := LinearMap.finrank_range_add_finrank_ker r'
  rw [hrange, ← exists_det_difference_representation, LinearMap.finrank_range_of_inj hinj] at hrn
  simp only [dim]
  omega


end w_arith.PolynomialLinearAlgebra_1.Count_1
