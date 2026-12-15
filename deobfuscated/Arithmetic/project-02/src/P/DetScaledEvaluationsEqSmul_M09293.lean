import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace analytic_volume_condition_holds

def scaled_from_cols_weight_le {m : ℕ} (d : Fin m → ℝ) (ξ : Space_1 m) : Space_1 m := fun i => (d i : ℂ) * ξ i

lemma scale_inv_scale {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : Space_1 m) :
    scaled_from_cols_weight_le d⁻¹ (scaled_from_cols_weight_le d ξ) = ξ := by
  funext i; simp [scaled_from_cols_weight_le, hd i]

lemma scale_inv_cancel {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : Space_1 m) :
    scaled_from_cols_weight_le d (scaled_from_cols_weight_le d⁻¹ ξ) = ξ := by
  funext i; simp [scaled_from_cols_weight_le, hd i]

lemma differentiable_scaled_block_height {m : ℕ} (d : Fin m → ℝ) : Differentiable ℂ (scaled_from_cols_weight_le d) :=
  differentiable_pi.2 fun i => (differentiable_const _).mul (differentiable_apply i)

def diagonal_linear_map {m : ℕ} (d : Fin m → ℝ) : Space_1 m →ₗ[ℝ] Space_1 m :=
  LinearMap.pi fun i => (d i • LinearMap.id).comp (LinearMap.proj i)

lemma diagonal_map_apply {m : ℕ} (d : Fin m → ℝ) (ξ : Space_1 m) : diagonal_linear_map d ξ = scaled_from_cols_weight_le d ξ := by
  funext i; simp [diagonal_linear_map, scaled_from_cols_weight_le, Complex.real_smul]

def diagonal_homeomorph {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, d i ≠ 0) : Space_1 m ≃ₜ Space_1 m where
  toFun := scaled_from_cols_weight_le d
  invFun := scaled_from_cols_weight_le d⁻¹
  left_inv := scale_inv_scale hd
  right_inv := scale_inv_cancel hd
  continuous_toFun := (differentiable_scaled_block_height d).continuous
  continuous_invFun := (differentiable_scaled_block_height d⁻¹).continuous

def derivation_frame_base_change {X : Type} {m : ℕ} (U : BoundaryClosedFlags X m) (d : Fin m → ℝ) : BoundaryClosedFlags X m :=
  ⟨U.Ω, fun x => scaled_from_cols_weight_le d (U.p x),
    MvPolynomial.aeval (fun i => MvPolynomial.C ((d i)⁻¹ : ℂ) * MvPolynomial.X i) U.Δ⟩

def exists_continuous_polynomial_divided_difference (n : ℕ) (δ : ℝ) : Fin (n + 1) → ℝ := Fin.cons 1 fun _ => δ

lemma scaling_factor_ne_zero {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (i : Fin (n + 1)) : exists_continuous_polynomial_divided_difference n δ i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [exists_continuous_polynomial_divided_difference, hδ]

lemma eval_polynomial_substitution_2 {k m : ℕ} (g : Fin k → MvPolynomial (Fin m) ℂ) (P : MvPolynomial (Fin k) ℂ)
    (ξ : Space_1 m) : MvPolynomial.eval ξ (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval ξ (g j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, MvPolynomial.eval_X]

lemma eval_base_change_discriminant {X : Type} {m : ℕ} (U : BoundaryClosedFlags X m) (d : Fin m → ℝ) (ξ : Space_1 m) :
    MvPolynomial.eval ξ (derivation_frame_base_change U d).Δ = MvPolynomial.eval (scaled_from_cols_weight_le d⁻¹ ξ) U.Δ := by
  rw [derivation_frame_base_change, eval_polynomial_substitution_2]
  refine congrArg (fun v => MvPolynomial.eval v U.Δ) ?_
  funext i
  simp [scaled_from_cols_weight_le]

lemma base_change_zero_locus_estimate {X : Type} {m : ℕ} (U : BoundaryClosedFlags X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (ξ : Space_1 m) : (derivation_frame_base_change U d).exists_nearby_value_with_bounded_finset ξ = U.exists_nearby_value_with_bounded_finset (scaled_from_cols_weight_le d⁻¹ ξ) := by
  ext x
  simp only [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, derivation_frame_base_change, mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [← h, scale_inv_scale hd]
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [h, scale_inv_cancel hd]

lemma radial_contraction_base_change {X : Type} [TopologicalSpace X] {m : ℕ} (U : BoundaryClosedFlags X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (hU : U.radial_contraction_condition) : (derivation_frame_base_change U d).radial_contraction_condition := by
  obtain ⟨h0, h1, h2, h3⟩ := hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply h0
    apply MvPolynomial.funext
    intro η
    have := congrArg (MvPolynomial.eval (scaled_from_cols_weight_le d η)) h
    rw [eval_base_change_discriminant, scale_inv_scale hd] at this
    simpa using this
  · intro x hx
    show MvPolynomial.eval (scaled_from_cols_weight_le d (U.p x)) (derivation_frame_base_change U d).Δ ≠ 0
    rw [eval_base_change_discriminant, scale_inv_scale hd]
    exact h1 x hx
  · have := h2.homeomorph_comp (diagonal_homeomorph d hd)
    have hs : {ξ | MvPolynomial.eval ξ (derivation_frame_base_change U d).Δ ≠ 0} =
        (diagonal_homeomorph d hd).symm ⁻¹' {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, mem_preimage, eval_base_change_discriminant]
      rfl
    rw [hs]
    exact this
  · intro ξ
    rw [base_change_zero_locus_estimate U hd]
    exact h3 _

lemma slice_domain_eq_of_coordinate_change {X : Type} {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (t : ℂ) (δ : ℝ) :
    ((derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)).slice (Pi.single 0 t)).Ω = (U.slice (Pi.single 0 t)).Ω := by
  ext x
  simp [BoundaryClosedFlags.slice, derivation_frame_base_change, scaled_from_cols_weight_le, exists_continuous_polynomial_divided_difference, Fin.succ_ne_zero]

lemma slice_base_change_apply {X : Type} {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (t : ℂ) (δ : ℝ) (x : X) :
    ((derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)).slice (Pi.single 0 t)).p x =
      scaled_from_cols_weight_le (fun _ => δ) ((U.slice (Pi.single 0 t)).p x) := by
  funext i
  simp [BoundaryClosedFlags.slice, derivation_frame_base_change, scaled_from_cols_weight_le, exists_continuous_polynomial_divided_difference, Fin.tail]

lemma eval_slice_discriminant_1 {X : Type} {n : ℕ} (V : BoundaryClosedFlags X (n + 1)) (a : Space_1 (n + 1)) (η : Space_1 n) :
    MvPolynomial.eval η (V.slice a).Δ =
      MvPolynomial.eval (Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η) V.Δ := by
  simp only [BoundaryClosedFlags.slice]
  rw [eval_polynomial_substitution_2]
  refine congrArg (fun v => MvPolynomial.eval v V.Δ) ?_
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

lemma slice_base_change_delta_ne_zero {X : Type} {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (t : ℂ) {δ : ℝ} (hδ : δ ≠ 0)
    (h : (U.slice (Pi.single 0 t)).Δ ≠ 0) : ((derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := by
  intro h0
  apply h
  apply MvPolynomial.funext
  intro η
  have := congrArg (MvPolynomial.eval (scaled_from_cols_weight_le (fun _ => δ) η)) h0
  rw [eval_slice_discriminant_1, eval_base_change_discriminant] at this
  rw [eval_slice_discriminant_1]
  simp only [map_zero] at this ⊢
  convert this using 3
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [scaled_from_cols_weight_le, exists_continuous_polynomial_divided_difference, Fin.succ_ne_zero]
  · simp [scaled_from_cols_weight_le, exists_continuous_polynomial_divided_difference, hδ]

lemma det_diagonal_scaling {m : ℕ} (d : Fin m → ℝ) : LinearMap.det (diagonal_linear_map d) = ∏ i, d i ^ 2 := by
  unfold diagonal_linear_map
  rw [LinearMap.det_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]

lemma differentiable_point_germ_restrict {X : Type} [TopologicalSpace X] {m : ℕ} (V W : BoundaryClosedFlags X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (h_mem_2487 : W.Ω = V.Ω) (hp : ∀ x, W.p x = scaled_from_cols_weight_le d (V.p x)) {f : X → ℂ}
    (hf : V.DifferentiablePointGerm f) : W.DifferentiablePointGerm f := by
  intro O σ ⟨hO, h_cont_80, hσ⟩
  have hS : V.evaluation_chart_condition (scaled_from_cols_weight_le d ⁻¹' O) (σ ∘ scaled_from_cols_weight_le d) := by
    refine ⟨hO.preimage (differentiable_scaled_block_height d).continuous,
      h_cont_80.comp (differentiable_scaled_block_height d).continuous.continuousOn (fun η hη => hη), fun η hη => ?_⟩
    obtain ⟨h1, h2⟩ := hσ _ hη
    refine ⟨h_mem_2487 ▸ h1, ?_⟩
    rw [hp] at h2
    have h3 := congrArg (scaled_from_cols_weight_le d⁻¹) h2
    simpa [Function.comp, scale_inv_scale hd] using h3
  have h := (hf _ _ hS).comp (differentiable_scaled_block_height d⁻¹).differentiableOn
    (fun ξ hξ => by simpa [Set.mem_preimage, scale_inv_cancel hd] using hξ)
  refine h.congr fun ξ _ => ?_
  simp [Function.comp, scale_inv_cancel hd]

lemma volume_diagonal_scaling {X : Type} {m : ℕ} (V W : BoundaryClosedFlags X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (h_mem_2487 : W.Ω = V.Ω) (hp : ∀ x, W.p x = scaled_from_cols_weight_le d (V.p x)) (g : X → ℝ≥0∞) :
    W.paired_integrals_eq_diagonal g = ENNReal.ofReal |(LinearMap.det (diagonal_linear_map d⁻¹))⁻¹| * V.paired_integrals_eq_diagonal g := by
  have hlo_133 : ∀ ξ, W.exists_nearby_value_with_bounded_finset ξ = V.exists_nearby_value_with_bounded_finset (scaled_from_cols_weight_le d⁻¹ ξ) := by
    intro ξ; ext x
    simp only [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, h_mem_2487, hp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, scale_inv_scale hd]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, scale_inv_cancel hd]⟩
  have hd' : ∀ i, (d⁻¹) i ≠ 0 := fun i => by simp [hd i]
  have dif_105 : LinearMap.det (diagonal_linear_map d⁻¹) ≠ 0 := by
    rw [det_diagonal_scaling]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hd' i)
  set Φ : Space_1 m → ℝ≥0∞ := fun η => ∑' x : V.exists_nearby_value_with_bounded_finset η, g x with hΦ
  have h1 : W.paired_integrals_eq_diagonal g = ∫⁻ ξ, Φ (scaled_from_cols_weight_le d⁻¹ ξ) := by
    unfold BoundaryClosedFlags.paired_integrals_eq_diagonal; congr 1; funext ξ; rw [hlo_133 ξ]
  have h2 : ∫⁻ ξ, Φ (scaled_from_cols_weight_le d⁻¹ ξ) =
      ∫⁻ η, Φ η ∂(Measure.map (diagonal_homeomorph d⁻¹ hd').toMeasurableEquiv volume) :=
    (lintegral_map_equiv Φ (diagonal_homeomorph d⁻¹ hd').toMeasurableEquiv).symm
  have h3 : Measure.map (diagonal_homeomorph d⁻¹ hd').toMeasurableEquiv (volume : Measure (Space_1 m)) =
      Measure.map (diagonal_linear_map d⁻¹) volume := by
    congr 1
  rw [h1, h2, h3, Measure.map_linearMap_addHaar_eq_smul_addHaar _ dif_105, lintegral_smul_measure,
    smul_eq_mul]
  rfl

lemma inverse_scaling_determinant_eq (n : ℕ) (δ : ℝ) :
    LinearMap.det (diagonal_linear_map (exists_continuous_polynomial_divided_difference n δ)⁻¹) = LinearMap.det (diagonal_linear_map (fun _ : Fin n => δ)⁻¹) := by
  rw [det_diagonal_scaling, det_diagonal_scaling, Fin.prod_univ_succ]
  simp [exists_continuous_polynomial_divided_difference]

variable {X : Type} [TopologicalSpace X] {m : ℕ}

lemma radial_contraction_on_flags (l : EquivariantRadialContraction) {U : BoundaryClosedFlags X m} (hU : U.radial_contraction_condition) (h : ℕ → X → ℝ≥0∞)
    (hc : ∀ j, ContinuousOn (h j) U.Ω) (H : X → ℝ≥0∞)
    (hH : ∀ x ∈ U.Ω, Tendsto (fun j => h j x) atTop (𝓝 (H x))) :
    U.paired_integrals_eq_diagonal H ≤ liminf (fun j => U.paired_integrals_eq_diagonal (h j)) atTop := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, -, h_loc_18941⟩ := hμ
  have hmeas : ∀ j, Measurable (U.Ω.domRestrict (h j)) := fun j => (hc j).domRestrict.measurable
  have h_mem_2347 : U.Ω.domRestrict H = fun x => liminf (fun j => h j x.1) atTop := by
    funext x; exact ((hH x.1 x.2).liminf_eq).symm
  have h_loc_10250 : Measurable (U.Ω.domRestrict H) := by
    rw [h_mem_2347]; exact Measurable.liminf hmeas
  rw [(h_loc_18941 H h_loc_10250).2]
  have hj : ∀ j, U.paired_integrals_eq_diagonal (h j) = ∫⁻ x, h j x.1 ∂μ := fun j => (h_loc_18941 _ (hmeas j)).2
  simp_rw [hj]
  have h_loc_24996 : (fun x : U.Ω => H x.1) = fun x => liminf (fun j => h j x.1) atTop := h_mem_2347
  rw [h_loc_24996]
  exact lintegral_liminf_le' fun j => (hmeas j).aemeasurable

lemma vanishing_of_weighted_integral_zero (l : EquivariantRadialContraction) {U : BoundaryClosedFlags X m} (hU : U.radial_contraction_condition) (G : X → ℂ) (w : X → ℝ)
    (hG : ContinuousOn G U.Ω) (hw : ContinuousOn w U.Ω) (hw0 : ∀ x ∈ U.Ω, 0 < w x)
    (h : U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) = 0) : ∀ x ∈ U.Ω, G x = 0 := by
  intro x hx
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, hpos, h_loc_18941⟩ := hμ
  have mem_bot_of_is_algebraic : ContinuousOn (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) U.Ω :=
    ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hw)
  have hcont := mem_bot_of_is_algebraic.domRestrict
  rw [(h_loc_18941 _ hcont.measurable).2] at h
  have h0 := (lintegral_eq_zero_iff hcont.measurable).1 h
  have h1 := (Continuous.ae_eq_iff_eq μ hcont continuous_const).1 h0
  have hx0 : ENNReal.ofReal (‖G x‖ ^ 2 * w x) = 0 := congrFun h1 ⟨x, hx⟩
  rw [ENNReal.ofReal_eq_zero] at hx0
  have hw1 := hw0 x hx
  have : ‖G x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖G x‖]
  have : ‖G x‖ = 0 := by nlinarith [norm_nonneg (G x)]
  exact norm_eq_zero.1 this

lemma weighted_integral_mono {Y : Type} {k : ℕ} (V : BoundaryClosedFlags Y k) {g g' : Y → ℝ≥0∞} (h : ∀ x ∈ V.Ω, g x ≤ g' x) :
    V.paired_integrals_eq_diagonal g ≤ V.paired_integrals_eq_diagonal g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

lemma integral_const_mul_1 {Y : Type} {k : ℕ} (V : BoundaryClosedFlags Y k) (a : ℝ≥0∞) (ha : a ≠ ⊤) (g : Y → ℝ≥0∞) :
    V.paired_integrals_eq_diagonal (fun x => a * g x) = a * V.paired_integrals_eq_diagonal g := by
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' a _ ha

end analytic_volume_condition_holds

namespace analytic_volume_condition_holds

variable {X : Type} [TopologicalSpace X]

lemma interpolation_bound_of_height {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) : LinearMap.det (diagonal_linear_map d) ≠ 0 := by
  have h : diagonal_linear_map d ∘ₗ diagonal_linear_map d⁻¹ = LinearMap.id :=
    LinearMap.ext fun ξ => by simp [diagonal_map_apply, scale_inv_cancel hd]
  intro h0
  have := congrArg LinearMap.det h
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
  exact zero_ne_one this

lemma hyperbolic_bound_nonneg {k : ℕ} (v : Space_1 k) : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun _ _ => by positivity

lemma separated_basis_of_radial_contraction (l : EquivariantRadialContraction) {k : ℕ} {U : BoundaryClosedFlags X k} (hU : U.radial_contraction_condition) : U.SeparatedBasisData U.α := by
  refine ⟨k + 1, (Fin.cons (fun _ : X => (1 : ℂ)) (fun (i : Fin k) (x : X) => U.p x i) :
    Fin (k + 1) → X → ℂ), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (l.germ_control_of_bounded_norm k X U hU).1 (MvPolynomial.C 1)
    · simpa using (l.germ_control_of_bounded_norm k X U hU).1 (MvPolynomial.X j)
  · intro x _
    have h : w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (Fin.cons (fun _ : X => (1 : ℂ))
        (fun (i : Fin k) (x : X) => U.p x i) : Fin (k + 1) → X → ℂ) x = 1 + exists_bounded_radical_certificate (U.p x) := by
      simp [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, Fin.sum_univ_succ]
    refine ⟨by rw [h]; linarith [hyperbolic_bound_nonneg (U.p x)], by rw [h]; rfl⟩

def det_scaled_evaluations_eq_smul {n : ℕ} (δ : ℝ) (ξ : Space_1 (n + 1)) : ℝ := ((1 + exists_bounded_radical_certificate (scaled_from_cols_weight_le (exists_continuous_polynomial_divided_difference n δ) ξ)) ^ 2)⁻¹

lemma continuous_scaling_factor (n : ℕ) (i : Fin (n + 1)) : Continuous fun δ : ℝ => exists_continuous_polynomial_divided_difference n δ i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [exists_continuous_polynomial_divided_difference] using continuous_const
  · simpa [exists_continuous_polynomial_divided_difference] using continuous_id'

lemma continuous_linear_coeff_vector (n : ℕ) : Continuous fun q : ℝ × Space_1 (n + 1) => det_scaled_evaluations_eq_smul q.1 q.2 := by
  unfold det_scaled_evaluations_eq_smul exists_bounded_radical_certificate scaled_from_cols_weight_le
  refine Continuous.inv₀ ?_ (fun q => ?_)
  · refine (continuous_const.add (continuous_finsetSum _ fun i _ => ?_)).pow 2
    exact ((Complex.continuous_ofReal.comp ((continuous_scaling_factor n i).comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)).norm.pow 2
  · positivity

lemma initial_coordinate_weight {n : ℕ} (ξ : Space_1 (n + 1)) : det_scaled_evaluations_eq_smul 0 ξ = ((1 + ‖ξ 0‖ ^ 2) ^ 2)⁻¹ := by
  unfold det_scaled_evaluations_eq_smul exists_bounded_radical_certificate scaled_from_cols_weight_le
  simp [Fin.sum_univ_succ, exists_continuous_polynomial_divided_difference]

lemma linear_coeff_eq_mul_det {n : ℕ} (ξ : Space_1 (n + 1)) : det_scaled_evaluations_eq_smul 1 ξ = ((1 + exists_bounded_radical_certificate ξ) ^ 2)⁻¹ := by
  have : scaled_from_cols_weight_le (exists_continuous_polynomial_divided_difference n 1) ξ = ξ := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [scaled_from_cols_weight_le, exists_continuous_polynomial_divided_difference]
  rw [det_scaled_evaluations_eq_smul, this]

lemma linear_coefficient_comparison {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (ξ : Space_1 (n + 1)) : det_scaled_evaluations_eq_smul 1 ξ ≤ det_scaled_evaluations_eq_smul δ ξ := by
  rw [linear_coeff_eq_mul_det]; unfold det_scaled_evaluations_eq_smul
  have hle : exists_bounded_radical_certificate (scaled_from_cols_weight_le (exists_continuous_polynomial_divided_difference n δ) ξ) ≤ exists_bounded_radical_certificate ξ := by
    unfold exists_bounded_radical_certificate scaled_from_cols_weight_le
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : |exists_continuous_polynomial_divided_difference n δ i| ≤ 1 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [exists_continuous_polynomial_divided_difference]
      · simp [exists_continuous_polynomial_divided_difference, abs_of_nonneg h0, h1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have := sq_nonneg ‖ξ i‖
    have h2 : |exists_continuous_polynomial_divided_difference n δ i| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (exists_continuous_polynomial_divided_difference n δ i)]
    nlinarith
  have := hyperbolic_bound_nonneg (scaled_from_cols_weight_le (exists_continuous_polynomial_divided_difference n δ) ξ)
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma coordinate_weight_pos_1 {n : ℕ} (δ : ℝ) (ξ : Space_1 (n + 1)) : 0 < det_scaled_evaluations_eq_smul δ ξ := by
  unfold det_scaled_evaluations_eq_smul; have := hyperbolic_bound_nonneg (scaled_from_cols_weight_le (exists_continuous_polynomial_divided_difference n δ) ξ)
  positivity

lemma vanishing_weight_eq_exp {Y : Type} {k : ℕ} (V : BoundaryClosedFlags Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ) (m : ℕ)
    (x : Y) : V.vanishing_of_torsion_vanishing g 0 m x = ENNReal.ofReal (((1 + exists_bounded_radical_certificate (V.p x)) ^ m)⁻¹) := by
  unfold BoundaryClosedFlags.vanishing_of_torsion_vanishing
  have := hyperbolic_bound_nonneg (V.p x)
  rw [neg_zero, ENNReal.rpow_zero, one_mul, ENNReal.ofReal_inv_of_pos (by positivity)]

lemma vanishing_weight_zero_le_one {Y : Type} {k : ℕ} (V : BoundaryClosedFlags Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ)
    (m : ℕ) (x : Y) : V.vanishing_of_torsion_vanishing g 0 m x ≤ 1 := by
  rw [vanishing_weight_eq_exp]
  have := hyperbolic_bound_nonneg (V.p x)
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))

lemma exponential_norm_product_coercion (z : ℂ) (w : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal w = ENNReal.ofReal (‖z‖ ^ 2 * w) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma exp_neg_two_log {a : ℝ} (ha : 0 < a) : Real.exp (-(2 * Real.log a)) = (a ^ 2)⁻¹ := by
  rw [Real.exp_neg, show 2 * Real.log a = Real.log (a ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

lemma con_101 (x : GermEmbedding) {n : ℕ} {U : BoundaryClosedFlags X (n + 1)} (t : ℂ) (hU : U.radial_contraction_condition)
    (hΔ : (U.slice (Pi.single 0 t)).Δ ≠ 0) (f : X → ℂ) (hf : f ∈ (U.slice (Pi.single 0 t)).exists_spanning_families_of_power_bound 0) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ F, U.DifferentiablePointGerm F ∧ (∀ x ∉ U.Ω, F x = 0) ∧
      EqOn F f (U.slice (Pi.single 0 t)).Ω ∧
      U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * det_scaled_evaluations_eq_smul δ (U.p x))) ≤ K := by
  obtain ⟨C, hC⟩ := x n
  obtain ⟨hfh, eq_zero_of_rat_mul_integral, hfm⟩ := hf
  have h_loc_6119 : (U.slice (Pi.single 0 t)).paired_integrals_eq_diagonal (fun x => ‖f x‖ₑ ^ 2) < ⊤ := by
    simpa using hfm
  refine ⟨C * ENNReal.ofReal (1 + exists_bounded_radical_certificate (Pi.single 0 t : Space_1 (n + 1))) *
    (U.slice (Pi.single 0 t)).paired_integrals_eq_diagonal (fun x => ‖f x‖ₑ ^ 2), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h_loc_6119.ne
  intro δ hδ hδ1
  have hd : ∀ i, exists_continuous_polynomial_divided_difference n δ i ≠ 0 := scaling_factor_ne_zero hδ.ne'
  have hd' : ∀ _ : Fin n, δ ≠ 0 := fun _ => hδ.ne'
  have hVs : (derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)).radial_contraction_condition := radial_contraction_base_change U hd hU
  have h_ne_zero_400 : ((derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := slice_base_change_delta_ne_zero U t hδ.ne' hΔ
  have hmem : f ∈ ((derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)).slice (Pi.single 0 t)).exists_polynomial_of_independent_ratios
      (((derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)).slice (Pi.single 0 t)).vanishing_of_torsion_vanishing (fun i : Empty => i.elim) 0 1) := by
    refine ⟨differentiable_point_germ_restrict _ _ hd' (slice_domain_eq_of_coordinate_change U t δ) (slice_base_change_apply U t δ) hfh, ?_, ?_⟩
    · intro x hx; exact eq_zero_of_rat_mul_integral x (by rwa [slice_domain_eq_of_coordinate_change] at hx)
    · rw [volume_diagonal_scaling (U.slice (Pi.single 0 t)) _ hd' (slice_domain_eq_of_coordinate_change U t δ) (slice_base_change_apply U t δ)]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (weighted_integral_mono _ fun x _ => ?_) h_loc_6119)
      calc ‖f x‖ₑ ^ 2 *
            ((derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)).slice (Pi.single 0 t)).vanishing_of_torsion_vanishing (fun i : Empty => i.elim) 0 1 x
          ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact vanishing_weight_zero_le_one _ _ _ _
        _ = ‖f x‖ₑ ^ 2 := mul_one _
  obtain ⟨F, hF, h_lt_1145, h_ne_zero_193⟩ := hC X (derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)) (Pi.single 0 t) Empty (fun i => i.elim) 0 1
    hVs h_ne_zero_400 (fun i => i.elim) le_rfl le_rfl f hmem
  refine ⟨F, ?_, hF.2.1, ?_, ?_⟩
  · exact differentiable_point_germ_restrict (derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)) U (d := (exists_continuous_polynomial_divided_difference n δ)⁻¹) (fun i => inv_ne_zero (hd i)) rfl
      (fun x => (scale_inv_scale hd _).symm) hF.1
  · intro x hx; exact h_lt_1145 (by rwa [slice_domain_eq_of_coordinate_change])
  · rw [volume_diagonal_scaling U (derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)) hd rfl (fun x => rfl),
      volume_diagonal_scaling (U.slice (Pi.single 0 t)) _ hd' (slice_domain_eq_of_coordinate_change U t δ) (slice_base_change_apply U t δ), inverse_scaling_determinant_eq] at h_ne_zero_193
    have h_loc_8506 : ENNReal.ofReal |(LinearMap.det (diagonal_linear_map (fun _ : Fin n => δ)⁻¹))⁻¹| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.2 (inv_ne_zero (interpolation_bound_of_height fun i => inv_ne_zero (hd' i)))
    have hint : U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * det_scaled_evaluations_eq_smul δ (U.p x))) =
        U.paired_integrals_eq_diagonal (fun x => ‖F x‖ₑ ^ 2 *
          (derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)).vanishing_of_torsion_vanishing (fun i : Empty => i.elim) 0 (1 + 1) x) := by
      congr 1; funext x; rw [vanishing_weight_eq_exp, exponential_norm_product_coercion]; rfl
    rw [hint]
    refine (ENNReal.mul_le_mul_iff_right h_loc_8506 ENNReal.ofReal_ne_top).1 (h_ne_zero_193.trans ?_)
    rw [mul_left_comm]
    gcongr
    refine weighted_integral_mono _ fun x _ => ?_
    calc ‖f x‖ₑ ^ 2 * ((derivation_frame_base_change U (exists_continuous_polynomial_divided_difference n δ)).slice (Pi.single 0 t)).vanishing_of_torsion_vanishing (fun i : Empty => i.elim) 0 1 x
        ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact vanishing_weight_zero_le_one _ _ _ _
      _ = ‖f x‖ₑ ^ 2 := mul_one _


lemma prime_specialization_of_uniformizer : analytic_volume_condition := by
  intro l x n X _ U t hU hΔ f hf
  obtain ⟨K, hK, exists_square_parameter_configuration⟩ := con_101 x t hU hΔ f hf
  have hδ : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩
  choose valuation_tuple_relation h_loc_577 hF0 h_lt_1145 h_monic_9 using fun k : ℕ => exists_square_parameter_configuration _ (hδ k).1 (hδ k).2
  have h_cont_99 : ContinuousOn U.p U.Ω := (l.analytic_family_specialization_1 _ X U hU).1
  have h_cont_31 : ∀ δ, ContinuousOn (fun x => det_scaled_evaluations_eq_smul δ (U.p x)) U.Ω := fun δ =>
    ((continuous_linear_coeff_vector n).comp (continuous_const.prodMk continuous_id)).comp_continuousOn h_cont_99
  let φ : X → ℝ := (2 : ℝ) • U.α
  have h_loc_3113 : U.IsMeromorphicUnitAtCusp φ := Submodule.smul_mem _ _ (Submodule.subset_span (separated_basis_of_radial_contraction l hU))
  obtain ⟨hfin, -⟩ := (l.module_condition _ X U hU).2 φ h_loc_3113
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x, Real.exp (-φ x) = det_scaled_evaluations_eq_smul 1 (U.p x) := fun x => by
    have := hyperbolic_bound_nonneg (U.p x)
    rw [linear_coeff_eq_mul_det]
    exact exp_neg_two_log (by positivity)
  have h_cont_88 : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) U.Ω := by
    simp_rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]; exact ENNReal.continuous_ofReal.comp_continuousOn (h_cont_31 1)
  have h_mem_649 : ∀ v ∈ Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ), v ∈ U.exists_spanning_families_of_power_bound φ := by
    intro v wed_100
    have h1 := (l.mass _ X U hU).2.1 _ h_cont_88
    have h2 : v ∈ (Submodule.span ℂ (U.exists_polynomial_of_independent_ratios fun x => ENNReal.ofReal (Real.exp (-φ x))) :
      Set (X → ℂ)) := wed_100
    rw [h1] at h2; exact h2
  have h_loc_4514 : ∀ F : X → ℂ, U.paired_integrals_eq_diagonal (fun x => ‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * det_scaled_evaluations_eq_smul 1 (U.p x))) := fun F => by
    congr 1; funext x; rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, exponential_norm_product_coercion]
  have h_le_3549 : ∀ (k : ℕ) (F : X → ℂ), U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * det_scaled_evaluations_eq_smul 1 (U.p x))) ≤
      U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * det_scaled_evaluations_eq_smul (1 / ((k : ℝ) + 1)) (U.p x))) := fun k F =>
    weighted_integral_mono _ fun x _ => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (linear_coefficient_comparison (hδ k).1.le (hδ k).2 _) (sq_nonneg _))
  have h_le_891 : ∀ k, valuation_tuple_relation k ∈ Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ) := fun k =>
    Submodule.subset_span ⟨h_loc_577 k, hF0 k, by
      rw [h_loc_4514]; exact lt_of_le_of_lt ((h_le_3549 k _).trans (h_monic_9 k)) hK.lt_top⟩
  let B := Module.finBasis ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ))
  let G : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ))) → ℂ) → X → ℂ :=
    fun c x => ∑ i, c i * (B i : X → ℂ) x
  have h_le_2615 : ∀ c, G c = ((B.equivFun.symm c : Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ)) : X → ℂ) := by
    intro c; funext x; simp [G, Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  have h_mem_226 : ∀ c, G c ∈ U.exists_spanning_families_of_power_bound φ := fun c => h_le_2615 c ▸ h_mem_649 _ (B.equivFun.symm c).2
  have h_cont_110 : ∀ c, ContinuousOn (G c) U.Ω := fun c =>
    (l.analytic_family_specialization_1 _ X U hU).2.2.2.2.2.1 _ (h_mem_226 c).1
  have h_ne_zero_1114 : ∀ x, Continuous fun c => G c x := fun x =>
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have h_cont_105 : ∀ c δ, ContinuousOn (fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * det_scaled_evaluations_eq_smul δ (U.p x))) U.Ω :=
    fun c δ => ENNReal.continuous_ofReal.comp_continuousOn (((h_cont_110 c).norm.pow 2).mul (h_cont_31 δ))
  let cF : ℕ → Fin (Module.finrank ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ))) → ℂ :=
    fun k => B.equivFun ⟨valuation_tuple_relation k, h_le_891 k⟩
  have h_loc_23403 : ∀ k, G (cF k) = valuation_tuple_relation k := by intro k; rw [h_le_2615]; simp [cF]
  let mem_sup_multiples_iff : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ))) → ℂ) → ℝ≥0∞ :=
    fun c => U.paired_integrals_eq_diagonal fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * det_scaled_evaluations_eq_smul 1 (U.p x))
  have h_le_4638 : ∀ k, mem_sup_multiples_iff (cF k) ≤ K := fun k => by
    simp only [mem_sup_multiples_iff]; rw [h_loc_23403]; exact (h_le_3549 k _).trans (h_monic_9 k)
  have h_loc_8111 : ∀ (r : ℝ) c, mem_sup_multiples_iff ((r : ℂ) • c) = ENNReal.ofReal (r ^ 2) * mem_sup_multiples_iff c := by
    intro r c
    simp only [mem_sup_multiples_iff]
    rw [← integral_const_mul_1 _ _ ENNReal.ofReal_ne_top]
    congr 1; funext x
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    have : G ((r : ℂ) • c) x = r * G c x := by
      simp only [G, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
  have h_inj_118 : ∀ c, (∀ x ∈ U.Ω, G c x = 0) → c = 0 := by
    intro c hc
    have h0 : G c = 0 := funext fun x => by
      by_cases hx : x ∈ U.Ω
      · exact hc x hx
      · exact (h_mem_226 c).2.1 x hx
    rw [h_le_2615] at h0
    have : B.equivFun.symm c = 0 := Subtype.ext h0
    have h3 := congrArg B.equivFun this
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h3
  have hei_109 : ∃ lam > (0 : ℝ), ∀ u ∈ sphere (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ))) → ℂ) 1, ENNReal.ofReal lam ≤ mem_sup_multiples_iff u := by
    by_contra hcon
    push Not at hcon
    choose u hu hlt using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨u0, hu0, ψ, hψ, hlim⟩ := (isCompact_sphere _ 1).tendsto_subseq hu
    have h_le_5128 := radial_contraction_on_flags l hU (fun j x => ENNReal.ofReal (‖G (u (ψ j)) x‖ ^ 2 * det_scaled_evaluations_eq_smul 1 (U.p x)))
      (fun j => h_cont_105 _ 1) (fun x => ENNReal.ofReal (‖G u0 x‖ ^ 2 * det_scaled_evaluations_eq_smul 1 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((h_ne_zero_1114 x).tendsto u0).comp hlim).norm.pow 2).mul_const _))
    have hz : mem_sup_multiples_iff u0 = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' (f := fun J : ℕ => ENNReal.ofReal (1 / ((J : ℝ) + 1)))
        (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) fun J => ?_
      refine h_le_5128.trans (Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_))
      filter_upwards [Filter.eventually_ge_atTop J] with j hj
      refine (hlt (ψ j)).le.trans (ENNReal.ofReal_le_ofReal ?_)
      have : (J : ℝ) ≤ ψ j := by exact_mod_cast hj.trans (hψ.id_le j)
      gcongr
    have h0 := h_inj_118 u0 (vanishing_of_weighted_integral_zero l hU (G u0) (fun x => det_scaled_evaluations_eq_smul 1 (U.p x)) (h_cont_110 u0) (h_cont_31 1)
      (fun x _ => coordinate_weight_pos_1 _ _) hz)
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu0
    exact zero_ne_one hu0
  obtain ⟨lam, homogeneous_pred, h_loc_22730⟩ := hei_109
  have noe_100 : ∀ k, cF k ∈ closedBall (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ))) → ℂ) (Real.sqrt (K.toReal / lam)) := by
    intro k
    rw [mem_closedBall_zero_iff]
    by_cases h0 : cF k = 0
    · rw [h0, norm_zero]; exact Real.sqrt_nonneg _
    have hn : 0 < ‖cF k‖ := norm_pos_iff.2 h0
    have hu : ((‖cF k‖⁻¹ : ℝ) : ℂ) • cF k ∈ sphere (0 : Fin (Module.finrank ℂ
        (Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ))) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ hn.ne']
    have h1 := (h_loc_22730 _ hu).trans_eq (h_loc_8111 _ _)
    have h2 : ENNReal.ofReal lam ≤ ENNReal.ofReal (‖cF k‖⁻¹ ^ 2 * K.toReal) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK]
      gcongr
      exact h_le_4638 k
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rw [Real.le_sqrt' hn, le_div_iff₀ homogeneous_pred]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖cF k‖)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul] at h3
    linarith
  obtain ⟨c0, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall noe_100
  refine ⟨G c0, ⟨(h_mem_226 c0).1, (h_mem_226 c0).2.1, ?_⟩, ?_⟩
  · have h_loc_20142 : ∀ ξ : Space_1 (n + 1), Tendsto (fun j => det_scaled_evaluations_eq_smul (1 / ((ψ j : ℝ) + 1)) ξ) atTop
        (𝓝 (det_scaled_evaluations_eq_smul 0 ξ)) := fun ξ =>
      (((continuous_linear_coeff_vector n).comp (continuous_id.prodMk continuous_const)).tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    have h_le_5128 := radial_contraction_on_flags l hU
      (fun j x => ENNReal.ofReal (‖G (cF (ψ j)) x‖ ^ 2 * det_scaled_evaluations_eq_smul (1 / ((ψ j : ℝ) + 1)) (U.p x)))
      (fun j => h_cont_105 _ _) (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * det_scaled_evaluations_eq_smul 0 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((h_ne_zero_1114 x).tendsto c0).comp hlim).norm.pow 2).mul (h_loc_20142 (U.p x))))
    have hle : U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * det_scaled_evaluations_eq_smul 0 (U.p x))) ≤ K :=
      h_le_5128.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun j => by
        simp only [h_loc_23403]; exact h_monic_9 (ψ j)))
    refine lt_of_eq_of_lt ?_ (hle.trans_lt hK.lt_top)
    congr 1; funext x
    dsimp only
    rw [initial_coordinate_weight, ← exponential_norm_product_coercion, exp_neg_two_log (by positivity)]
  · intro x hx
    have h1 : Tendsto (fun j => G (cF (ψ j)) x) atTop (𝓝 (G c0 x)) :=
      ((h_ne_zero_1114 x).tendsto c0).comp hlim
    have h2 : (fun j => G (cF (ψ j)) x) = fun _ => f x := funext fun j => by
      rw [h_loc_23403]; exact h_lt_1145 _ hx
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

end analytic_volume_condition_holds

theorem analytic_volume_condition_holds : analytic_volume_condition := by
  open analytic_volume_condition_holds in exact prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
