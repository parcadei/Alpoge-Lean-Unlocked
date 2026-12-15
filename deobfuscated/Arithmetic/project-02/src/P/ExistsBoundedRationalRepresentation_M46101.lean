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


namespace analytic_bound_of_orbit_height

variable {Y : Type} [TopologicalSpace Y]

def up (Q : MvPolynomial (Fin 1) ℂ) : ℂ[X] := MvPolynomial.aeval (fun _ => (X : ℂ[X])) Q


lemma eval_map_lift (Q : MvPolynomial (Fin 1) ℂ) (ξ : Space_1 1) :
    MvPolynomial.eval ξ Q = (up Q).eval (ξ 0) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [up]
  | add p q hp hq => rw [map_add, hp, hq]; simp [up]
  | mul_X p i hp =>
    simp only [up, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      MvPolynomial.eval_X] at *
    rw [hp, Subsingleton.elim i 0]


lemma rescale_invariant_form_ne_zero {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) : up Q ≠ 0 := by
  intro h0
  apply hQ
  apply MvPolynomial.funext
  intro ξ
  rw [eval_map_lift, h0]
  simp


lemma eventually_eval_ne_zero_cofinite_1 {P : ℂ[X]} (hP : P ≠ 0) : ∀ᶠ T in cofinite, P.eval T ≠ 0 := by
  rw [Filter.eventually_cofinite]
  simpa using Polynomial.finite_setOfPred_isRoot hP


lemma ae_eval_ne_zero_of_ne_zero {P : ℂ[X]} (hP : P ≠ 0) : ∀ᵐ T : ℂ, P.eval T ≠ 0 := by
  rw [ae_iff]
  have h1 := (Polynomial.finite_setOfPred_isRoot hP).measure_zero volume
  simpa [Polynomial.IsRoot] using h1


lemma eventually_univariate_eval_ne_zero {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ T in cofinite, MvPolynomial.eval (fun _ => T) Q ≠ 0 := by
  filter_upwards [eventually_eval_ne_zero_cofinite_1 (rescale_invariant_form_ne_zero hQ)] with T hT
  rwa [eval_map_lift]


omit [TopologicalSpace Y] in
lemma weight_integral_eq_double_sum (F : BoundaryClosedFlags Y 1) (G : Y → ℝ≥0∞) :
    F.paired_integrals_eq_diagonal G = ∫⁻ T : ℂ, ∑' y : F.exists_nearby_value_with_bounded_finset (fun _ => T), G y := by
  have hp := (volume_preserving_funUnique (Fin 1) ℂ).symm
  have h1 := lintegral_map_equiv (μ := (volume : Measure ℂ))
    (fun ξ : Fin 1 → ℂ => ∑' y : F.exists_nearby_value_with_bounded_finset ξ, G y) (MeasurableEquiv.funUnique (Fin 1) ℂ).symm
  rw [hp.map_eq] at h1
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  exact h1


lemma boundary_polynomial_estimate (F : BoundaryClosedFlags Y 1) (hF : F.radial_contraction_condition) {A : Subalgebra ℂ ℂ⸨X⸩} (φ b : A)
    (x : Y → A →ₐ[ℂ] ℂ) (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.exists_nearby_value_with_bounded_finset T) (homogeneous_system_of_integral_extension φ (T 0)))
    (P : ℂ[X]) (hP : P ≠ 0) (G : Y → ℂ)
    (hG : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → G y = x y b / P.eval (F.p y 0)) :
    lattice_weight_sum φ b P = F.paired_integrals_eq_diagonal fun y => ‖G y‖ₑ ^ 2 := by
  have hΔ : ∀ᵐ T : ℂ, MvPolynomial.eval (fun _ => T) F.Δ ≠ 0 := by
    filter_upwards [ae_eval_ne_zero_of_ne_zero (rescale_invariant_form_ne_zero hF.1)] with T hT
    rwa [eval_map_lift]
  rw [weight_integral_eq_double_sum]
  unfold lattice_weight_sum
  refine lintegral_congr_ae ?_
  filter_upwards [hΔ, ae_eval_ne_zero_of_ne_zero hP] with T hT h_le_7061
  have hb := hx _ hT
  refine ((hb.equiv x).tsum_eq (fun w : homogeneous_system_of_integral_extension φ T => ‖w.1 b / P.eval T‖ₑ ^ 2)).symm.trans
    (tsum_congr fun y => ?_)
  have hy := y.2
  have hpy : F.p y 0 = T := congrFun (hy.2 : F.p y.1 = fun _ => T) 0
  rw [hG y.1 hy.1 (by rw [hpy]; exact h_le_7061), hpy]
  rfl


lemma laurent_deriv_ne_zero {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : laurent_series_condition k y) : aev_100 y ≠ 0 := by
  intro h0
  have h1 := LaurentSeries.derivative_iterate_coeff (R := ℂ) 1 y (-(k : ℤ) - 1)
  simp only [Function.iterate_one] at h1
  have h2 : aev_100 y = LaurentSeries.derivative ℂ y := rfl
  rw [← h2, h0] at h1
  have h4 : -(k : ℤ) - 1 + ((1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
  rw [h4, hy.1] at h1
  simp only [descPochhammer_one, Polynomial.smeval_X, HahnSeries.coeff_zero] at h1
  have hk' : (-(k : ℤ)) ≠ 0 := by omega
  have h3 : ((-(k : ℤ)) • (1 : ℂ)) ≠ 0 := by
    rw [zsmul_eq_mul, mul_one]; exact_mod_cast hk'
  apply h3
  convert h1.symm using 2
  simp


lemma order_affine_neg {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : laurent_series_condition k y) : y.order < 0 := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have h2 := HahnSeries.order_le_of_coeff_ne_zero h1
  omega

lemma map_aeval_eq_eval {A : Subalgebra ℂ ℂ⸨X⸩} (w : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) :
    w (aeval φ q) = q.eval (w φ) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]

lemma radical_bound_nonneg_1 {n : ℕ} (ξ : Space_1 n) : 0 ≤ exists_bounded_radical_certificate ξ := by
  unfold exists_bounded_radical_certificate
  positivity

lemma valuation_evaluation_bounded_by_coefficients {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ ξ : Space_1 n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + exists_bounded_radical_certificate ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h0 := radical_bound_nonneg_1 ξ
  have h1 : 1 ≤ 1 + exists_bounded_radical_certificate ξ := le_add_of_nonneg_right h0
  have hi : ∀ i, ‖ξ i‖ ≤ 1 + exists_bounded_radical_certificate ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ exists_bounded_radical_certificate ξ := by
      unfold exists_bounded_radical_certificate
      exact Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ = ∏ i ∈ d.support, ‖ξ i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, (1 + exists_bounded_radical_certificate ξ) ^ d i := by
        gcongr with i
        exact hi i
    _ = (1 + exists_bounded_radical_certificate ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + exists_bounded_radical_certificate ξ) ^ Q.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

lemma differentiable_of_discriminant_multiple {n : ℕ} (U : BoundaryClosedFlags Y n) (f : Y → ℂ) (E c : ℕ) (hf : U.DifferentiablePointGerm f)
    (hb : (fun y => MvPolynomial.eval (U.p y) U.Δ ^ E * f y) ∈ U.derivation_coordinate_valuation ((c : ℝ) • U.α)) :
    U.is_differentiable_function f := by
  obtain ⟨-, -, C0, analytic_geometry⟩ := hb
  obtain ⟨K, hK0, hK⟩ := valuation_evaluation_bounded_by_coefficients U.Δ
  refine ⟨hf, E + c, K ^ c * (1 + max C0 0), fun y hy => ?_⟩
  have h_loc_24386 := radical_bound_nonneg_1 (U.p y)
  have hX1 : 1 ≤ 1 + exists_bounded_radical_certificate (U.p y) := le_add_of_nonneg_right h_loc_24386
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (((c : ℝ) • U.α) y) = (1 + exists_bounded_radical_certificate (U.p y)) ^ c := by
    simp only [Pi.smul_apply, smul_eq_mul, BoundaryClosedFlags.α]
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have h1 := analytic_geometry y hy
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at h1
  have h_loc_8274 : 1 ≤ (1 + exists_bounded_radical_certificate (U.p y)) ^ c := one_le_pow₀ hX1
  have first_period_eq := le_max_right C0 0
  have hM1 := le_max_left C0 0
  have ht : ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ ≤ (1 + max C0 0) * (1 + exists_bounded_radical_certificate (U.p y)) ^ c := by
    set t := ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖
    have exc_101 : 0 ≤ t := norm_nonneg _
    by_cases h : t ≤ 1
    · nlinarith
    · have h' := not_le.mp h
      nlinarith
  have hD : ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c ≤
      K ^ c * (1 + exists_bounded_radical_certificate (U.p y)) ^ (U.Δ.totalDegree * c) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK _) c
  have h_le_3087 : U.Δ.totalDegree * c + c ≤ (E + c) * (U.Δ.totalDegree + 1) := by
    nlinarith [Nat.zero_le (E * U.Δ.totalDegree), Nat.zero_le E]
  calc ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ (E + c) * ‖f y‖
        = ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c * ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ := by
          rw [norm_mul, norm_pow]; ring
    _ ≤ (K ^ c * (1 + exists_bounded_radical_certificate (U.p y)) ^ (U.Δ.totalDegree * c)) *
          ((1 + max C0 0) * (1 + exists_bounded_radical_certificate (U.p y)) ^ c) :=
        mul_le_mul hD ht (norm_nonneg _) (by positivity)
    _ = K ^ c * (1 + max C0 0) * (1 + exists_bounded_radical_certificate (U.p y)) ^ (U.Δ.totalDegree * c + c) := by ring
    _ ≤ K ^ c * (1 + max C0 0) * (1 + exists_bounded_radical_certificate (U.p y)) ^ ((E + c) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 h_le_3087) (by positivity)

lemma differentiable_function_pow (hl : EquivariantRadialContraction) {n : ℕ} (U : BoundaryClosedFlags Y n) (hU : U.radial_contraction_condition) (f : Y → ℂ)
    (hf : U.is_differentiable_function f) (j : ℕ) : U.is_differentiable_function fun y => f y ^ j := by
  have hm := hl.germ_control_of_bounded_norm n Y U hU
  induction j with
  | zero => exact hm.2.2.1 _ _ (hm.1 1) (fun y _ => by simp)
  | succ j ih => exact hm.2.2.1 _ _ (hm.2.1 _ _ ih hf).2 (fun y _ => by simp [pow_succ])

lemma differentiable_germ_linear_combination_2 {n : ℕ} (U : BoundaryClosedFlags Y n) {ι : Type} [Fintype ι] (h : ι → Y → ℂ) (c : ι → ℂ)
    (hh : ∀ i, U.DifferentiablePointGerm (h i)) : U.DifferentiablePointGerm fun y => ∑ i, c i * h i y := by
  intro O σ hs
  have e : (fun y => ∑ i, c i * h i y) ∘ σ = fun ξ => ∑ i, c i * (h i ∘ σ) ξ := rfl
  rw [e]
  exact DifferentiableOn.fun_sum (fun i _ => ((hh i) O σ hs).const_mul (c i))

lemma differentiable_point_germ_fiber_sum (hl : EquivariantRadialContraction) {n : ℕ} (U : BoundaryClosedFlags Y n) (hU : U.radial_contraction_condition) (h : Y → ℂ)
    (hh : U.DifferentiablePointGerm h) : U.DifferentiablePointGerm fun y => ∑ᶠ y' ∈ U.exists_nearby_value_with_bounded_finset (U.p y), h y' := by
  have hs := hl.analytic_family_specialization_1 n Y U hU
  intro O σ hσ
  obtain ⟨hO, -, h_mem_537⟩ := hσ
  intro h_loc_24935 h_ne_zero_246
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO h_loc_24935 h_ne_zero_246
  have hΔ : ∀ ξ ∈ ball h_loc_24935 r, MvPolynomial.eval ξ U.Δ ≠ 0 := fun ξ hξ => by
    have h1 := hU.2.1 _ (h_mem_537 ξ (hball hξ)).1
    rwa [(h_mem_537 ξ (hball hξ)).2] at h1
  obtain ⟨τ, hτ, hbij⟩ := hs.2.2.1 (ball h_loc_24935 r) isOpen_ball (convex_ball h_loc_24935 r) hΔ
  have heq : EqOn (fun ξ => ∑ i, h (τ i ξ))
      ((fun y => ∑ᶠ y' ∈ U.exists_nearby_value_with_bounded_finset (U.p y), h y') ∘ σ) (ball h_loc_24935 r) := by
    intro ξ hξ
    simp only [Function.comp, (h_mem_537 ξ (hball hξ)).2]
    rw [← finsum_mem_eq_of_bijOn (fun i => τ i ξ) (hbij ξ hξ) (fun i _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have hd : DifferentiableOn ℂ (fun ξ => ∑ i, h (τ i ξ)) (ball h_loc_24935 r) :=
    DifferentiableOn.fun_sum fun i _ => hh _ _ (hτ i)
  exact ((hd.congr fun ξ hξ => (heq hξ).symm).differentiableAt
    (ball_mem_nhds h_loc_24935 hr)).differentiableWithinAt

lemma radial_contraction_preserves_differentiability (hl : EquivariantRadialContraction) {n : ℕ} (U : BoundaryClosedFlags Y n) (hU : U.radial_contraction_condition) (h : Y → ℂ)
    (hh : U.is_differentiable_function h) : U.is_differentiable_function fun y => ∑ᶠ y' ∈ U.exists_nearby_value_with_bounded_finset (U.p y), h y' := by
  have hs := hl.analytic_family_specialization_1 n Y U hU
  obtain ⟨h_loc_23680, a, C, hb⟩ := hh
  refine ⟨differentiable_point_germ_fiber_sum hl U hU h h_loc_23680, a, U.finrank_adjoin_le_card_of_galois_labels * max C 0, fun x hx => ?_⟩
  have hfin := hU.2.2.2 (U.p x)
  have hcard : hfin.toFinset.card = U.finrank_adjoin_le_card_of_galois_labels := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hs.2.1 _ (hU.2.1 x hx)
  set B := (1 + exists_bounded_radical_certificate (U.p x)) ^ (a * (U.Δ.totalDegree + 1))
  have hn : 0 ≤ exists_bounded_radical_certificate (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := pow_nonneg (by linarith) _
  show _ * ‖∑ᶠ y' ∈ U.exists_nearby_value_with_bounded_finset (U.p x), h y'‖ ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖∑ y' ∈ hfin.toFinset, h y'‖
      ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ∑ y' ∈ hfin.toFinset, ‖h y'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ y' ∈ hfin.toFinset, ‖MvPolynomial.eval (U.p y') U.Δ‖ ^ a * ‖h y'‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' hy' => ?_
        rw [(hfin.mem_toFinset.1 hy').2]
    _ ≤ ∑ y' ∈ hfin.toFinset, max C 0 * B := by
        refine Finset.sum_le_sum fun y' hy' => ?_
        have h_loc_10606 := hfin.mem_toFinset.1 hy'
        have h1 := hb y' h_loc_10606.1
        rw [h_loc_10606.2] at h1 ⊢
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    _ = U.finrank_adjoin_le_card_of_galois_labels * max C 0 * B := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]

lemma radial_contraction_germ_pair (hl : EquivariantRadialContraction) (F : BoundaryClosedFlags Y 1) (hF : F.radial_contraction_condition) (f g : Y → ℂ)
    (hf : F.DifferentiablePointGerm f) (hg : F.DifferentiablePointGerm g) (P : ℂ[X]) (hP : P ≠ 0)
    (h : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → f y = g y) : ∀ y ∈ F.Ω, f y = g y := by
  have hs := hl.analytic_family_specialization_1 1 Y F hF
  intro y hy
  have hopen : IsOpen {ξ : Space_1 1 | MvPolynomial.eval ξ F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (F.p y) (hF.2.1 y hy)
  obtain ⟨τ, hτ, hbij⟩ :=
    hs.2.2.1 (ball (F.p y) r) isOpen_ball (convex_ball _ r) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij (F.p y) (mem_ball_self hr)).surjOn
    (show y ∈ F.exists_nearby_value_with_bounded_finset (F.p y) from ⟨hy, rfl⟩)
  have hcf : ContinuousOn (f ∘ τ i) (ball (F.p y) r) := (hf _ _ (hτ i)).continuousOn
  have hcg : ContinuousOn (g ∘ τ i) (ball (F.p y) r) := (hg _ _ (hτ i)).continuousOn
  let Z : Set (Space_1 1) := (fun ζ : Space_1 1 => ζ 0) ⁻¹' {T | P.IsRoot T}
  have int_109 : Z.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot hP).preimage fun a _ b _ hab => ?_
    funext j
    rw [Subsingleton.elim j 0]
    exact hab
  have h_loc_5482 : EqOn (f ∘ τ i) (g ∘ τ i) (ball (F.p y) r ∩ Zᶜ) := fun ζ hζ => by
    have h1 := (hτ i).2.2 ζ hζ.1
    simp only [Function.comp]
    refine h _ h1.1 ?_
    rw [h1.2]
    exact hζ.2
  have hsub : ball (F.p y) r ⊆ closure (ball (F.p y) r ∩ Zᶜ) :=
    (int_109.countable.dense_compl ℂ).open_subset_closure_inter isOpen_ball
  have h2 := h_loc_5482.of_subset_closure hcf hcg inter_subset_left hsub (mem_ball_self hr)
  simpa [Function.comp, hi] using h2

lemma exists_bounded_rational_representation (hl : EquivariantRadialContraction) {n : ℕ} (U : BoundaryClosedFlags Y n) (hU : U.radial_contraction_condition) (exists_weighted_homogeneous_monic_relation : 0 < U.finrank_adjoin_le_card_of_galois_labels)
    (t : Space_1 n → ℂ) (ht : U.is_differentiable_function fun y => t (U.p y)) :
    ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      MvPolynomial.eval ξ U.Δ ^ a * t ξ = MvPolynomial.eval ξ R := by
  obtain ⟨a, P, hP⟩ := (hl.germ_control_of_bounded_norm n Y U hU).2.2.2.1 _ ht
  have hcard := (hl.analytic_family_specialization_1 n Y U hU).2.1
  refine ⟨a, MvPolynomial.C (-((U.finrank_adjoin_le_card_of_galois_labels : ℂ)⁻¹)) * P.coeff (U.finrank_adjoin_le_card_of_galois_labels - 1), fun ξ hξ => ?_⟩
  set w := MvPolynomial.eval ξ U.Δ ^ a * t ξ
  have height_bound_prod : ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = (s - w) ^ U.finrank_adjoin_le_card_of_galois_labels := by
    intro s
    rw [hP ξ hξ s, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    have h1 : ∀ y ∈ (hU.2.2.2 ξ).toFinset,
        s - MvPolynomial.eval ξ U.Δ ^ a * t (U.p y) = s - w := by
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      rw [hy.2]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, ← hcard ξ hξ,
      Set.ncard_eq_toFinset_card _ (hU.2.2.2 ξ)]
  have exists_mvpolynomial_of_bivariate : P.map (MvPolynomial.eval ξ) = (X + C (-w)) ^ U.finrank_adjoin_le_card_of_galois_labels := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_map, height_bound_prod, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_add_neg]
  have co_mul_vec_eq_map_of_real_mul_vec := congrArg (fun q : ℂ[X] => q.coeff (U.finrank_adjoin_le_card_of_galois_labels - 1)) exists_mvpolynomial_of_bivariate
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_add_C_pow] at co_mul_vec_eq_map_of_real_mul_vec
  have hm : U.finrank_adjoin_le_card_of_galois_labels - (U.finrank_adjoin_le_card_of_galois_labels - 1) = 1 := by omega
  rw [hm, pow_one, Nat.choose_symm_of_eq_add (show U.finrank_adjoin_le_card_of_galois_labels = (U.finrank_adjoin_le_card_of_galois_labels - 1) + 1 by omega),
    Nat.choose_one_right] at co_mul_vec_eq_map_of_real_mul_vec
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, co_mul_vec_eq_map_of_real_mul_vec]
  have hd : (U.finrank_adjoin_le_card_of_galois_labels : ℂ) ≠ 0 := Nat.cast_ne_zero.2 exists_weighted_homogeneous_monic_relation.ne'
  field_simp

lemma exists_polynomial_after_clearing_discriminant {n : ℕ} {ι : Type} [Finite ι] (Δ : MvPolynomial (Fin n) ℂ) (t : ι → Space_1 n → ℂ)
    (h : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ R) :
    ∃ (a : ℕ) (R : ι → MvPolynomial (Fin n) ℂ), ∀ i ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ (R i) := by
  choose a R hR using h
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup a, fun i => Δ ^ (Finset.univ.sup a - a i) * R i, fun i ξ hξ => ?_⟩
  have hle : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, ← hR i ξ hξ, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle]

lemma vandermonde_adjugate_mul_vec_identity {m : ℕ} (v w : Fin m → ℂ) (c : ℂ) :
    (Matrix.vandermonde v).mulVec
      ((c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).adjugate.mulVec
        (c • (Matrix.vandermonde v).transpose.mulVec w)) =
      (c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).det • w := by
  set V := Matrix.vandermonde v
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  have key : V * (c • (V.transpose * V)).adjugate * (c • V.transpose) =
      (c • (V.transpose * V)).det • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.adjugate_smul, Matrix.adjugate_mul_distrib, Matrix.det_smul, Matrix.det_mul,
      Fintype.card_fin]
    have hc : c ^ (m - 1) * c = c ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    calc V * (c ^ (m - 1) • (V.adjugate * V.transpose.adjugate)) * (c • V.transpose)
        = (c ^ (m - 1) * c) • ((V * V.adjugate) * (V.transpose.adjugate * V.transpose)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          rw [mul_comm c]
      _ = _ := by
          rw [Matrix.mul_adjugate, Matrix.adjugate_mul, hc, smul_mul_smul_comm, Matrix.one_mul,
            smul_smul, Matrix.det_transpose]
  rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key, Matrix.smul_mulVec,
    Matrix.one_mulVec]

lemma binary_map_height_bound (hl : EquivariantRadialContraction) (F : BoundaryClosedFlags Y 1) (hF : F.radial_contraction_condition) (exists_weighted_homogeneous_monic_relation : 0 < F.finrank_adjoin_le_card_of_galois_labels) (u f : Y → ℂ)
    (hu : F.is_differentiable_function u) (hf : F.is_differentiable_function f) :
    ∃ (P : MvPolynomial (Fin 1) ℂ) (N : ℕ → MvPolynomial (Fin 1) ℂ),
      (∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → InjOn u (F.exists_nearby_value_with_bounded_finset ξ) → MvPolynomial.eval ξ P ≠ 0) ∧
      ∀ y ∈ F.Ω, f y * MvPolynomial.eval (F.p y) P =
        ∑ j ∈ Finset.range F.finrank_adjoin_le_card_of_galois_labels, MvPolynomial.eval (F.p y) (N j) * u y ^ j := by
  have hML := hl.germ_control_of_bounded_norm 1 Y F hF
  have h_exists_69 := hl.analytic_family_specialization_1 1 Y F hF
  let t : (Fin F.finrank_adjoin_le_card_of_galois_labels × Fin F.finrank_adjoin_le_card_of_galois_labels) ⊕ Fin F.finrank_adjoin_le_card_of_galois_labels → Space_1 1 → ℂ := Sum.elim
    (fun weighted_polynomial_degree ξ => ∑ᶠ y ∈ F.exists_nearby_value_with_bounded_finset ξ, u y ^ ((weighted_polynomial_degree.1 : ℕ) + weighted_polynomial_degree.2))
    (fun j ξ => ∑ᶠ y ∈ F.exists_nearby_value_with_bounded_finset ξ, f y * u y ^ (j : ℕ))
  have ht : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin 1) ℂ), ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 →
      MvPolynomial.eval ξ F.Δ ^ a * t i ξ = MvPolynomial.eval ξ R := by
    intro i
    apply exists_bounded_rational_representation hl F hF exists_weighted_homogeneous_monic_relation
    rcases i with weighted_polynomial_degree | j
    · exact radial_contraction_preserves_differentiability hl F hF _ (differentiable_function_pow hl F hF u hu _)
    · exact radial_contraction_preserves_differentiability hl F hF _ ((hML.2.1 f _ hf (differentiable_function_pow hl F hF u hu _)).2)
  obtain ⟨a, R, hR⟩ := exists_polynomial_after_clearing_discriminant F.Δ t ht
  let represents_uniformized_map : Matrix (Fin F.finrank_adjoin_le_card_of_galois_labels) (Fin F.finrank_adjoin_le_card_of_galois_labels) (MvPolynomial (Fin 1) ℂ) :=
    Matrix.of fun i j => R (Sum.inl (i, j))
  let is_analytic_over_of_involution_preserving : Fin F.finrank_adjoin_le_card_of_galois_labels → MvPolynomial (Fin 1) ℂ := fun j => R (Sum.inr j)
  have enum : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∃ e : Fin F.finrank_adjoin_le_card_of_galois_labels → Y, BijOn e univ (F.exists_nearby_value_with_bounded_finset ξ) := by
    intro ξ hξ
    have hopen : IsOpen {ζ : Space_1 1 | MvPolynomial.eval ζ F.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
    obtain ⟨σ, -, hσ⟩ := h_exists_69.2.2.1 (Metric.ball ξ r) Metric.isOpen_ball (convex_ball ξ r)
      (fun ζ hζ => hball hζ)
    exact ⟨fun i => σ i ξ, hσ ξ (Metric.mem_ball_self hr)⟩
  have hsum : ∀ ξ (e : Fin F.finrank_adjoin_le_card_of_galois_labels → Y), BijOn e univ (F.exists_nearby_value_with_bounded_finset ξ) → ∀ g : Y → ℂ,
      ∑ᶠ y ∈ F.exists_nearby_value_with_bounded_finset ξ, g y = ∑ l, g (e l) := by
    intro ξ e he g
    rw [← finsum_mem_eq_of_bijOn e he (fun _ _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have h_loc_21243 : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∀ e : Fin F.finrank_adjoin_le_card_of_galois_labels → Y, BijOn e univ (F.exists_nearby_value_with_bounded_finset ξ) →
      represents_uniformized_map.map (MvPolynomial.eval ξ) = (MvPolynomial.eval ξ F.Δ ^ a) •
        ((Matrix.vandermonde fun l => u (e l)).transpose * Matrix.vandermonde fun l => u (e l)) ∧
      (fun j => MvPolynomial.eval ξ (is_analytic_over_of_involution_preserving j)) = (MvPolynomial.eval ξ F.Δ ^ a) •
        (Matrix.vandermonde fun l => u (e l)).transpose.mulVec fun l => f (e l) := by
    intro ξ hξ e he
    constructor
    · ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, represents_uniformized_map, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inl, hsum ξ e he, pow_add]
    · ext j
      simp only [is_analytic_over_of_involution_preserving, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inr, hsum ξ e he]
      congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨represents_uniformized_map.det, fun j => if hj : j < F.finrank_adjoin_le_card_of_galois_labels then (represents_uniformized_map.adjugate.mulVec is_analytic_over_of_involution_preserving) ⟨j, hj⟩ else 0, ?_, ?_⟩
  · intro ξ hξ hinj
    obtain ⟨e, he⟩ := enum ξ hξ
    rw [RingHom.map_det, RingHom.mapMatrix_apply, (h_loc_21243 ξ hξ e he).1, Matrix.det_smul,
      Matrix.det_mul, Matrix.det_transpose]
    have wed_100 : Function.Injective fun l => u (e l) := fun l1 exists_square_decomposition_of_quartic h12 =>
      he.injOn (mem_univ _) (mem_univ _)
        (hinj (he.mapsTo (mem_univ _)) (he.mapsTo (mem_univ _)) h12)
    have hV := (Matrix.det_vandermonde_ne_zero_iff).2 wed_100
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hξ)) (mul_ne_zero hV hV)
  · intro y hy
    have hξ := hF.2.1 y hy
    obtain ⟨e, he⟩ := enum _ hξ
    obtain ⟨l, -, hl⟩ := he.surjOn (show y ∈ F.exists_nearby_value_with_bounded_finset (F.p y) from ⟨hy, rfl⟩)
    obtain ⟨h1, h2⟩ := h_loc_21243 _ hξ e he
    have hs := congrFun (vandermonde_adjugate_mul_vec_identity (fun l => u (e l)) (fun l => f (e l))
      (MvPolynomial.eval (F.p y) F.Δ ^ a)) l
    rw [← h1, ← h2] at hs
    have hN : ∀ j, MvPolynomial.eval (F.p y) ((represents_uniformized_map.adjugate.mulVec is_analytic_over_of_involution_preserving) j) =
        ((represents_uniformized_map.map (MvPolynomial.eval (F.p y))).adjugate.mulVec
          fun j => MvPolynomial.eval (F.p y) (is_analytic_over_of_involution_preserving j)) j := by
      intro j
      rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply (MvPolynomial.eval (F.p y)) represents_uniformized_map.adjugate,
        RingHom.map_adjugate]
      rfl
    rw [Finset.sum_range]
    simp only [Fin.is_lt, dite_true, Fin.eta, hN]
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.smul_apply,
      smul_eq_mul, hl] at hs
    rw [mul_comm, ← hs]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma laurent_algebra_map_eq_constant (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by
  show (HahnSeries.ofPowerSeries ℤ ℂ) (algebraMap ℂ (PowerSeries ℂ) c) = _
  simp [HahnSeries.ofPowerSeries_C]

lemma derivative_pairing_linear_combination {g : ℕ} (C : FixedPairDecomposition ℂ g) (φ : C.ring) (a : Fin g → C.ring) (D : ℂ[X])
    (ha : ∀ i, PeriodicSubmodule φ (a i) D (weight_pairing_of_twisted_conjugacy C i)) (c : Fin g → ℂ) :
    ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * aev_100 φ.1 = (aeval φ D).1 * ∑ i, c i • weight_pairing_of_twisted_conjugacy C i := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, laurent_algebra_map_eq_constant]
  ring

lemma exists_field_model_of_saturation (hl : EquivariantRadialContraction) (he : ArithmeticProductHypotheses) (hfl : DifferentialExactnessHypotheses) (hfe : analytic_differentiability_condition_10) {g k : ℕ}
    (C : FixedPairDecomposition ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) (F : BoundaryClosedFlags Y 1)
    (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ) (hV : C.theta_value_entry_nonvanishing) (h_le_1228 : IsIntegrallyClosed C.ring)
    (hk : 0 < k) (hφ : laurent_series_condition k φ.1) (hf : laurent_series_condition (k + 1) f.1)
    (ha : ∀ i, PeriodicSubmodule φ (a i) D (weight_pairing_of_twisted_conjugacy C i)) (hF : F.radial_contraction_condition)
    (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.exists_nearby_value_with_bounded_finset T) (homogeneous_system_of_integral_extension φ (T 0)))
    (orbit_height : F.is_differentiable_function fun y => x y f)
    (hh : ∀ i, F.DifferentiablePointGerm (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0))
    (u : Y → ℂ) (hu : u ∈ F.exists_spanning_families_of_power_bound 0) : ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, u y = ∑ i, c i * h i y := by
  rcases F.Ω.eq_empty_or_nonempty with h_mem_2487 | ⟨frame_residual, hy0⟩
  · exact ⟨0, fun y hy => by simp [h_mem_2487] at hy⟩
  have h_exists_69 := hl.analytic_family_specialization_1 1 Y F hF
  have hxφ : ∀ y ∈ F.Ω, x y φ = F.p y 0 := fun y hy =>
    (hx _ (hF.2.1 y hy)).mapsTo (show y ∈ F.exists_nearby_value_with_bounded_finset (F.p y) from ⟨hy, rfl⟩)
  have hcard : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → (F.exists_nearby_value_with_bounded_finset T).ncard = F.finrank_adjoin_le_card_of_galois_labels := h_exists_69.2.1
  have exists_weighted_homogeneous_monic_relation : 0 < F.finrank_adjoin_le_card_of_galois_labels := by
    rw [← hcard _ (hF.2.1 frame_residual hy0)]
    exact (Set.ncard_pos (hF.2.2.2 _)).2 ⟨frame_residual, hy0, rfl⟩
  obtain ⟨E, c0, h_loc_2631⟩ := hl.pointwise 1 Y F (Fin 0) Fin.elim0 hF (fun i => Fin.elim0 i)
  have hb := h_loc_2631 0 (Submodule.zero_mem _) u hu
  rw [zero_add] at hb
  have h_loc_11415 : F.is_differentiable_function u := differentiable_of_discriminant_multiple F u E c0 hu.1 hb
  obtain ⟨P, N, h_ne_107, hPN⟩ := binary_map_height_bound hl F hF exists_weighted_homogeneous_monic_relation (fun y => x y f) u orbit_height h_loc_11415
  have weight_difference_bound : laurent_subalgebra_condition C.ring g := he.field_differential_condition.1 g C hV
  obtain ⟨-, ⟨cc, hcc, -⟩, -, hsep⟩ := he.finite_coordinate_condition_8 C.ring g k φ f weight_difference_bound hk hφ hf
  have h_le_5203 := (hsep 0 (cc, Fin.elim0) hcc).1
  obtain ⟨adjoint_relation_of_local_coordinates, h_loc_3925, h_arg_11921⟩ := (h_le_5203.and (eventually_univariate_eval_ne_zero hF.1)).exists
  have hinj : InjOn (fun y => x y f) (F.exists_nearby_value_with_bounded_finset (fun _ => adjoint_relation_of_local_coordinates)) := by
    intro mixed_anticommutator_eq_scaled_delta hy1 y2 hy2 h12
    have analytic_polynomial_condition_of_special_linear := hx _ h_arg_11921
    exact analytic_polynomial_condition_of_special_linear.injOn hy1 hy2 (((hsep 0 (cc, Fin.elim0) hcc).2 adjoint_relation_of_local_coordinates).2.2 h_loc_3925 |>.injOn
      (analytic_polynomial_condition_of_special_linear.mapsTo hy1) (analytic_polynomial_condition_of_special_linear.mapsTo hy2) h12)
  have h_loc_10735 : MvPolynomial.eval (fun _ => adjoint_relation_of_local_coordinates) P ≠ 0 := h_ne_107 _ h_arg_11921 hinj
  have h_ne_zero_1234 : (up P).eval adjoint_relation_of_local_coordinates ≠ 0 := by rwa [eval_map_lift] at h_loc_10735
  have h_loc_13041 : up P ≠ 0 := fun h0 => h_ne_zero_1234 (by simp [h0])
  let b : C.ring := ∑ j ∈ Finset.range F.finrank_adjoin_le_card_of_galois_labels, aeval φ (up (N j)) * f ^ j
  have hxb : ∀ y ∈ F.Ω, x y b = u y * (up P).eval (F.p y 0) := by
    intro y hy
    simp only [b, map_sum, map_mul, map_pow, map_aeval_eq_eval, hxφ y hy, ← eval_map_lift]
    exact (hPN y hy).symm
  obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1⟩ : (F.exists_nearby_value_with_bounded_finset (fun _ => adjoint_relation_of_local_coordinates)).Nonempty := by
    rw [← Set.ncard_pos (hF.2.2.2 _), hcard _ h_arg_11921]; exact exists_weighted_homogeneous_monic_relation
  have hxP : x mixed_anticommutator_eq_scaled_delta (aeval φ (up P)) = (up P).eval adjoint_relation_of_local_coordinates := by
    rw [map_aeval_eq_eval, hxφ mixed_anticommutator_eq_scaled_delta hy1.1, hy1.2]
  have eva_108 : (aeval φ (up P)).1 ≠ 0 := by
    intro h0
    have h1 : aeval φ (up P) = 0 := Subtype.ext h0
    rw [h1, map_zero] at hxP
    exact h_ne_zero_1234 hxP.symm
  obtain ⟨ω, h_arg_13914⟩ : ∃ ω : ℂ⸨X⸩, ω = b.1 * aev_100 φ.1 / (aeval φ (up P)).1 := ⟨_, rfl⟩
  have hrep : PeriodicSubmodule φ b (up P) ω := ⟨h_loc_13041, by rw [h_arg_13914]; field_simp⟩
  have smo_100 : lattice_weight_sum φ b (up P) < ⊤ := by
    rw [boundary_polynomial_estimate F hF φ b x hx (up P) h_loc_13041 u (fun y hy hp => by
      rw [hxb y hy, mul_div_cancel_right₀ _ hp])]
    have h2 := hu.2.2
    simpa using h2
  have hω : ω ∈ filtered_piece_le_homogeneous_image C.ring := (hfe C.ring g k φ f b (up P) ω weight_difference_bound hk hφ hf h_le_1228 hrep).1 smo_100
  have h_loc_10065 := ((hfl g C hV).2.1 ω).1 hω
  let c : Fin g → ℂ := fun i => ω.coeff (localized_indicator_weight_sub_eq C i - 1 : ℤ)
  have h_loc_12887 : b.1 * aev_100 φ.1 = (aeval φ (up P)).1 * ∑ i, c i • weight_pairing_of_twisted_conjugacy C i := by
    rw [hrep.2, ← h_loc_10065]
  have hd := laurent_deriv_ne_zero hk φ.1 hφ
  refine ⟨c, ?_⟩
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    have analytic_polynomial_condition_of_special_linear : b = 0 := by
      apply Subtype.ext
      have h3 : b.1 * aev_100 φ.1 = 0 := by rw [h_loc_12887]; simp
      exact (mul_eq_zero.1 h3).resolve_right hd
    refine radial_contraction_germ_pair hl F hF u _ hu.1 (differentiable_germ_linear_combination_2 F h c fun i => (hh i).1) (up P) h_loc_13041 ?_
    intro y hy hp
    have h4 := hxb y hy
    rw [analytic_polynomial_condition_of_special_linear, map_zero] at h4
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (mul_eq_zero.1 h4.symm).resolve_right hp
  have hlo_102 : aeval φ D * b = aeval φ (up P) * ∑ i, c i • a i := by
    apply Subtype.ext
    apply mul_right_cancel₀ hd
    have e2 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * aev_100 φ.1 =
        (aeval φ D).1 * ∑ i, c i • weight_pairing_of_twisted_conjugacy C i := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
        ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, laurent_algebra_map_eq_constant]
      ring
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, mul_assoc, h_loc_12887, mul_assoc (aeval φ (up P)).1, e2]
    ring
  refine radial_contraction_germ_pair hl F hF u _ hu.1 (differentiable_germ_linear_combination_2 F h c fun i => (hh i).1) (up P * D)
    (mul_ne_zero h_loc_13041 hD) ?_
  intro y hy hp
  rw [Polynomial.eval_mul] at hp
  have hp1 := left_ne_zero_of_mul hp
  have hp2 := right_ne_zero_of_mul hp
  have h5 := congrArg (x y) hlo_102
  simp only [map_mul, map_sum, map_smul, smul_eq_mul, hxb y hy, map_aeval_eq_eval, hxφ y hy] at h5
  simp only [(hh _).2 y hy, mul_div_assoc']
  rw [← Finset.sum_div, eq_div_iff hp2]
  apply mul_left_cancel₀ hp1
  linear_combination h5

end analytic_bound_of_orbit_height

theorem analytic_bound_of_orbit_height : generator_analytic_coordinate_condition := by
  intro hl he hfl hfe g k C φ f a D H Y _ F x h hV h_le_1228 hk hφ hf ha hH hF hx orbit_height hh
  refine ⟨hH.1, fun i => (hh i).1, analytic_bound_of_orbit_height.exists_field_model_of_saturation hl he hfl hfe C φ f a D F x h hV h_le_1228
    hk hφ hf ha hF hx orbit_height hh, ?_⟩
  intro c
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    simp [BoundaryClosedFlags.paired_integrals_eq_diagonal]
  have hrep : PeriodicSubmodule φ (∑ i, c i • a i) D (∑ i, c i • weight_pairing_of_twisted_conjugacy C i) :=
    ⟨hD, analytic_bound_of_orbit_height.derivative_pairing_linear_combination C φ a D ha c⟩
  rw [← hH.2 c φ (∑ i, c i • a i) D (analytic_bound_of_orbit_height.order_affine_neg hk _ hφ) hrep]
  symm
  refine analytic_bound_of_orbit_height.boundary_polynomial_estimate F hF φ _ x hx D hrep.1 _ fun y hy _ => ?_
  simp only [map_sum, map_smul, smul_eq_mul, (hh _).2 y hy, Finset.sum_div, mul_div_assoc]

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
