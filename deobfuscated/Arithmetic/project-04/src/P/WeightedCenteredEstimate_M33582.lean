import P.ExistsValuationAdaptedCoordinates_M66415
import P.NormalizedGermEstimate_M13928
import P.LocalTaylorCoverBound_M21607
import P.TangentMinorCrossIdentity_M43411

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.Core
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X]

private def section_family_weight {N r : ℕ} (U : BoundaryClosedFlags X N) (ξ : Fin r → Space_1 N) (e : Fin r → X → ℂ) (x : X) : ℝ :=
  ∑ j, (Real.log (exists_bounded_radical_certificate (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) - Real.log (1 + exists_bounded_radical_certificate (U.p x) + ‖1 - e j x‖ ^ 2))

private lemma vector_bound_nonneg {N : ℕ} (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma radical_certificate_sub_le {N : ℕ} (v ξ : Space_1 N) : exists_bounded_radical_certificate (v - ξ) ≤ 2 * exists_bounded_radical_certificate v + 2 * exists_bounded_radical_certificate ξ := by
  unfold exists_bounded_radical_certificate
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := norm_sub_le (v k) (ξ k)
  have h2 := norm_nonneg (v k - ξ k)
  simp only [Pi.sub_apply]
  have h3 : ‖v k - ξ k‖ ^ 2 ≤ (‖v k‖ + ‖ξ k‖) ^ 2 := pow_le_pow_left₀ h2 h1 2
  nlinarith [sq_nonneg (‖v k‖ - ‖ξ k‖)]

private lemma shifted_ratio_nonneg {N : ℕ} (v ξ : Space_1 N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (exists_bounded_radical_certificate (v - ξ) + t) / (1 + exists_bounded_radical_certificate v + t) := by
  have := vector_bound_nonneg (v - ξ); have := vector_bound_nonneg v
  positivity

private lemma radical_ratio_le_shifted_radical {N : ℕ} (v ξ : Space_1 N) {t : ℝ} (ht : 0 ≤ t) :
    (exists_bounded_radical_certificate (v - ξ) + t) / (1 + exists_bounded_radical_certificate v + t) ≤ exists_bounded_radical_certificate (v - ξ) + t := by
  have := vector_bound_nonneg (v - ξ); have := vector_bound_nonneg v
  exact div_le_self (by positivity) (by linarith)

private lemma wei_123 {N : ℕ} (v ξ : Space_1 N) {t : ℝ} (ht : 0 ≤ t) :
    (exists_bounded_radical_certificate (v - ξ) + t) / (1 + exists_bounded_radical_certificate v + t) ≤ 2 + 2 * exists_bounded_radical_certificate ξ := by
  have h0 := vector_bound_nonneg v; have h1 := vector_bound_nonneg ξ; have h2 := radical_certificate_sub_le v ξ
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h1 h0, mul_nonneg h1 ht]

omit [TopologicalSpace X] in
private lemma product_kernel_formula {N r : ℕ} (U : BoundaryClosedFlags X N) (ξ : Fin r → Space_1 N) (e : Fin r → X → ℂ)
    (μ : ℕ) {w : X} (hpos : ∀ j, 0 < exists_bounded_radical_certificate (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) :
    Real.exp (μ * section_family_weight U ξ e w) =
      ∏ j, ((exists_bounded_radical_certificate (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + exists_bounded_radical_certificate (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ := by
  unfold section_family_weight
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have ha := hpos j
  have hb : 0 < 1 + exists_bounded_radical_certificate (U.p w) + ‖1 - e j w‖ ^ 2 := by have := vector_bound_nonneg (U.p w); positivity
  rw [← Real.log_div ha.ne' hb.ne', Real.exp_nat_mul, Real.exp_log (div_pos ha hb)]

private lemma exists_bounded_separating_integer (hl : EquivariantRadialContraction) (hc : IntegralityAndDegreeGrowthBounds) {N : ℕ} {U : BoundaryClosedFlags X N} (hU : U.radial_contraction_condition) {x₀ : X}
    (hx : x₀ ∈ U.Ω) : ∃ e : X → ℂ, U.is_differentiable_function e ∧ e x₀ = 1 ∧ ∀ x ∈ U.exists_nearby_value_with_bounded_finset (U.p x₀), x ≠ x₀ → e x = 0 := by
  obtain ⟨c, hc'⟩ := hc.separation N X U hU
  obtain ⟨f, hf, hf1, eq_zero_of_rat_mul_integral⟩ := hc' x₀ hx
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.germ_control_of_bounded_norm N X U hU
  have h_loc_3113 : U.IsMeromorphicUnitAtCusp ((c : ℝ) • U.α) := Submodule.smul_mem _ _ (Submodule.subset_span hα)
  obtain ⟨-, -, orbit_height, -⟩ := (hl.module_condition N X U hU).2 _ h_loc_3113
  exact ⟨f, orbit_height f (Or.inr hf), hf1, eq_zero_of_rat_mul_integral⟩

private lemma differentiable_one_sub (hl : EquivariantRadialContraction) {N : ℕ} {U : BoundaryClosedFlags X N} (hU : U.radial_contraction_condition) {f : X → ℂ}
    (hf : U.is_differentiable_function f) : U.is_differentiable_function fun x => 1 - f x := by
  obtain ⟨exists_mvpolynomial_of_bivariate, h_loc_16034, -⟩ := hl.germ_control_of_bounded_norm N X U hU
  have h := (h_loc_16034 _ _ (exists_mvpolynomial_of_bivariate (MvPolynomial.C 1)) ((h_loc_16034 _ _ (exists_mvpolynomial_of_bivariate (MvPolynomial.C (-1))) hf).2)).1
  convert h using 1
  funext x
  simp; ring

private lemma differentiable_coordinate_sub_const (hl : EquivariantRadialContraction) {N : ℕ} {U : BoundaryClosedFlags X N} (hU : U.radial_contraction_condition) (k : Fin N) (c : ℂ) :
    U.is_differentiable_function fun x => U.p x k - c := by
  obtain ⟨exists_mvpolynomial_of_bivariate, -⟩ := hl.germ_control_of_bounded_norm N X U hU
  convert exists_mvpolynomial_of_bivariate (MvPolynomial.X k - MvPolynomial.C c) using 1
  funext x; simp

private lemma differentiable_function_one (hl : EquivariantRadialContraction) {N : ℕ} {U : BoundaryClosedFlags X N} (hU : U.radial_contraction_condition) :
    U.is_differentiable_function fun _ => (1 : ℂ) := by
  obtain ⟨exists_mvpolynomial_of_bivariate, -⟩ := hl.germ_control_of_bounded_norm N X U hU
  simpa using exists_mvpolynomial_of_bivariate (MvPolynomial.C 1)

omit [TopologicalSpace X] in
private lemma shifted_coordinate_square_sum {N : ℕ} (U : BoundaryClosedFlags X N) (ξ : Space_1 N) (e : X → ℂ) (x : X) :
    sq_le_sum_norm_pow_sq (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k - ξ k) : Fin (N + 1) → X → ℂ) x =
      exists_bounded_radical_certificate (U.p x - ξ) + ‖1 - e x‖ ^ 2 := by
  unfold sq_le_sum_norm_pow_sq exists_bounded_radical_certificate
  rw [Fin.sum_univ_succ]
  simp [add_comm]

omit [TopologicalSpace X] in
private lemma augmented_coordinate_square_sum {N : ℕ} (U : BoundaryClosedFlags X N) (e : X → ℂ) (x : X) :
    sq_le_sum_norm_pow_sq (Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k)) : Fin (N + 2) → X → ℂ) x =
      1 + exists_bounded_radical_certificate (U.p x) + ‖1 - e x‖ ^ 2 := by
  unfold sq_le_sum_norm_pow_sq exists_bounded_radical_certificate
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp; ring

private lemma differentiable_family_of_positive_denominator (hl : EquivariantRadialContraction) {N r : ℕ} {U V : BoundaryClosedFlags X N} {J : X → ℂ} (hU : U.radial_contraction_and_connected)
    (hUV : U.has_unit_multiplier V J) (ξ : Fin r → Space_1 N) (e : Fin r → X → ℂ) (he : ∀ j, U.is_differentiable_function (e j))
    (hpos : ∀ j, ∀ x ∈ V.Ω, 0 < exists_bounded_radical_certificate (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) : V.regular_real_function (section_family_weight U ξ e) := by
  have hV : V.radial_contraction_condition := hUV.1
  have orbit_height : ∀ f, U.is_differentiable_function f → V.is_differentiable_function f := hUV.2.2.2.1
  obtain ⟨-, -, -, -, -, h0, -, log_height_add_le_of_finrank_le, -⟩ := hl.germ_control_of_bounded_norm N X V hV
  have hsum : ∀ B : Fin r → X → ℝ, (∀ j, V.SeparatedBasisData (B j)) → V.SeparatedBasisData fun x => ∑ j, B j x := by
    intro B hB
    have : (fun x => ∑ j, B j x) = ∑ j, B j := by funext x; simp [Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ V.SeparatedBasisData (fun a b ha hb => log_height_add_le_of_finrank_le a b ha hb) h0 fun j _ => hB j
  refine ⟨fun x => ∑ j, Real.log (exists_bounded_radical_certificate (U.p x - ξ j) + ‖1 - e j x‖ ^ 2),
    fun x => ∑ j, Real.log (1 + exists_bounded_radical_certificate (U.p x) + ‖1 - e j x‖ ^ 2), hsum _ fun j => ?_, hsum _ fun j => ?_, ?_⟩
  · refine ⟨N + 1, Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k - ξ j k), fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) i
      · simpa using orbit_height _ (differentiable_one_sub hl hU.1 (he j))
      · simpa using orbit_height _ (differentiable_coordinate_sub_const hl hU.1 k (ξ j k))
    · rw [shifted_coordinate_square_sum]; exact ⟨hpos j x hx, rfl⟩
  · refine ⟨N + 2, Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k)),
      fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
      · simpa using orbit_height _ (differentiable_function_one hl hU.1)
      · simpa using orbit_height _ (differentiable_one_sub hl hU.1 (he j))
      · simpa using orbit_height _ (differentiable_coordinate_sub_const hl hU.1 k 0)
    · rw [augmented_coordinate_square_sum]; exact ⟨by have := vector_bound_nonneg (U.p x); positivity, rfl⟩
  · funext x
    simp [section_family_weight, Finset.sum_sub_distrib]

private lemma variable_sub_constant_ne_zero {n : ℕ} (k : Fin n) (c : ℂ) : (MvPolynomial.X k - MvPolynomial.C c : MvPolynomial (Fin n) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

private lemma exists_basis_change_height_bound (hl : EquivariantRadialContraction) {n r : ℕ} {U : BoundaryClosedFlags X (n + 1)} (hU : U.radial_contraction_and_connected) (x : Fin r → X) :
    ∃ V : BoundaryClosedFlags X (n + 1), U.has_unit_multiplier V 1 ∧ V.p = U.p ∧ ∀ i, x i ∉ V.Ω := by
  set P : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (U.p (x i) 0)) with hP
  obtain ⟨exists_mvpolynomial_of_bivariate, -⟩ := hl.germ_control_of_bounded_norm (n + 1) X U hU.1
  have h_ne_107 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => variable_sub_constant_ne_zero 0 _
  have h_ne_zero_1179 : U.Δ * P ≠ 0 := mul_ne_zero hU.1.1 h_ne_107
  obtain ⟨ξ, hξ⟩ : ∃ ξ, MvPolynomial.eval ξ (U.Δ * P) ≠ 0 := by
    by_contra h
    push Not at h
    exact h_ne_zero_1179 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  rw [MvPolynomial.eval_mul, mul_ne_zero_iff] at hξ
  have hS := hl.analytic_family_specialization_1 (n + 1) X U hU.1
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have exists_weighted_homogeneous_monic_relation : 0 < U.finrank_adjoin_le_card_of_galois_labels := by
    rw [← hS.2.1 _ (hU.1.2.1 x₀ hx₀)]
    exact Set.ncard_pos (hU.1.2.2.2 _) |>.mpr ⟨x₀, hx₀, rfl⟩
  obtain ⟨w, hw⟩ : (U.exists_nearby_value_with_bounded_finset ξ).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hS.2.1 ξ hξ.1]; omega
  have hg : U.is_differentiable_function fun y => MvPolynomial.eval (U.p y) P := exists_mvpolynomial_of_bivariate P
  obtain ⟨⟨V, hUV, hp, hV⟩, -⟩ := hl.finite_index_condition_30 (n + 1) X U _ hU hg ⟨w, hw.1, by rw [hw.2]; exact hξ.2⟩
  refine ⟨V, hUV, hp, fun i hi => hV _ hi ?_⟩
  rw [hP, MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)


private lemma boundary_flags_id {m : ℕ} (U : BoundaryClosedFlags X m) : U.Isc_100 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

theorem differential_measure_formula : differential_map_of_radial_contraction := by
  intro hl hc hT n r X _ U x hU hx hxU
  choose e he using fun i => exists_bounded_separating_integer hl hc hU.1 (hxU i)
  obtain ⟨V, hUV, hp, hxV⟩ := exists_basis_change_height_bound hl hU x
  set ξ : Fin r → Space_1 (n + 1) := fun i => U.p (x i) with hξ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, h_mem_2487, _⟩, _⟩ := hUV
    rw [h_mem_2487]; exact fun w hw => hw.1
  have hpos : ∀ j, ∀ w ∈ V.Ω, 0 < exists_bounded_radical_certificate (U.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
    intro j w hw
    by_contra hle
    push Not at hle
    have h0 := vector_bound_nonneg (U.p w - ξ j)
    have h_loc_23187 := sq_nonneg ‖1 - e j w‖
    have h1 : exists_bounded_radical_certificate (U.p w - ξ j) = 0 := by linarith
    have h2 : ‖1 - e j w‖ ^ 2 = 0 := by linarith
    have hlo_148 : U.p w = ξ j := by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(U.p w - ξ j) i‖)).1 h1
      funext i
      have h4 := h3 i (Finset.mem_univ i)
      rwa [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h4
    have h_loc_24662 : e j w = 1 := by
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h2
      exact h2.symm
    by_cases hwx : w = x j
    · exact hxV j (hwx ▸ hw)
    · have h5 := (he j).2.2 w ⟨hVU hw, hlo_148⟩ hwx
      rw [h_loc_24662] at h5
      exact one_ne_zero h5
  have hML := (hl.germ_control_of_bounded_norm _ _ U hU.1).2.2.2.2.2.2.2.2
  have h_le_3895 := hl.change _ _ U V 1 hU hUV
  have hint := differentiable_family_of_positive_denominator hl hU hUV ξ e (fun j => (he j).1) hpos
  refine ⟨V, section_family_weight U ξ e, hUV, hp, hint, ?_, ?_⟩
  · intro Λ μ hΛ f hf
    obtain ⟨hfhol, hfz, C, hC⟩ := hf
    have h_cont_85 : ContinuousOn Λ U.Ω := (hML Λ hΛ).1
    have hq : ∀ w ∈ V.Ω, ‖f w‖ ^ 2 ≤ max C 0 * (Real.exp (Λ w) * ∏ j, ((exists_bounded_radical_certificate (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + exists_bounded_radical_certificate (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
      intro w hw
      have h1 := hC w hw
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add,
        product_kernel_formula U ξ e μ (fun j => hpos j w hw)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ =>
        pow_nonneg (shifted_ratio_nonneg _ _ (sq_nonneg _)) _)
    have hK : ∀ w, ∏ j, ((exists_bounded_radical_certificate (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + exists_bounded_radical_certificate (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤
        ∏ j, (2 + 2 * exists_bounded_radical_certificate (ξ j)) ^ μ := fun w =>
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (shifted_ratio_nonneg _ _ (sq_nonneg _)) _)
        (fun j _ => pow_le_pow_left₀ (shifted_ratio_nonneg _ _ (sq_nonneg _)) (wei_123 _ _ (sq_nonneg _)) _)
    have h_ne_zero_128 : f ∈ (V.pull id).derivation_coordinate_valuation (Λ ∘ id) := by
      refine ⟨hfhol, hfz, max C 0 * ∏ j, (2 + 2 * exists_bounded_radical_certificate (ξ j)) ^ μ, fun w hw => (hq w hw).trans ?_⟩
      rw [mul_comm (Real.exp _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK w) (le_max_right _ _)) (Real.exp_pos _).le
    obtain ⟨-, -, -, -, hcont⟩ := h_le_3895.2.2.2 X id 1 (boundary_flags_id U)
    obtain ⟨-, ring_hom_ext_of_surjective_mod, -, -⟩ := hcont (Λ ∘ id) h_cont_85
    obtain ⟨g, hg, hgf⟩ := ring_hom_ext_of_surjective_mod f h_ne_zero_128
    refine ⟨g, hg, hgf, fun i => ?_⟩
    obtain ⟨-, h_ne_zero_681, ⟨h, hh, h_mem_2487, -⟩, -⟩ := hUV
    have hD : U.Ω ⊆ closure V.Ω := by
      have hS := hl.analytic_family_specialization_1 _ _ U hU.1
      obtain ⟨w, hw⟩ := h_ne_zero_681
      have hw' := hw
      rw [h_mem_2487] at hw'
      rw [h_mem_2487]
      exact (hS.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨w, hw'.1, hw'.2⟩).1
    set K : ℝ := ∏ j ∈ Finset.univ.erase i, (2 + 2 * exists_bounded_radical_certificate (ξ j)) ^ μ
    refine DifferentiableWithin.normalized_germ_estimate hl.analytic_family_specialization_1 hU.1 hD hVU (hxU i) hg.1 (he i).1.1 (he i).2.1 h_cont_85
      (C := max C 0 * K) μ fun w hw => ?_
    rw [hgf hw]
    refine (hq w hw).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hnn : ∀ j, 0 ≤ ((exists_bounded_radical_certificate (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + exists_bounded_radical_certificate (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ :=
      fun j => pow_nonneg (shifted_ratio_nonneg _ _ (sq_nonneg _)) _
    have h1 : ((exists_bounded_radical_certificate (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) / (1 + exists_bounded_radical_certificate (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ ≤
        (exists_bounded_radical_certificate (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ :=
      pow_le_pow_left₀ (shifted_ratio_nonneg _ _ (sq_nonneg _)) (radical_ratio_le_shifted_radical _ _ (sq_nonneg _)) _
    have h2 : ∏ j ∈ Finset.univ.erase i, ((exists_bounded_radical_certificate (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + exists_bounded_radical_certificate (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤ K :=
      Finset.prod_le_prod₀ (fun j _ => hnn j)
        (fun j _ => pow_le_pow_left₀ (shifted_ratio_nonneg _ _ (sq_nonneg _)) (wei_123 _ _ (sq_nonneg _)) _)
    have hK0 : 0 ≤ K := Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [vector_bound_nonneg (ξ j)]) _
    calc max C 0 * (Real.exp (Λ w) * (((exists_bounded_radical_certificate (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) /
          (1 + exists_bounded_radical_certificate (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ * ∏ j ∈ Finset.univ.erase i,
          ((exists_bounded_radical_certificate (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + exists_bounded_radical_certificate (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ))
        ≤ max C 0 * (Real.exp (Λ w) * ((exists_bounded_radical_certificate (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ * K)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
            (Finset.prod_nonneg fun j _ => hnn j) (pow_nonneg ?_ _)) (Real.exp_pos _).le) (le_max_right _ _)
          exact add_nonneg (vector_bound_nonneg _) (sq_nonneg _)
      _ = max C 0 * K * Real.exp (Λ w) * (exists_bounded_radical_certificate (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ := by ring
  · intro X' _ π d μ L hπ hL
    have h_loc_5034 : V.radial_contraction_condition := hUV.1
    have h_loc_16125 : V.Isc_100 π d := (h_le_3895.2.2.2 X' π d hπ).1
    have h_subset_27 := hl.cover _ _ _ V π d h_loc_5034 h_loc_16125
    have h_ne_zero_1173 := hl.cover _ _ _ U π d hU.1 hπ
    have h_loc_3113 : V.IsMeromorphicUnitAtCusp (L + (μ : ℝ) • section_family_weight U ξ e) := by
      refine Submodule.add_mem _ (h_le_3895.2.2.1 L hL) (Submodule.smul_mem _ _ ?_)
      obtain ⟨B, B', hB, hB', h_loc_20404⟩ := hint
      rw [h_loc_20404]
      exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
    refine ContinuousPushforward_1.local_taylor_cover_bound hl hT hU hUV x hxU π d μ hπ hL (h_subset_27.2.2.2.2.2.1 _ h_loc_3113) ?_
    intro f hf h_mem_816
    obtain ⟨-, -, C₀, hC₀⟩ := hf
    have h_loc_4032 := (hl.germ_control_of_bounded_norm _ _ (U.pull π) h_ne_zero_1173.1).2.2.2.2.2.2.2.2
    have hsep : ∀ j w, π w ∈ U.exists_nearby_value_with_bounded_finset (ξ j) → e j (π w) = 1 → π w = x j := by
      intro j w hw h1
      by_contra eva_108
      rw [(he j).2.2 (π w) hw eva_108] at h1
      exact zero_ne_one h1
    obtain ⟨C, h_loc_3918⟩ := ContinuousMeasure_6.point_germ_estimate_of_regular_values hl.analytic_family_specialization_1 h_ne_zero_1173.1 ξ (fun j => e j ∘ π)
      (fun j => hU.1.2.1 _ (hxU j)) (fun j => h_ne_zero_1173.2.2.1 _ (he j).1.1)
      (fun j w hw => by
        by_cases h : π w = x j
        · right; simp only [Function.comp_apply, h]; exact (he j).2.1
        · left; exact (he j).2.2 (π w) ⟨hw.1, hw.2⟩ h)
      (fun j k w h_loc_4901 hj hwk hk => hx ((hsep j w ⟨h_loc_4901.1, h_loc_4901.2⟩ hj).symm.trans (hsep k w ⟨hwk.1, hwk.2⟩ hk)))
      (h_loc_4032 _ (h_ne_zero_1173.2.2.2.2.2.1 L hL)).1 hC₀ μ
      (fun j w hw h1 => h_mem_816 j w (hsep j w ⟨hw.1, hw.2⟩ h1))
    refine ⟨C, fun w hw => (h_loc_3918 w (hVU hw)).trans_eq ?_⟩
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add]
    rw [product_kernel_formula U ξ e μ (fun j => hpos j (π w) hw)]
    rfl

end w_arith.PolynomialLinearAlgebra_1.Core
