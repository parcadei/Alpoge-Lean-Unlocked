import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace cone_polynomial_condition_1

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Hyperbolic_1 (Space_1 exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction mem_weight_subgroup_of_block_diagonal analytic_on_domain_1)

variable {n : ℕ}

theorem directional_derivative_congr_1 {f g : Space_1 n → ℂ} {y : Space_1 n} (h : f =ᶠ[𝓝 y] g) (v : Space_1 n) :
    directional_derivative f y v = directional_derivative g y v := by
  unfold Hyperbolic_1.directional_derivative; rw [h.fderiv_eq]

theorem intertwiner_congr_1 {f g : Space_1 n → ℂ} {y : Space_1 n} (h : f =ᶠ[𝓝 y] g) (v : Space_1 n) :
    exists_real_invertible_intertwiner f y v = exists_real_invertible_intertwiner g y v := by
  unfold Hyperbolic_1.exists_real_invertible_intertwiner; rw [h.fderiv_eq]

theorem chart_factors_congr {f g : Space_1 n → ℂ} {y : Space_1 n} (h : f =ᶠ[𝓝 y] g) :
    prime_factors_at_chart f y = prime_factors_at_chart g y := by
  funext j; exact directional_derivative_congr_1 h _

theorem analytic_operator_congr {a b : Space_1 n → Space_1 n} {y : Space_1 n} (h : a =ᶠ[𝓝 y] b) :
    transformed_coordinate_value a y = transformed_coordinate_value b y := by
  unfold transformed_coordinate_value
  exact Finset.sum_congr rfl fun j _ => intertwiner_congr_1 (h.mono fun z hz => congrFun hz j) _

theorem prime_factors_at_origin (y : Space_1 n) : prime_factors_at_chart (fun _ : Space_1 n => (0 : ℂ)) y = 0 := by
  funext j; simp [prime_factors_at_chart, Hyperbolic_1.directional_derivative]

theorem differential_eq_zero_of_eventually_zero (y : Space_1 n) : transformed_coordinate_value (fun _ : Space_1 n => (0 : Space_1 n)) y = 0 := by
  simp [transformed_coordinate_value, Hyperbolic_1.exists_real_invertible_intertwiner]

theorem smooth_directional_derivative_1 (hK : DirectionalDerivativeIdentities) {O : Set (Space_1 n)} (hO : IsOpen O) {g : Space_1 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (v : Space_1 n) : ContDiffOn ℝ ∞ (fun z => exists_real_invertible_intertwiner g z v) O :=
  fun y hy => ((hK.smooth n g y v (hg.contDiffAt (hO.mem_nhds hy))).1).contDiffWithinAt

theorem integrable_smooth_mul_analytic (hK : SecondDerivativeLinearity) {O : Set (Space_1 n)} (hO : IsOpen O) {g θ : Space_1 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (hθ : analytic_on_domain_1 O θ) : IntegrableOn (fun y => g y * θ y) O := by
  have h := (hK.parts n O g θ 0 hO hg hθ).1
  exact (h.1.continuous.integrable_of_hasCompactSupport h.2.1).integrableOn

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {C : AuxiliaryPolynomialBounds Y n}

theorem exists_local_section (hG : C.LocalSectionAxioms) {O : Set (Space_1 n)} {σ : Space_1 n → Y} (hS : C.evaluation_chart_condition O σ)
    {ξ : Space_1 n} (hξ : ξ ∈ O) :
    σ ξ ∈ C.prime_quotient_substitution_relations ∧ C.p (σ ξ) = ξ ∧ C.sec (σ ξ) =ᶠ[𝓝 ξ] σ := by
  have hp : C.p (σ ξ) = ξ := hS.2.2.2 ξ hξ
  refine ⟨?_, hp, (hG.analytic_family_specialization_1 O σ hS).2 ξ hξ⟩
  show C.p (σ ξ) ∈ C.base
  rw [hp]; exact hS.2.1 hξ

theorem vanishing_of_coordinate_factor (hG : C.LocalSectionAxioms) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} {K : Set (Space_1 n)} (hf : C.compact_chart_condition K f) {x : Y} (hx : x ∈ C.prime_quotient_substitution_relations)
    (hxK : C.p x ∉ K) : f ∘ C.sec x =ᶠ[𝓝 (C.p x)] fun _ => 0 := by
  filter_upwards [hG.eventually_section_compatible x hx, hf.1.isClosed.isOpen_compl.mem_nhds hxK] with ξ h1 h2
  exact hf.2.2 _ h1.1 (by rw [h1.2.1]; exact h2)

omit [TopologicalSpace Y] in
theorem smooth_of_block_normal_form (hK : DirectionalDerivativeIdentities) {v : Y → Space_1 n} (wed_100 : C.BlockNormalForm v) : C.Smooth_1 v := by
  intro x hx
  obtain ⟨g, hg⟩ := wed_100 x hx
  have exi_115 : (v ∘ C.sec x) =ᶠ[𝓝 (C.p x)] prime_factors_at_chart g := hg.mono fun ξ h => h.2.symm
  have hgx : ContDiffAt ℝ ∞ g (C.p x) := hg.self_of_nhds.1
  refine ContDiffAt.congr_of_eventuallyEq ?_ exi_115
  rw [contDiffAt_pi]
  intro j
  exact (hK.smooth n g (C.p x) (drop_nonpos_of_zero_direction j) hgx).2

theorem closed_of_block_normal_form (hK : NormalLevelSubgroup) (hG : C.LocalSectionAxioms) {v : Y → Space_1 n} (wed_100 : C.BlockNormalForm v) :
    C.Closed_1 v := by
  have hs := smooth_of_block_normal_form hK.first wed_100
  intro O σ hS θ hθ j k
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (v ∘ σ) O := (hG.smooth (Space_1 n) v hs).2 O σ hS
  have h_loc_24255 : ∀ i, ContDiffOn ℝ ∞ (fun y => (v ∘ σ) y i) O := fun i => contDiffOn_pi.mp hc i
  have ht : ∀ w, analytic_on_domain_1 O (fun y => directional_derivative θ y w) := fun w =>
    (hK.second.parts n O _ θ w hO (h_loc_24255 j) hθ).2.2.2.1
  have hint : ∀ i w, IntegrableOn (fun y => (v ∘ σ) y i * directional_derivative θ y w) O := fun i w =>
    integrable_smooth_mul_analytic hK.second hO (h_loc_24255 i) (ht w)
  have scaled_corrections_mem_valuation_subring : ∫ y in O, (v ∘ σ) y k * directional_derivative θ y (drop_nonpos_of_zero_direction j) =
      -∫ y in O, directional_derivative (fun z => (v ∘ σ) z k) y (drop_nonpos_of_zero_direction j) * θ y :=
    (hK.second.parts n O _ θ (drop_nonpos_of_zero_direction j) hO (h_loc_24255 k) hθ).2.2.2.2.2
  have BinaryPolynomial_1 : ∫ y in O, (v ∘ σ) y j * directional_derivative θ y (drop_nonpos_of_zero_direction k) =
      -∫ y in O, directional_derivative (fun z => (v ∘ σ) z j) y (drop_nonpos_of_zero_direction k) * θ y :=
    (hK.second.parts n O _ θ (drop_nonpos_of_zero_direction k) hO (h_loc_24255 j) hθ).2.2.2.2.2
  have hsym : EqOn (fun y => directional_derivative (fun z => (v ∘ σ) z k) y (drop_nonpos_of_zero_direction j) * θ y)
      (fun y => directional_derivative (fun z => (v ∘ σ) z j) y (drop_nonpos_of_zero_direction k) * θ y) O := by
    intro ξ hξ
    obtain ⟨hd, hp, h_loc_2874⟩ := exists_local_section hG hS hξ
    obtain ⟨g, hg⟩ := wed_100 _ hd
    rw [hp] at hg
    have e : ∀ i, (fun z => (v ∘ σ) z i) =ᶠ[𝓝 ξ] fun z => directional_derivative g z (drop_nonpos_of_zero_direction i) := fun i =>
      (hg.and h_loc_2874).mono fun z h => by
        show v (σ z) i = directional_derivative g z (drop_nonpos_of_zero_direction i)
        rw [← h.2, ← h.1.2]; rfl
    have g2 : ContDiffAt ℝ 2 g ξ := hg.self_of_nhds.1.of_le (by simp)
    simp only
    rw [directional_derivative_congr_1 (e k), directional_derivative_congr_1 (e j), hK.second.symm n g ξ (drop_nonpos_of_zero_direction k) (drop_nonpos_of_zero_direction j) g2]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [integral_sub (hint k _) (hint j _), scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, setIntegral_congr_fun hO.measurableSet hsym]
  ring

theorem block_normal_form_of_smooth (hG : C.LocalSectionAxioms) {u : Y → ℂ} (hu : C.Smooth_1 u) : C.BlockNormalForm (C.parabolic_conjugation_integrality u) := by
  intro x hx
  refine ⟨u ∘ C.sec x, ?_⟩
  filter_upwards [hG.eventually_section_compatible x hx] with ξ h
  obtain ⟨hd, hp, hs⟩ := h
  have h1 := hu _ hd
  rw [hp] at h1
  have e : u ∘ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] u ∘ C.sec x := hs.fun_comp u
  refine ⟨h1.congr_of_eventuallyEq e.symm, ?_⟩
  unfold AuxiliaryPolynomialBounds.parabolic_conjugation_integrality; rw [hp]; exact (chart_factors_congr e).symm

theorem differential_preserves_local_condition (hG : C.LocalSectionAxioms) {u : Y → ℂ} {K : Set (Space_1 n)} (hu : C.compact_chart_condition K u) :
    C.compact_chart_condition K (C.parabolic_conjugation_integrality u) := by
  refine ⟨hu.1, hu.2.1, fun x hx hxK => ?_⟩
  unfold AuxiliaryPolynomialBounds.parabolic_conjugation_integrality
  rw [chart_factors_congr (vanishing_of_coordinate_factor hG hu hx hxK), prime_factors_at_origin]

theorem smooth_section_operator (hK : DirectionalDerivativeIdentities) (hG : C.LocalSectionAxioms) {a : Y → Space_1 n} (ha : C.Smooth_1 a) :
    C.Smooth_1 (C.exists_monic_division_degree_bound a) := by
  intro x hx
  have e : C.exists_monic_division_degree_bound a ∘ C.sec x =ᶠ[𝓝 (C.p x)] transformed_coordinate_value (a ∘ C.sec x) := by
    filter_upwards [hG.eventually_section_compatible x hx] with ξ h
    show C.exists_monic_division_degree_bound a (C.sec x ξ) = _
    unfold AuxiliaryPolynomialBounds.exists_monic_division_degree_bound; rw [h.2.1]; exact analytic_operator_congr (h.2.2.fun_comp a)
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  unfold transformed_coordinate_value
  refine ContDiffAt.sum fun j _ => ?_
  exact (hK.smooth n _ _ _ (contDiffAt_pi.mp (ha x hx) j)).1

theorem section_operator_identity (hK : NormalLevelSubgroup) (hG : C.LocalSectionAxioms) {a : Y → Space_1 n} (ha : C.Smooth_1 a) :
    C.complex_coordinate_condition_2 a (C.exists_monic_division_degree_bound a) := by
  intro O σ hS θ hθ
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (a ∘ σ) O := (hG.smooth (Space_1 n) a ha).2 O σ hS
  have h_loc_24255 : ∀ j, ContDiffOn ℝ ∞ (fun y => (a ∘ σ) y j) O := fun j => contDiffOn_pi.mp hc j
  have P : ∀ j, ∫ y in O, (a ∘ σ) y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) =
      -∫ y in O, exists_real_invertible_intertwiner (fun z => (a ∘ σ) z j) y (drop_nonpos_of_zero_direction j) * θ y := fun j =>
    (hK.second.parts n O _ θ (drop_nonpos_of_zero_direction j) hO (h_loc_24255 j) hθ).2.2.2.2.1
  have sublattice_degree_inequalities : ∀ j, IntegrableOn (fun y => (a ∘ σ) y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) O := fun j =>
    integrable_smooth_mul_analytic hK.second hO (h_loc_24255 j) (hK.second.parts n O _ θ (drop_nonpos_of_zero_direction j) hO (h_loc_24255 j) hθ).2.2.1
  have two_mul_I_ne_zero : ∀ j, IntegrableOn (fun y => exists_real_invertible_intertwiner (fun z => (a ∘ σ) z j) y (drop_nonpos_of_zero_direction j) * θ y) O :=
    fun j => integrable_smooth_mul_analytic hK.second hO (smooth_directional_derivative_1 hK.first hO (h_loc_24255 j) _) hθ
  have e : EqOn (fun y => (C.exists_monic_division_degree_bound a ∘ σ) y * θ y)
      (fun y => ∑ j, exists_real_invertible_intertwiner (fun z => (a ∘ σ) z j) y (drop_nonpos_of_zero_direction j) * θ y) O := by
    intro ξ hξ
    obtain ⟨_, hp, h_loc_2874⟩ := exists_local_section hG hS hξ
    show C.exists_monic_division_degree_bound a (σ ξ) * θ ξ = _
    unfold AuxiliaryPolynomialBounds.exists_monic_division_degree_bound
    rw [hp, analytic_operator_congr (h_loc_2874.fun_comp a), transformed_coordinate_value, Finset.sum_mul]
  rw [setIntegral_congr_fun hO.measurableSet e, integral_finsetSum _ (fun j _ => two_mul_I_ne_zero j),
    integral_finsetSum _ (fun j _ => sublattice_degree_inequalities j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [P j, neg_neg]

theorem section_operator_preserves_local_condition (hG : C.LocalSectionAxioms) {a : Y → Space_1 n} {K : Set (Space_1 n)} (ha : C.compact_chart_condition K a) :
    C.compact_chart_condition K (C.exists_monic_division_degree_bound a) := by
  refine ⟨ha.1, ha.2.1, fun x hx hxK => ?_⟩
  unfold AuxiliaryPolynomialBounds.exists_monic_division_degree_bound
  rw [analytic_operator_congr (vanishing_of_coordinate_factor hG ha hx hxK), differential_eq_zero_of_eventually_zero]

omit [TopologicalSpace Y] in
theorem section_operator_linear (hK : DirectionalDerivativeIdentities) {a a' : Y → Space_1 n} (c : ℂ) (ha : C.Smooth_1 a)
    (ha' : C.Smooth_1 a') : C.Smooth_1 (a + a') ∧ C.Smooth_1 (c • a) ∧ ∀ x ∈ C.prime_quotient_substitution_relations,
      C.exists_monic_division_degree_bound (a + a') x = C.exists_monic_division_degree_bound a x + C.exists_monic_division_degree_bound a' x ∧ C.exists_monic_division_degree_bound (c • a) x = c * C.exists_monic_division_degree_bound a x := by
  have d : ∀ (b : Y → Space_1 n), C.Smooth_1 b → ∀ x ∈ C.prime_quotient_substitution_relations, ∀ j,
      DifferentiableAt ℝ (fun z => (b ∘ C.sec x) z j) (C.p x) := fun b hb x hx j =>
    (contDiffAt_pi.mp (hb x hx) j).differentiableAt (by simp)
  refine ⟨fun x hx => (ha x hx).add (ha' x hx), fun x hx => (ha x hx).const_smul c,
    fun x hx => ⟨?_, ?_⟩⟩
  · unfold AuxiliaryPolynomialBounds.exists_monic_division_degree_bound transformed_coordinate_value
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (hK.ring n _ _ (C.p x) (drop_nonpos_of_zero_direction j) (d a ha x hx j) (d a' ha' x hx j)).1
  · unfold AuxiliaryPolynomialBounds.exists_monic_division_degree_bound transformed_coordinate_value
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := (hK.ring n (fun _ => c) _ (C.p x) (drop_nonpos_of_zero_direction j) (differentiableAt_const c)
      (d a ha x hx j)).2.2.2.2.1
    have h0 : exists_real_invertible_intertwiner (fun _ : Space_1 n => c) (C.p x) (drop_nonpos_of_zero_direction j) = 0 := by simp [Hyperbolic_1.exists_real_invertible_intertwiner]
    rw [h0, zero_mul, add_zero] at h
    exact h

theorem second_derivative_section_formula (hK : SecondDerivativeLinearity) (hG : C.LocalSectionAxioms) (hb : IsOpen C.base) {φ : Y → ℝ}
    {κ : Space_1 n → ℝ} (hφ : C.Smooth_1 φ) (hκ : ContDiffOn ℝ ∞ κ C.base) :
    C.Smooth_1 (fun x => φ x + κ (C.p x)) ∧ ∀ x ∈ C.prime_quotient_substitution_relations, ∀ v,
      C.norm_kronecker_eq_mul (fun x => φ x + κ (C.p x)) x v = C.norm_kronecker_eq_mul φ x v + mem_weight_subgroup_of_block_diagonal κ (C.p x) v := by
  have e : ∀ x ∈ C.prime_quotient_substitution_relations, (fun x => φ x + κ (C.p x)) ∘ C.sec x =ᶠ[𝓝 (C.p x)]
      fun z => (φ ∘ C.sec x) z + κ z := by
    intro x hx
    filter_upwards [hG.pull ℝ κ x hx] with z hz
    simp only [Function.comp_apply] at hz ⊢
    rw [hz]
  have hk : ∀ x ∈ C.prime_quotient_substitution_relations, ContDiffAt ℝ ∞ κ (C.p x) := fun x hx =>
    hκ.contDiffAt (hb.mem_nhds hx)
  refine ⟨fun x hx => ((hφ x hx).add (hk x hx)).congr_of_eventuallyEq (e x hx),
    fun x hx v => ?_⟩
  unfold AuxiliaryPolynomialBounds.norm_kronecker_eq_mul
  rw [(hK.real_function_condition n _ _ _ v).2 (e x hx)]
  exact (hK.second_derivative_rule n _ _ 0 _ v ((hφ x hx).of_le (by simp))
    ((hk x hx).of_le (by simp))).1

theorem filtered_piece_le_homogeneous_image (hK : NormalLevelSubgroup) (hG : C.LocalSectionAxioms) (hb : IsOpen C.base) : C.DifferentialExactness where
  exact _ wed_100 := ⟨smooth_of_block_normal_form hK.first wed_100, closed_of_block_normal_form hK hG wed_100⟩
  parabolic_conjugation_integrality _ hu := ⟨block_normal_form_of_smooth hG hu, fun _ h => differential_preserves_local_condition hG h⟩
  exists_monic_division_degree_bound _ ha := ⟨smooth_section_operator hK.first hG ha, section_operator_identity hK hG ha, fun _ h => section_operator_preserves_local_condition hG h⟩
  linear _ _ c ha ha' := section_operator_linear hK.first c ha ha'
  norm_kronecker_eq_mul _ _ hφ hκ := second_derivative_section_formula hK.second hG hb hφ hκ

end cone_polynomial_condition_1

theorem cone_polynomial_condition_1 : polynomial_elimination_auxiliary_condition := by
  intro hK h_loc_23519 n Y _ _ C hC
  exact cone_polynomial_condition_1.filtered_piece_le_homogeneous_image hK (h_loc_23519 n Y C hC) hC.isOpen

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
