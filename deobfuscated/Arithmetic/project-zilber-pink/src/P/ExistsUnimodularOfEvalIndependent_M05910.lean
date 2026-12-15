import Mathlib
import P.ExistsSymplecticActionWithShift_M65277
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelGeometry.holds_for_admissible_forms

section analytic_on_domain

variable {d : Type}

private lemma analytic_on_mv_eval [Fintype d] {κ : Type} {D : Set (d → ℂ)} {φ : (d → ℂ) → κ → ℂ}
    (h : ∀ k, AnalyticOnNhd ℂ (fun w => φ w k) D) (R : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun w => MvPolynomial.eval (φ w) R) D := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (A := ℂ) h R

private lemma analytic_on_polynomial_eval [Fintype d] {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D) (hφ : AnalyticOnNhd ℂ φ D)
    (R : Polynomial (MvPolynomial κ ℂ)) : AnalyticOnNhd ℂ (fun w => residue_weighted_subobject R (ξ w) (φ w)) D := by
  have expand : ∀ w, residue_weighted_subobject R (ξ w) (φ w) = ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval (ξ w) (R.coeff i) * φ w ^ i := by
    intro w
    unfold residue_weighted_subobject
    rw [Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    simp [Polynomial.coeff_map]
  simp_rw [expand]
  intro w hw
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analytic_on_mv_eval hξ _ w hw).mul ((hφ w hw).pow i)

private lemma analytic_on_nhd_apply [Fintype d] {D : Set (d → ℂ)} (i : d) :
    AnalyticOnNhd ℂ (fun w : d → ℂ => w i) D :=
  fun _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt _

private lemma analytic_on_domain_eval (n0 : is_compatible_lie_extension) {κ : Type} {D : Set (d → ℂ)}
    {φ : (d → ℂ) → κ → ℂ} (h : ∀ k, analytic_on_domain D fun w => φ w k) (R : MvPolynomial κ ℂ) :
    analytic_on_domain D fun w => MvPolynomial.eval (φ w) R :=
  (n0 (d → ℂ) d D id).1 κ φ R h

private lemma analytic_coordinate (n0 : is_compatible_lie_extension) (D : Set (d → ℂ)) (i : d) : analytic_on_domain D fun w => w i := by
  show has_polynomial_relation_on D id fun w => w i
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.X i)

private lemma analytic_residue_eval (n0 : is_compatible_lie_extension) {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, analytic_on_domain D fun w => ξ w k) (hφ : analytic_on_domain D φ)
    (R : Polynomial (MvPolynomial κ ℂ)) : analytic_on_domain D fun w => residue_weighted_subobject R (ξ w) (φ w) :=
  (n0 (d → ℂ) d D id).2.2.2.2.2 κ ξ φ R hξ hφ

private lemma analytic_on_domain_add_1 (n0 : is_compatible_lie_extension) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : analytic_on_domain D φ)
    (hψ : analytic_on_domain D ψ) : analytic_on_domain D fun w => φ w + ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).1

private lemma analytic_on_domain_mul (n0 : is_compatible_lie_extension) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : analytic_on_domain D φ)
    (hψ : analytic_on_domain D ψ) : analytic_on_domain D fun w => φ w * ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).2

private lemma analytic_on_const (n0 : is_compatible_lie_extension) (D : Set (d → ℂ)) (c : ℂ) : analytic_on_domain D fun _ => c := by
  show has_polynomial_relation_on D id fun _ => c
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.C c)

private lemma analytic_on_domain_sub (n0 : is_compatible_lie_extension) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : analytic_on_domain D φ)
    (hψ : analytic_on_domain D ψ) : analytic_on_domain D fun w => φ w - ψ w := by
  simpa [sub_eq_add_neg] using analytic_on_domain_add_1 n0 hφ (analytic_on_domain_mul n0 (analytic_on_const n0 D (-1)) hψ)

private lemma analytic_on_domain_sum (n0 : is_compatible_lie_extension) {D : Set (d → ℂ)} {ι : Type} (s : Finset ι)
    {φ : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, analytic_on_domain D (φ i)) : analytic_on_domain D fun w => ∑ i ∈ s, φ i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analytic_on_const n0 D 0
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact analytic_on_domain_add_1 n0 (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma eq_zero_of_analytic_on_chart [Fintype d] (n1 : exists_symplectic_action_with_shift) {a : ℂ → d → ℂ} {Δ : Set ℂ} {D : Set (d → ℂ)}
    (hA : ConvexAnalyticDomain a Δ D) {δ : (d → ℂ) → ℂ} (han : AnalyticOnNhd ℂ δ D) (hn : analytic_on_domain D δ)
    (h0 : ∀ u ∈ Δ, δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨u0, hu0⟩ := hA.ne
  exact (n1 d).1 D δ a u0 hA.is_open_1 hA.conv.isPreconnected han hn (hA.ind u0 hu0)
    (Filter.eventually_of_mem (hA.isOpen.mem_nhds hu0) fun u hu => ⟨hA.maps hu, h0 u hu⟩)

end analytic_on_domain

private lemma fderiv_eq_zero_of_coordinates {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → ι → ℂ} {w z : E} (hf : DifferentiableAt ℂ f w)
    (h : ∀ i, fderiv ℂ (fun y => f y i) w z = 0) : fderiv ℂ f w z = 0 := by
  funext i
  have := congrArg (fun L : E →L[ℂ] ℂ => L z) (fderiv_apply hf i)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at this
  rw [← this, h i, Pi.zero_apply]

private lemma BlockNormalFormConditions.algebra_map_rat_func_ne_zero_1 {d ι : Type} (Q : BlockNormalFormConditions d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h
  have := Q.lc j
  rw [h, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

section AnalyticLocalSection

variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : siegel_uniformization_1 g m}
  {v1 : invariant_forms_submodule g} {C : LocalSiegelChart U v1} {α : ℂ → invariant_forms_submodule g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private lemma LocalPeriodChart.coordinate_lift_component (X : LocalPeriodChart C α ρ a) (j : m ⊕ coordinate_linear_map_2 g × coordinate_linear_map_2 g) :
    analytic_on_domain X.D fun w => Sum.elim (X.ξ w) (fun e : coordinate_linear_map_2 g × coordinate_linear_map_2 g => X.exists_congruent_lift_of_small_coordinates w e.1 e.2) j := by
  refine ⟨X.Q.P j, X.Q.algebra_map_rat_func_ne_zero_1 j, fun w hw => ?_⟩
  exact (X.exists_polynomial_relations_of_integral w hw).2 j

private lemma LocalPeriodChart.analytic_period_coordinate_1 (X : LocalPeriodChart C α ρ a) (j : m) :
    AnalyticOnNhd ℂ (fun w => X.ξ w j) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.analytic_xi w hw) j

private lemma LocalPeriodChart.analytic_on_nhd_period_coordinate (X : LocalPeriodChart C α ρ a) (p : right_index_finset g) :
    AnalyticOnNhd ℂ (fun w => X.σ w p) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.analytic_sigma w hw) p

private lemma LocalPeriodChart.algebraic_of_polynomial_vanishing (n0 : is_compatible_lie_extension) (n1 : exists_symplectic_action_with_shift) (X : LocalPeriodChart C α ρ a)
    {φ : (d1 ⊕ d2 → ℂ) → ℂ} (han : AnalyticOnNhd ℂ φ X.D) (hn : analytic_on_domain X.D φ)
    {R : Polynomial (MvPolynomial d1 ℂ)} (hR : R ≠ 0)
    (h0 : ∀ u ∈ X.Δ, residue_weighted_subobject R (fun i => a u (.inl i)) (φ (a u)) = 0) :
    has_polynomial_relation_on X.D (fun w i => w (.inl i)) φ := by
  have han' := analytic_on_polynomial_eval (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ)
    (fun i => analytic_on_nhd_apply (Sum.inl i : d1 ⊕ d2)) han R
  have hn' := analytic_residue_eval (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ) n0
    (fun i => analytic_coordinate n0 X.D (Sum.inl i : d1 ⊕ d2)) hn R
  exact ⟨R, hR, eq_zero_of_analytic_on_chart n1 X.analytic_at_orbit_coordinates han' hn' h0⟩

private lemma LocalPeriodChart.analytic_period_coordinate (X : LocalPeriodChart C α ρ a) (j : m) : analytic_on_domain X.D fun w => X.ξ w j := by
  simpa using X.coordinate_lift_component (.inl j)

private lemma LocalPeriodChart.analytic_period_chart_entry (X : LocalPeriodChart C α ρ a) (k l : coordinate_linear_map_2 g) : analytic_on_domain X.D fun w => X.exists_congruent_lift_of_small_coordinates w k l := by
  simpa using X.coordinate_lift_component (.inr (k, l))

private lemma AnalyticLocalSection.analytic_section_coordinate (continuity_condition_1 : polynomial_relation_on_analytic_image) (analytic_condition_3 : analytic_coordinates_of_polynomial_relation) (X : AnalyticLocalSection C α ρ a) (j : m) :
    analytic_on_domain X.D fun w => U.x (X.s w) j := by
  obtain ⟨u0, hu0⟩ := X.analytic_at_orbit_coordinates.ne
  have hT : (X.s '' X.D).Nonempty := ⟨X.s (a u0), a u0, X.analytic_at_orbit_coordinates.maps hu0, rfl⟩
  have h_analytic_16 : AnalyticOnNhd ℂ (fun v (p : right_index_finset g) => U.x v (C.f p)) C.W := fun v wed_100 =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.ana_103 v (C.sub wed_100)) (C.f p)
  have hcont : ContinuousOn (fun v => U.x v j) C.W := fun v wed_100 =>
    (analyticAt_pi_iff.1 (U.ana_103 v (C.sub wed_100)) j).continuousAt.continuousWithinAt
  obtain ⟨R, ⟨_, ⟨wei_121, hw0, rfl⟩, hlo_118⟩, hR⟩ := continuity_condition_1 (right_index_finset g) C.W (X.s '' X.D)
    (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen h_analytic_16 C.exists_chart_for_parameter_fiber hcont (C.exists_polynomial_relation_of_etale j)
    (Set.image_subset_iff.2 fun w hw => (X.eventually_forall_mem_valuation_ring w hw).1) hT
  have h_mem_1235 : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.eventually_forall_mem_valuation_ring w hw).2.2 p
  refine analytic_condition_3 (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (right_index_finset g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => U.x (X.s w) j) R X.analytic_at_orbit_coordinates.is_open_1 X.analytic_at_orbit_coordinates.conv.isPreconnected
    (fun i => analytic_on_nhd_apply i)
    (fun k => ⟨X.analytic_period_coordinate_1 (C.f k), X.analytic_period_coordinate (C.f k)⟩) ⟨wei_121, hw0, ?_⟩ ?_
  · rw [← h_mem_1235 wei_121 hw0]
    exact hlo_118
  · intro w hw
    show residue_weighted_subobject R (fun p => X.ξ w (C.f p)) (U.x (X.s w) j) = 0
    rw [← h_mem_1235 w hw]
    exact hR (X.s w) ⟨w, hw, rfl⟩

private lemma AnalyticLocalSection.section_coordinates_eq (n0 : is_compatible_lie_extension) (n1 : exists_symplectic_action_with_shift) (continuity_condition_1 : polynomial_relation_on_analytic_image) (analytic_condition_3 : analytic_coordinates_of_polynomial_relation) (X : AnalyticLocalSection C α ρ a) :
    ∀ w ∈ X.D, U.x (X.s w) = X.ξ w := by
  intro w hw
  funext j
  have han : AnalyticOnNhd ℂ (fun w => U.x (X.s w) j - X.ξ w j) X.D := fun w hw =>
    ((analyticAt_pi_iff.1 (U.ana_103 _ (C.sub (X.eventually_forall_mem_valuation_ring w hw).1)) j).comp (X.effective_nullstellensatz_int w hw)).sub
      (X.analytic_period_coordinate_1 j w hw)
  have hn := analytic_on_domain_sub n0 (X.analytic_section_coordinate continuity_condition_1 analytic_condition_3 j) (X.analytic_period_coordinate j)
  refine sub_eq_zero.1 (eq_zero_of_analytic_on_chart n1 X.analytic_at_orbit_coordinates han hn (fun u hu => ?_) w hw)
  simp [X.derivation_bound_of_polynomial_system u hu, (X.val u hu).2.1]

private lemma AnalyticLocalSection.exists_unimodular_of_eval_independent (n0 : is_compatible_lie_extension) (n1 : exists_symplectic_action_with_shift) (hP : FermionicVacuumRelations C α ρ a) (X : AnalyticLocalSection C α ρ a) :
    ∀ w ∈ X.D, (X.exists_congruent_lift_of_small_coordinates w).toBlocks₁₂ = sym (X.σ w) * (X.exists_congruent_lift_of_small_coordinates w).toBlocks₂₂ := by
  intro w hw
  ext i j
  have hsym : ∀ k, AnalyticOnNhd ℂ (fun w => sym (X.σ w) i k) X.D ∧
      analytic_on_domain X.D fun w => sym (X.σ w) i k := by
    intro k
    by_cases h : i ≤ k
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.analytic_on_nhd_period_coordinate _, X.analytic_polynomial_family_3 _⟩
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.analytic_on_nhd_period_coordinate _, X.analytic_polynomial_family_3 _⟩
  have han : AnalyticOnNhd ℂ (fun w => X.exists_congruent_lift_of_small_coordinates w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.exists_congruent_lift_of_small_coordinates w (.inr k) (.inr j)) X.D := fun w hw =>
    (X.cyclic_subspace_estimate _ _ w hw).sub (Finset.analyticAt_fun_sum _ fun k _ =>
      ((hsym k).1 w hw).mul (X.cyclic_subspace_estimate _ _ w hw))
  have hn : analytic_on_domain X.D fun w => X.exists_congruent_lift_of_small_coordinates w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.exists_congruent_lift_of_small_coordinates w (.inr k) (.inr j) :=
    analytic_on_domain_sub n0 (X.analytic_period_chart_entry _ _) (analytic_on_domain_sum n0 _ fun k _ => analytic_on_domain_mul n0 (hsym k).2 (X.analytic_period_chart_entry _ _))
  have hz := eq_zero_of_analytic_on_chart n1 X.analytic_at_orbit_coordinates han hn (fun u hu => ?_) w hw
  · simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, sub_eq_zero] using hz
  have wed_100 : α u ∈ U.Ω := C.sub (hP.mem (X.sub hu))
  have hfl := congrArg (fun M => M i j) (C.flag (α u) wed_100)
  simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.of_apply] at hfl
  simp only [(X.val u hu).1, (X.val u hu).2.2, LocalSiegelChart.G, Matrix.smul_apply, smul_eq_mul]
  rw [hfl, Finset.mul_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma LocalPeriodChart.analytic_coordinate_composition (n0 : is_compatible_lie_extension) (n1 : exists_symplectic_action_with_shift) (eight_mul_sq_le_add_three_cube : dedekind_model_condition_3)
    (X : LocalPeriodChart C α ρ a) {φ : (d1 ⊕ d2 → ℂ) → ℂ} {ψ : ℂ → ℂ} (han : AnalyticOnNhd ℂ φ X.D)
    (hn : analytic_on_domain X.D φ) (hψ : has_polynomial_relation_on (ball 0 ρ) (fun u i => a u (.inl i)) ψ)
    (com_102 : ∀ u ∈ X.Δ, φ (a u) = ψ u) :
    ∀ w ∈ X.D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0 := by
  obtain ⟨R, hR, h_le_1608⟩ := hψ
  have halg := X.algebraic_of_polynomial_vanishing n0 n1 han hn hR fun u hu => by
    rw [com_102 u hu]
    exact h_le_1608 u (X.sub hu)
  exact eight_mul_sq_le_add_three_cube.2 d1 d2 X.D φ X.analytic_at_orbit_coordinates.is_open_1 han halg

private lemma AnalyticLocalSection.fderiv_sigma_vertical_zero (n0 : is_compatible_lie_extension) (n1 : exists_symplectic_action_with_shift) (eight_mul_sq_le_add_three_cube : dedekind_model_condition_3) (hP : FermionicVacuumRelations C α ρ a)
    (X : AnalyticLocalSection C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.σ w z = 0 :=
  fderiv_eq_zero_of_coordinates (X.analytic_sigma w hw).differentiableAt fun p =>
    X.analytic_coordinate_composition n0 n1 eight_mul_sq_le_add_three_cube (X.analytic_on_nhd_period_coordinate p) (X.analytic_polynomial_family_3 p) (hP.coordinate_relation_on_ball p)
      (fun u hu => by simp [(X.val u hu).1]) w hw z hz

private lemma AnalyticLocalSection.fderiv_section_vertical_zero (n0 : is_compatible_lie_extension) (n1 : exists_symplectic_action_with_shift) (eight_mul_sq_le_add_three_cube : dedekind_model_condition_3) (hP : FermionicVacuumRelations C α ρ a)
    (X : AnalyticLocalSection C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.s w z = 0 := by
  have h_ne_zero_245 := (X.eventually_forall_mem_valuation_ring w hw).1
  have h_diff_80 : DifferentiableAt ℂ (fun v (p : right_index_finset g) => U.x v (C.f p)) (X.s w) :=
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.ana_103 _ (C.sub h_ne_zero_245)) (C.f p)).differentiableAt
  have module_condition_of_valuation_and_aut : DifferentiableAt ℂ X.s w := (X.effective_nullstellensatz_int w hw).differentiableAt
  have heq : (fun v (p : right_index_finset g) => U.x v (C.f p)) ∘ X.s =ᶠ[𝓝 w] fun y p => X.ξ y (C.f p) :=
    Filter.eventually_of_mem (X.analytic_at_orbit_coordinates.is_open_1.mem_nhds hw) fun y hy =>
      funext fun p => (X.eventually_forall_mem_valuation_ring y hy).2.2 p
  have h_diff_10 : DifferentiableAt ℂ (fun y (p : right_index_finset g) => X.ξ y (C.f p)) w :=
    (analyticAt_pi_iff.2 fun p => X.analytic_period_coordinate_1 (C.f p) w hw).differentiableAt
  have house_zero_2 : fderiv ℂ (fun y (p : right_index_finset g) => X.ξ y (C.f p)) w z = 0 :=
    fderiv_eq_zero_of_coordinates h_diff_10 fun p =>
      X.analytic_coordinate_composition n0 n1 eight_mul_sq_le_add_three_cube (X.analytic_period_coordinate_1 (C.f p)) (X.analytic_period_coordinate (C.f p))
        (hP.exists_polynomial_relation_of_etale (C.f p)) (fun u hu => by simp [(X.val u hu).2.1]) w hw z hz
  apply C.exists_chart_for_parameter_fiber _ h_ne_zero_245
  rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w h_diff_80 module_condition_of_valuation_and_aut, heq.fderiv_eq, house_zero_2]

end AnalyticLocalSection

theorem analytic_period_property_1 : analytic_growth_of_lie_extension := by
  intro n0 n1 continuity_condition_1 analytic_condition_3 eight_mul_sq_le_add_three_cube g m d1 d2 _ _ _ U v1 C α ρ a hP X w hw
  exact ⟨X.section_coordinates_eq n0 n1 continuity_condition_1 analytic_condition_3 w hw, X.exists_unimodular_of_eval_independent n0 n1 hP w hw, fun z hz =>
    ⟨X.fderiv_sigma_vertical_zero n0 n1 eight_mul_sq_le_add_three_cube hP w hw z hz, X.fderiv_section_vertical_zero n0 n1 eight_mul_sq_le_add_three_cube hP w hw z hz⟩⟩

end SiegelGeometry.holds_for_admissible_forms
