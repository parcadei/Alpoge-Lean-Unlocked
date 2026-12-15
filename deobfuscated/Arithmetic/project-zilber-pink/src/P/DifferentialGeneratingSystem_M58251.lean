import Mathlib
import P.ProjCompSmulAdd_M24072

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.BinaryPolynomial_1.ProjectiveVarieties_1
open Filter Topology MvPolynomial

variable {n : ℕ} (K : Subfield ℂ) (a : Fin n → ℂ)

abbrev DifferentialGeneratingSystem (n : ℕ) (K : Subfield ℂ) := FractionRing (MvPolynomial (Fin n) K)

def lie_generators_eq_smul (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : ℂ := eval₂ K.subtype (fun i => a i + w i) p

def complex_evaluation_hom (w : Fin n → ℂ) : MvPolynomial (Fin n) K →+* ℂ := eval₂Hom K.subtype (fun i => a i + w i)

theorem eval_eq_lie_generators (w : Fin n → ℂ) (p : MvPolynomial (Fin n) K) : complex_evaluation_hom K a w p = lie_generators_eq_smul K a p w := rfl

theorem substitution_zero_eq_aeval (p : MvPolynomial (Fin n) K) : lie_generators_eq_smul K a p 0 = aeval a p := by
  show eval₂ K.subtype (fun i => a i + 0) p = eval₂ (algebraMap K ℂ) a p
  simp only [add_zero]; rfl

theorem continuous_polynomial_chart (p : MvPolynomial (Fin n) K) : Continuous (lie_generators_eq_smul K a p) := by
  have e : lie_generators_eq_smul K a p = (fun v => eval v (map K.subtype p)) ∘ (fun w => a + w) := by
    funext w; simp only [Function.comp, eval_map]; rfl
  rw [e]; exact (continuous_eval _).comp (continuous_const.add continuous_id)

theorem analytic_at_polynomial_chart (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : AnalyticAt ℂ (lie_generators_eq_smul K a p) w := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e : lie_generators_eq_smul K a (C c) = fun _ => (c : ℂ) := funext fun w => by simp [lie_generators_eq_smul]
    rw [e]; exact analyticAt_const
  | add p q hp hq =>
    have e : lie_generators_eq_smul K a (p + q) = fun w => lie_generators_eq_smul K a p w + lie_generators_eq_smul K a q w := funext fun w => by simp [lie_generators_eq_smul]
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have e : lie_generators_eq_smul K a (p * X i) = fun w => lie_generators_eq_smul K a p w * (a i + w i) := funext fun w => by simp [lie_generators_eq_smul]
    rw [e]
    exact hp.mul (analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt w))

def eval_inv_action : MvPolynomial (Fin n) K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => complex_evaluation_hom K a w)

theorem inverse_action_eq_germ (p : MvPolynomial (Fin n) K) : eval_inv_action K a p = ((lie_generators_eq_smul K a p : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) := rfl

variable {K a}

theorem polynomial_chart_ne_zero_at_origin (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : lie_generators_eq_smul K a p 0 ≠ 0 := by
  rw [substitution_zero_eq_aeval]; intro h; exact hp (hind (by rw [h, map_zero]))

theorem is_unit_eval_inv_action (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : IsUnit (eval_inv_action K a p) := by
  have exi_115 : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), lie_generators_eq_smul K a p w ≠ 0 := (continuous_polynomial_chart K a p).continuousAt.eventually_ne (polynomial_chart_ne_zero_at_origin hind hp)
  refine isUnit_iff_exists_inv.2 ⟨((fun w => (lie_generators_eq_smul K a p w)⁻¹ : (Fin n → ℂ) → ℂ) : Germ _ ℂ), ?_⟩
  rw [inverse_action_eq_germ, ← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  filter_upwards [exi_115] with w hw
  simp [hw]

def spec (hind : AlgebraicIndependent K a) : DifferentialGeneratingSystem n K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) K)) (g := eval_inv_action K a)
    fun y => is_unit_eval_inv_action hind (nonZeroDivisors.ne_zero y.2)

theorem specialization_eq_inverse_action (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    spec hind (algebraMap _ _ p) = eval_inv_action K a p := IsLocalization.lift_eq _ _

def exists_bounded_degree_map (hind : AlgebraicIndependent K a) : DifferentialGeneratingSystem n K →+* ℂ :=
  (IntermediateField.val _).toRingHom.comp hind.aevalEquivField.toRingEquiv.toRingHom

theorem algebra_map_eq_aeval_1 (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    exists_bounded_degree_map hind (algebraMap _ _ p) = aeval a p := hind.aevalEquivField_algebraMap_apply_coe p

theorem rep (hind : AlgebraicIndependent K a) (t : DifferentialGeneratingSystem n K) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = exists_bounded_degree_map hind t ∧ spec hind t = ↑f := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) t
  have hs : (s : MvPolynomial (Fin n) K) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have h0 := polynomial_chart_ne_zero_at_origin hind hs
  have exi_115 := (continuous_polynomial_chart K a s).continuousAt.eventually_ne h0
  have key := IsLocalization.mk'_spec (DifferentialGeneratingSystem n K) p s
  refine ⟨fun w => lie_generators_eq_smul K a p w / lie_generators_eq_smul K a s w, (analytic_at_polynomial_chart K a p 0).div (analytic_at_polynomial_chart K a s 0) h0, ?_, ?_⟩
  · have h1 := congrArg (exists_bounded_degree_map hind) key
    rw [map_mul, algebra_map_eq_aeval_1, algebra_map_eq_aeval_1] at h1
    show lie_generators_eq_smul K a p 0 / lie_generators_eq_smul K a s 0 = _
    rw [substitution_zero_eq_aeval] at h0 ⊢; rw [substitution_zero_eq_aeval]
    exact (eq_div_of_mul_eq h0 h1).symm
  · have h1 := congrArg (spec hind) key
    rw [map_mul, specialization_eq_inverse_action, specialization_eq_inverse_action] at h1
    have h2 : ((fun w => lie_generators_eq_smul K a p w / lie_generators_eq_smul K a s w : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) * eval_inv_action K a s = eval_inv_action K a p := by
      rw [inverse_action_eq_germ, inverse_action_eq_germ, ← Germ.coe_mul, Germ.coe_eq]
      filter_upwards [exi_115] with w hw
      simp [hw]
    exact (is_unit_eval_inv_action hind hs).mul_left_inj.1 (h1.trans h2.symm)

theorem spec_map_comp_assoc (hind : AlgebraicIndependent K a) :
    (spec hind).comp (algebraMap (MvPolynomial (Fin n) K) (DifferentialGeneratingSystem n K)) = eval_inv_action K a := IsLocalization.lift_comp _

variable (K a) in
def eval_germ_hom (y : (Fin n → ℂ) → ℂ) : Polynomial (MvPolynomial (Fin n) K) →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => (Polynomial.evalRingHom (y w)).comp (Polynomial.mapRingHom (complex_evaluation_hom K a w)))

theorem eval_ring_hom_eq_germ_hom (y : (Fin n → ℂ) → ℂ) :
    Polynomial.eval₂RingHom (eval_inv_action K a) (y : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = eval_germ_hom K a y := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    show ((fun w => complex_evaluation_hom K a w c : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (complex_evaluation_hom K a w) (Polynomial.C c)) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    show ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (complex_evaluation_hom K a w) Polynomial.X) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp

theorem exists_differential_polynomial_relation (analytic_geometry : SiegelGeometry.holds_for_admissible_forms.uniformized_torsion_subgroup) {κ : Type} [Fintype κ] (x : κ → ℂ) (j : Fin n → κ) (ha : ∀ i, x (j i) = a i)
    (hind : AlgebraicIndependent K a)
    (halg : ∀ k, ∃ P : Polynomial (DifferentialGeneratingSystem n K), P ≠ 0 ∧ P.eval₂ (exists_bounded_degree_map hind) (x k) = 0) :
    ∃ Y : (Fin n → ℂ) → κ → ℂ, (∀ k, AnalyticAt ℂ (fun w => Y w k) 0) ∧ Y 0 = x ∧
      (∀ i, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), Y w (j i) = x (j i) + w i) ∧
      ∀ P : MvPolynomial κ K, eval₂ K.subtype x P = 0 →
        ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), eval₂ K.subtype (Y w) P = 0 := by
  classical
  letI : Algebra (DifferentialGeneratingSystem n K) ℂ := (exists_bounded_degree_map hind).toAlgebra
  have h_loc_23275 : algebraMap (DifferentialGeneratingSystem n K) ℂ = exists_bounded_degree_map hind := rfl
  haveI : CharZero (DifferentialGeneratingSystem n K) := RingHom.charZero (exists_bounded_degree_map hind)
  have hint : ∀ k, IsIntegral (DifferentialGeneratingSystem n K) (x k) := fun k => by
    obtain ⟨P, hP, h⟩ := halg k
    exact IsAlgebraic.isIntegral (show IsAlgebraic (DifferentialGeneratingSystem n K) (x k) from ⟨P, hP, by rw [Polynomial.aeval_def]; exact h⟩)
  set E := IntermediateField.adjoin (DifferentialGeneratingSystem n K) (Set.range x) with hE
  haveI : FiniteDimensional (DifferentialGeneratingSystem n K) E :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨k, rfl⟩; exact hint k)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (DifferentialGeneratingSystem n K) E
  set α' : ℂ := (α : ℂ) with hα'
  have h_mem_75 : IsIntegral (DifferentialGeneratingSystem n K) α := IsIntegral.of_finite (DifferentialGeneratingSystem n K) α
  have h_loc_5862 : IsIntegral (DifferentialGeneratingSystem n K) α' := h_mem_75.map (IntermediateField.val E)
  have hR : ∀ k, ∃ FinitelyGeneratedRelAlgClosedBase : Polynomial (DifferentialGeneratingSystem n K), Polynomial.aeval α' FinitelyGeneratedRelAlgClosedBase = x k := by
    intro k
    have hk : (⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ : E) ∈
        IntermediateField.adjoin (DifferentialGeneratingSystem n K) ({α} : Set E) := by rw [hα]; trivial
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      h_mem_75.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hk
    obtain ⟨FinitelyGeneratedRelAlgClosedBase, h_loc_23653⟩ := hk
    refine ⟨FinitelyGeneratedRelAlgClosedBase, ?_⟩
    have h2 := congrArg (fun z : E => (z : ℂ)) h_loc_23653
    simp only at h2
    rw [← h2]
    exact Polynomial.aeval_algHom_apply (IntermediateField.val E) α FinitelyGeneratedRelAlgClosedBase
  choose R hR using hR
  set m := minpoly (DifferentialGeneratingSystem n K) α' with hm
  have hsep : m.Separable := (minpoly.irreducible h_loc_5862).separable
  have h_loc_3861 : Polynomial.aeval α' m = 0 := minpoly.aeval _ _
  have hdm : Polynomial.aeval α' (Polynomial.derivative m) ≠ 0 := hsep.aeval_derivative_ne_zero h_loc_3861
  obtain ⟨b, h_le_6898, dedekind_bound_of_eliminant⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin n) K)) m
  set mem_theta_addition_law_iff := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin n) K)) m with h_loc_23855
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero h_le_6898
  have h_mem_1359 : mem_theta_addition_law_iff.map (algebraMap _ (DifferentialGeneratingSystem n K)) = Polynomial.C (algebraMap _ (DifferentialGeneratingSystem n K) b) * m := by
    rw [dedekind_bound_of_eliminant, ← algebraMap_smul (DifferentialGeneratingSystem n K) b m, Polynomial.smul_eq_C_mul]
  let sh : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) ℂ :=
    eval₂Hom (MvPolynomial.C.comp K.subtype) fun i => MvPolynomial.C (a i) + MvPolynomial.X i
  have h_loc_20222 : ∀ w, (MvPolynomial.eval w).comp sh = complex_evaluation_hom K a w := by
    intro w
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [sh, complex_evaluation_hom]
    · simp [sh, complex_evaluation_hom]
  set mt := mem_theta_addition_law_iff.map sh with hmt
  have exi_115 : ∀ w y, SiegelGeometry.holds_for_admissible_forms.residue_weighted_subobject mt w y = (mem_theta_addition_law_iff.map (complex_evaluation_hom K a w)).eval y := by
    intro w y; simp only [SiegelGeometry.holds_for_admissible_forms.residue_weighted_subobject, hmt, Polynomial.map_map, h_loc_20222]
  have h_loc_19828 : complex_evaluation_hom K a 0 = (exists_bounded_degree_map hind).comp (algebraMap (MvPolynomial (Fin n) K) (DifferentialGeneratingSystem n K)) := by
    refine RingHom.ext fun p => ?_
    rw [eval_eq_lie_generators, substitution_zero_eq_aeval, RingHom.comp_apply, algebra_map_eq_aeval_1]
  have h_ne_158 : mem_theta_addition_law_iff.map (complex_evaluation_hom K a 0) = Polynomial.C (exists_bounded_degree_map hind (algebraMap _ _ b)) * m.map (exists_bounded_degree_map hind) := by
    rw [h_loc_19828, ← Polynomial.map_map, h_mem_1359, Polynomial.map_mul, Polynomial.map_C]
  have h_ne_zero_274 : exists_bounded_degree_map hind (algebraMap _ (DifferentialGeneratingSystem n K) b) ≠ 0 := by
    rw [algebra_map_eq_aeval_1]; intro h; exact analytic_polynomial_condition_of_special_linear (hind (by rw [h, map_zero]))
  have h_ne_zero_1111 : SiegelGeometry.holds_for_admissible_forms.residue_weighted_subobject mt 0 α' = 0 := by
    rw [exi_115, h_ne_158, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← h_loc_23275,
      ← Polynomial.aeval_def, h_loc_3861, mul_zero]
  have h_ne_zero_659 : SiegelGeometry.holds_for_admissible_forms.residue_weighted_subobject (Polynomial.derivative mt) 0 α' ≠ 0 := by
    have e : SiegelGeometry.holds_for_admissible_forms.residue_weighted_subobject (Polynomial.derivative mt) 0 α' = (Polynomial.derivative (mem_theta_addition_law_iff.map (complex_evaluation_hom K a 0))).eval α' := by
      simp only [SiegelGeometry.holds_for_admissible_forms.residue_weighted_subobject, hmt, Polynomial.derivative_map, Polynomial.map_map, h_loc_20222]
    rw [e, h_ne_158, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.derivative_map, Polynomial.eval_map, ← h_loc_23275, ← Polynomial.aeval_def]
    exact mul_ne_zero h_ne_zero_274 hdm
  obtain ⟨y, h_arg_12525, hy0, h_loc_14162, -⟩ := analytic_geometry (Fin n) mt 0 α' h_ne_zero_1111 h_ne_zero_659
  set coordinate_neighborhood := Polynomial.eval₂RingHom (spec hind) ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) with hSP
  have h_loc_8234 : coordinate_neighborhood m = 0 := by
    have h1 : coordinate_neighborhood (mem_theta_addition_law_iff.map (algebraMap _ (DifferentialGeneratingSystem n K))) = eval_germ_hom K a y mem_theta_addition_law_iff := by
      rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, spec_map_comp_assoc, ← Polynomial.coe_eval₂RingHom,
        eval_ring_hom_eq_germ_hom]
    have h2 : eval_germ_hom K a y mem_theta_addition_law_iff = 0 := by
      show ((fun w => (mem_theta_addition_law_iff.map (complex_evaluation_hom K a w)).eval (y w) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = 0
      rw [← Germ.coe_zero, Germ.coe_eq]
      filter_upwards [h_loc_14162] with w hw
      rw [exi_115] at hw; simpa using hw
    have h4 : coordinate_neighborhood (Polynomial.C (algebraMap _ (DifferentialGeneratingSystem n K) b)) * coordinate_neighborhood m = 0 := by rw [← map_mul, ← h_mem_1359, h1, h2]
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, specialization_eq_inverse_action, ← Polynomial.coe_eval₂RingHom, ← hSP] at h4
    exact (is_unit_eval_inv_action hind analytic_polynomial_condition_of_special_linear).mul_right_eq_zero.1 h4
  have key : ∀ G : Polynomial (DifferentialGeneratingSystem n K), Polynomial.aeval α' G = 0 → coordinate_neighborhood G = 0 := by
    intro G hG
    obtain ⟨H, rfl⟩ := minpoly.dvd (DifferentialGeneratingSystem n K) α' hG
    rw [map_mul, h_loc_8234, zero_mul]
  choose f h_analytic_41 eq_zero_of_rat_mul_integral pairing_sub_left using rep hind
  let Y : (Fin n → ℂ) → κ → ℂ := fun w k =>
    ∑ i ∈ Finset.range ((R k).natDegree + 1), f ((R k).coeff i) w * y w ^ i
  have h_mem_543 : ∀ k, AnalyticAt ℂ (fun w => Y w k) 0 := fun k => by
    have h := Finset.analyticAt_sum (Finset.range ((R k).natDegree + 1))
      (fun i _ => (h_analytic_41 ((R k).coeff i)).mul (h_arg_12525.pow i))
    convert h using 1
    funext w
    simp [Y, Finset.sum_apply]
  have h_mem_1528 : Y 0 = x := by
    funext k
    simp only [Y, eq_zero_of_rat_mul_integral, hy0]
    rw [← hR k, Polynomial.aeval_def, h_loc_23275, Polynomial.eval₂_eq_sum_range]
  have h_loc_7352 : ∀ k, ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = coordinate_neighborhood (R k) := by
    intro k
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    have e : (fun w => Y w k) = ∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i) := by
      funext w; simp [Y, Finset.sum_apply]
    calc ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i)) := by
          rw [e]; rfl
      _ = ∑ i ∈ Finset.range ((R k).natDegree + 1), Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (f ((R k).coeff i)) *
            Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) y ^ i := by simp only [map_sum, map_mul, map_pow]
      _ = _ := by simp only [pairing_sub_left]; rfl
  have h_loc_24996 : ∀ P : MvPolynomial κ K, (fun w => eval₂ K.subtype (Y w) P) =
      eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) (fun k w => Y w k) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => funext w; simp
    | add p q hp hq => rw [eval₂_add, ← hp, ← hq]; funext w; simp [eval₂_add]
    | mul_X p k hp => rw [eval₂_mul, eval₂_X, ← hp]; funext w; simp [eval₂_mul]
  set φ : K →+* Polynomial (DifferentialGeneratingSystem n K) :=
    (Polynomial.C).comp ((algebraMap (MvPolynomial (Fin n) K) (DifferentialGeneratingSystem n K)).comp MvPolynomial.C) with hφ
  have hrel : ∀ P : MvPolynomial κ K, ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) :
      Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = coordinate_neighborhood (eval₂ φ R P) := by
    intro P
    have e1 : (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))).comp ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) =
        coordinate_neighborhood.comp φ := by
      ext1 c
      show ((fun _ => (c : ℂ) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = coordinate_neighborhood (φ c)
      rw [hφ, hSP]
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, specialization_eq_inverse_action, inverse_action_eq_germ]
      congr 1
      funext w
      simp [lie_generators_eq_smul]
    have e2 : (⇑(Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) ∘ fun k w => Y w k) = ⇑coordinate_neighborhood ∘ R := funext h_loc_7352
    calc ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype)
            (fun k w => Y w k) P) := by rw [← h_loc_24996]; rfl
      _ = _ := by rw [MvPolynomial.eval₂_comp_left, e1, e2, ← MvPolynomial.eval₂_comp_left]
  refine ⟨Y, h_mem_543, h_mem_1528, fun i => ?_, fun P hP => ?_⟩
  · have hG : Polynomial.aeval α' (R (j i) - Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (DifferentialGeneratingSystem n K) (MvPolynomial.X i))) = 0 := by
      rw [map_sub, hR, Polynomial.aeval_C, h_loc_23275, algebra_map_eq_aeval_1, aeval_X, ha, sub_self]
    have h1 := key _ hG
    rw [map_sub, sub_eq_zero, ← h_loc_7352, hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, specialization_eq_inverse_action, inverse_action_eq_germ,
      Germ.coe_eq] at h1
    filter_upwards [h1] with w hw
    rw [hw]; simp [lie_generators_eq_smul, ha]
  · have hG : Polynomial.aeval α' (eval₂ φ R P) = 0 := by
      have e := MvPolynomial.eval₂_comp_left (Polynomial.aeval α').toRingHom φ R P
      have e1 : (Polynomial.aeval α').toRingHom.comp φ = K.subtype := by
        ext1 c
        show Polynomial.aeval α' (φ c) = (c : ℂ)
        rw [hφ, RingHom.comp_apply, RingHom.comp_apply, Polynomial.aeval_C, h_loc_23275, algebra_map_eq_aeval_1, MvPolynomial.aeval_C]
        rfl
      have e2 : (⇑(Polynomial.aeval α').toRingHom ∘ R) = x := funext hR
      rw [e1, e2] at e
      exact e.trans hP
    have h1 := key _ hG
    rw [← hrel, ← Germ.coe_zero, Germ.coe_eq] at h1
    exact h1

end is_admissible_matrix.BinaryPolynomial_1.ProjectiveVarieties_1
