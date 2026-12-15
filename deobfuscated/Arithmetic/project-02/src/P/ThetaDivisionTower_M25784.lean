import P.SubmoduleLimitModel_M79422
noncomputable section
namespace w_arith.EffectiveForm_1
namespace PolynomialAtlas
open MvPolynomial IntermediateFieldIndependence_2
open scoped Classical

abbrev B := Bool × ℕ × ℕ

def map_coordinate_family (Γ : AnalyticLocalSection) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.exists_common_coordinate_indexing W) (Γ.exists_common_coordinate_indexing W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, SublatticeShiftAndTailConditions.bounded_sum_of_size_le_1 SublatticeShiftAndTailConditions.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem parameterized_family_precomp {Γ : AnalyticLocalSection} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : parameterized_family_condition Γ W' a)
    (f : ∀ π, W π → W' π) : parameterized_family_condition Γ W fun π x w => a π x (f π w) := scalar_family_condition.pull h (map_coordinate_family Γ f)

theorem matrix_abs_value_forall (hD : PredicateClosureAxioms) {Γ : AnalyticLocalSection} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => R π x.1 x.2) : matrix_abs_value Γ fun π x => ∀ a, R π x a :=
  hD.polynomial_bound_eq_1 fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.exists_exponential_counting_parameters W)) ha

theorem matrix_bound_exists (hD : PredicateClosureAxioms) {Γ : AnalyticLocalSection} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => R π x.1 x.2) : matrix_abs_value Γ fun π x => ∃ a, R π x a :=
  hD.exists_hom_witness fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.exists_exponential_counting_parameters W)) ha

abbrev ThetaDivisionTower (Γ : AnalyticLocalSection) (p : ∀ π, Γ.X π → MvPolynomial (Fin 2) ℂ) : Prop :=
  scalar_family_condition (Γ.exists_exponential_counting_parameters fun _ => Fin 2) fun π x => eval x.2 (p π x.1)

section
variable {Γ : AnalyticLocalSection}

theorem polynomial_generator_bound (hD : PredicateClosureAxioms) (hP : BivariateEncodingLaws) {D : Γ.P → ℕ} (packing_degree_bound_1 : SublatticeShiftAndTailConditions D) {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (hy : parameterized_family_condition Γ (fun _ => ℕ × ℕ) y) : ThetaDivisionTower Γ fun π x => cont_diff_and_polynomial_of_linear_generators (D π) (y π x) :=
  hP.homogeneous_term_weight (Γ := Γ.exists_exponential_counting_parameters fun _ => Fin 2) packing_degree_bound_1 (parameterized_family_condition.pull hy (Hom.family_projection Γ _)) (hD.var _)

theorem polynomial_generator_differentiability (hD : PredicateClosureAxioms) (hP : BivariateEncodingLaws) {D : Γ.P → ℕ} (packing_degree_bound_1 : SublatticeShiftAndTailConditions D) {y : ∀ π, Γ.X π → B → ℂ}
    (hy : parameterized_family_condition Γ (fun _ => B) y) (b : Bool) : ThetaDivisionTower Γ fun π x => cont_diff_and_polynomial_of_linear_generators (D π) fun m => y π x (b, m) :=
  polynomial_generator_bound hD hP packing_degree_bound_1 (parameterized_family_precomp hy fun _ m => (b, m))

theorem theta_division_tower_mul (hT : AnalyticGraphCriterion) {p q} (hp : ThetaDivisionTower Γ p) (hq : ThetaDivisionTower Γ q) : ThetaDivisionTower Γ fun π x => p π x * q π x :=
  scalar_family_condition.congr (hT.mul hp hq) fun _ _ => map_mul _ _ _

theorem theta_division_tower_add (hT : AnalyticGraphCriterion) {p q} (hp : ThetaDivisionTower Γ p) (hq : ThetaDivisionTower Γ q) : ThetaDivisionTower Γ fun π x => p π x + q π x :=
  scalar_family_condition.congr (hT.add hp hq) fun _ _ => map_add _ _ _

theorem theta_division_tower_sub (hT : AnalyticGraphCriterion) {p q} (hp : ThetaDivisionTower Γ p) (hq : ThetaDivisionTower Γ q) : ThetaDivisionTower Γ fun π x => p π x - q π x :=
  scalar_family_condition.congr (hT.sub hp hq) fun _ _ => map_sub _ _ _

theorem theta_division_tower_constant {a : ∀ π, Γ.X π → ℂ} (ha : scalar_family_condition Γ a) : ThetaDivisionTower Γ fun π x => MvPolynomial.C (a π x) :=
  scalar_family_condition.congr (scalar_family_condition.pull ha (Hom.family_projection Γ _)) fun _ _ => eval_C _

theorem theta_aeval_eq_zero_predicate (hD : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) (hP : BivariateEncodingLaws) {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} (hC : TranscendentalParameter Γ C) {p}
    (hp : ThetaDivisionTower Γ p) : matrix_abs_value Γ fun π x => aeval (C π x).z (p π x) = 0 :=
  matrix_abs_value.congr (matrix_abs_value_forall hD (R := fun π x a => (C π x).power_series_evaluation_condition a → eval a (p π x) = 0) (hD.imp hC.2 (hT.eq hp hT.zero)))
    fun π x => hP.null _ _

theorem det_eq_zero_cases {K : Type} [Field K] (a b c d : K) : a / b = c / d ↔ (b = 0 ∧ d = 0) ∨
    (b = 0 ∧ d ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ d = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ d ≠ 0 ∧ a * d - c * b = 0) := by
  rcases eq_or_ne b 0 with hb | hb <;> rcases eq_or_ne d 0 with hd | hd
  · simp [hb, hd]
  · simp [hb, hd, eq_comm (a := (0 : K)), div_eq_zero_iff]
  · simp [hb, hd, div_eq_zero_iff]
  · simp [hb, hd, div_eq_div_iff hb hd, sub_eq_zero]

theorem matrix_bound_aeval (hD : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) (hP : BivariateEncodingLaws) {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} (hC : TranscendentalParameter Γ C)
    {p q p' q'} (hp : ThetaDivisionTower Γ p) (hq : ThetaDivisionTower Γ q) (hp' : ThetaDivisionTower Γ p') (hq' : ThetaDivisionTower Γ q') :
    matrix_abs_value Γ fun π x => aeval (C π x).z (p π x) / aeval (C π x).z (q π x) =
      aeval (C π x).z (p' π x) / aeval (C π x).z (q' π x) := by
  have Z := fun {r} (hr : ThetaDivisionTower Γ r) => theta_aeval_eq_zero_predicate hD hT hP hC hr
  refine matrix_abs_value.congr (hD.or (hD.and (Z hq) (Z hq')) (hD.or (hD.and (Z hq) (hD.and (hD.not (Z hq')) (Z hp')))
    (hD.or (hD.and (hD.not (Z hq)) (hD.and (Z hq') (Z hp)))
      (hD.and (hD.not (Z hq)) (hD.and (hD.not (Z hq')) (Z (theta_division_tower_sub hT (theta_division_tower_mul hT hp hq') (theta_division_tower_mul hT hp' hq))))))))
    fun π x => ?_
  rw [det_eq_zero_cases]
  simp only [map_sub, map_mul, ne_eq]

theorem bivariate_family_comparison (hD : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) (hP : BivariateEncodingLaws) {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} (hC : TranscendentalParameter Γ C)
    {D D' : Γ.P → ℕ} (packing_degree_bound_1 : SublatticeShiftAndTailConditions D) (h_loc_937 : SublatticeShiftAndTailConditions D') {y y' : ∀ π, Γ.X π → B → ℂ} (hy : parameterized_family_condition Γ (fun _ => B) y)
    (hy' : parameterized_family_condition Γ (fun _ => B) y') : matrix_abs_value Γ fun π x => (C π x).bounded_aeval_of_common_denominator (D π) (y π x) = (C π x).bounded_aeval_of_common_denominator (D' π) (y' π x) :=
  matrix_bound_aeval hD hT hP hC (polynomial_generator_differentiability hD hP packing_degree_bound_1 hy true) (polynomial_generator_differentiability hD hP packing_degree_bound_1 hy false) (polynomial_generator_differentiability hD hP h_loc_937 hy' true)
    (polynomial_generator_differentiability hD hP h_loc_937 hy' false)

theorem matrix_predicate_of_family (hD : PredicateClosureAxioms) {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} {φ : ∀ π x, (C π x).K} (h : compatible_field_section Γ C φ) {D : Γ.P → ℕ}
    (packing_degree_bound_1 : SublatticeShiftAndTailConditions D) {y : ∀ π, Γ.X π → B → ℂ} (hy : parameterized_family_condition Γ (fun _ => B) y) :
    matrix_abs_value Γ fun π x => φ π x = (C π x).bounded_aeval_of_common_denominator (D π) (y π x) :=
  hD.subst (R := fun π x v => φ π x = (C π x).bounded_aeval_of_common_denominator (D π) v) (h.2.pull (((Hom.exists_root_reflection_matrix Γ).induced_differential_operator packing_degree_bound_1).exists_exponential_counting_parameters _)) hy

end

theorem polynomial_generators_zero (D : ℕ) : cont_diff_and_polynomial_of_linear_generators D (fun _ => 0) = 0 := by simp [cont_diff_and_polynomial_of_linear_generators]

theorem exists_nonvanishing_limit_vector (hR : SubmoduleLimitModel) (hP : BivariateEncodingLaws) (C : ComplexFieldWithCoordinates) (n : ℕ) (hn : C.PolynomialGrowthFiltration n) (f : C.K) (D : ℕ)
    (hD : frobenius_filtration_independence_bound ℂ f + (n + 1) ^ 2 ≤ D) : ∃ y, f = C.bounded_aeval_of_common_denominator D y ∧ aeval C.z (cont_diff_and_polynomial_of_linear_generators D fun m => y (false, m)) ≠ 0 := by
  by_cases hf : f = 0
  · refine ⟨fun q : B => if q.1 then 0 else (1 : MvPolynomial (Fin 2) ℂ).coeff
      (Finsupp.equivFunOnFinite.symm ![q.2.1, q.2.2]), ?_⟩
    have h1 : cont_diff_and_polynomial_of_linear_generators D (fun m => (1 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = 1 :=
      hP.exists_theta_mem_mul_with_smul_identity 1 D fun j => by rw [← C_1, degreeOf_C]; exact Nat.zero_le _
    simp only [Bool.false_eq_true, ite_false, ite_true, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, h1, polynomial_generators_zero, map_zero, map_one, zero_div, hf]
    exact ⟨trivial, one_ne_zero⟩
  · obtain ⟨y, hy⟩ := (hR C n hn).2 f D hD
    refine ⟨y, hy, fun h0 => hf ?_⟩
    rw [hy, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, h0, div_zero]

end PolynomialAtlas
end w_arith.EffectiveForm_1

