import P.ProjectiveImageCriterion_M51939
import P.PowMulMemOfSpanMulLe_M04593

noncomputable section

namespace w_arith.EffectiveForm_1.IntermediateFieldPolynomial_7

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds MvPolynomial
open scoped Classical

abbrev Box (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem box_injective_1 : Function.Injective (box (n := n)) := fun s t h => by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [box, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

def map_pow_and_aeval_of_map_mul_right (a : Box n → k) : MvPolynomial (Fin 2) k := ∑ t, monomial (box t) (a t)

theorem nested_coefficient_eq (a : Box n → k) (t : Box n) : (map_pow_and_aeval_of_map_mul_right a).coeff (box t) = a t := by
  simp [map_pow_and_aeval_of_map_mul_right, coeff_monomial, box_injective_1.eq_iff]

theorem matrix_solution_eval (a : Box n → k) (z : Fin 2 → K) :
    aeval z (map_pow_and_aeval_of_map_mul_right a) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  simp [map_pow_and_aeval_of_map_mul_right, aeval_monomial, Finsupp.prod_fintype, box, Algebra.smul_def]

theorem polynomial_solution_ne_zero {a : Box n → k} (h : a ≠ 0) : map_pow_and_aeval_of_map_mul_right a ≠ 0 := fun e =>
  h (funext fun t => by rw [← nested_coefficient_eq a t, e]; rfl)

theorem lifted_constraint_subspace {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : SmoothCurve_1.QuadraticAlgebraPresentation n z G) :
    ProjectiveImageCriterion (fun t : Box n => G.coeff (box t)) z := by
  have e : map_pow_and_aeval_of_map_mul_right (fun t : Box n => G.coeff (box t)) = G := by
    ext m
    by_cases hm : ∃ t : Box n, box t = m
    · obtain ⟨t, rfl⟩ := hm
      exact nested_coefficient_eq _ t
    · have : G.coeff m = 0 := by
        by_contra h0
        have le (i) : m i ≤ n :=
          ((monomial_le_degreeOf i (mem_support_iff.2 h0)).trans (degreeOf_le_totalDegree _ _)).trans h.2.2.2
        exact hm (exists_box_index m (le 0) (le 1))
      rw [this, map_pow_and_aeval_of_map_mul_right, coeff_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [coeff_monomial, ite_eq_right fun e => hm ⟨t, e⟩]
  refine ⟨fun h0 => h.2.1 ?_, by rw [← matrix_solution_eval, e]; exact h.2.2.1⟩
  rw [← e, h0]
  simp [map_pow_and_aeval_of_map_mul_right]

def frame_place_condition (X : Frame k K) {s M : ℕ} (b : Fin s → k) (L : ℕ) (ξ : Fin M → k) (Q : Fin M → Place_1 k K) : Prop :=
  Set.range Q = eq_zero_of_grid_vanishing X b L ∧ ∀ j, ξ j = (Q j).val X.x

end

theorem exists_ring_model_of_galois_rat_func {α β : Type} {T : Set β} (hT : T.Countable) {r : α → β → Prop} (h : ∀ b, {a | r a b}.Countable)
    (hr : ∀ a b, r a b → b ∈ T) : {a | ∃ b, r a b}.Countable :=
  (hT.biUnion fun b _ => h b).mono fun a ⟨b, hb⟩ => Set.mem_biUnion (hr a b hb) hb

theorem countable_tuples_with_range {α : Type} (G : Set α) (M : ℕ) : {Q : Fin M → α | Set.range Q = G}.Countable := by
  by_cases h : G.Finite
  · refine (Set.Finite.pi' fun _ : Fin M => h).countable.mono ?_
    rintro Q rfl j
    exact ⟨j, rfl⟩
  · exact Set.countable_empty.mono fun Q hQ => h (by rw [← show Set.range Q = G from hQ]; exact Set.finite_range Q)

variable {Γ Γ' : AnalyticLocalSection}

theorem fg_adjoin_and_is_transcendence_basis {W W' : Γ.P → Type} {y} (h : parameterized_family_condition Γ W y) (e : ∀ π, W' π → W π) :
    parameterized_family_condition Γ W' fun π x j => y π x (e π j) := parameterized_family_condition.intro fun _ ρ j => h.pullback_of_parameter_condition ρ fun π => e _ (j π)

theorem pull {C X s b} (h : BoundedCurveFrames Γ C X s b) (ρ : Hom Γ' Γ) : BoundedCurveFrames Γ' (ρ.transcendental_second_coordinate C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.inertia_action_of_finite_order, h.homogeneous_system_of_integral_extension.pull ρ⟩

theorem subgroup_growth_fin_square {P : Type} [Pol_100 P] {n : P → ℕ} (h : SublatticeShiftAndTailConditions n) : subgroup_growth_condition fun π => Box (n π) :=
  (subgroup_growth_condition.fin (h.add (.const 1))).witt_filtration_finset_prod (subgroup_growth_condition.fin (h.add (.const 1)))

variable (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses)
include nhds_within_eq_of_generation_bounds

theorem frame_place_condition_of_bounded (wl : ProjectiveModelCriteria) {C X s b} {L M : Γ.P → ℕ} {ξ Q} (h : BoundedCurveFrames Γ C X s b) (hL : SublatticeShiftAndTailConditions L) (hM : SublatticeShiftAndTailConditions M)
    (hξ : parameterized_family_condition Γ (fun π => Fin (M π)) ξ) (hQ : place_family_condition_1 Γ C (fun π => Fin (M π)) Q) :
    matrix_abs_value Γ fun π x => frame_place_condition (X π x) (b π x) (L π) (ξ π x) (Q π x) :=
  nhds_within_eq_of_generation_bounds.defs.and (wl.eq_zero_of_grid_vanishing h hL hM hQ) (nhds_within_eq_of_generation_bounds.defs.hom_bound (R := fun π x j => ξ π x j = (Q π x j).val (X π x).x) (.fin hM)
    fun _ ρ j => nhds_within_eq_of_generation_bounds.homogeneous_term_weight.eq (hξ.pullback_of_parameter_condition ρ j) (nhds_within_eq_of_generation_bounds.pl.val (h.cur.pull ρ) (hQ.pullback_of_parameter_condition ρ j) (h.x.pull ρ)))

theorem coordinate_matrix_compatibility {C} {I J : Γ.P → Type} {A Q f} (h : TranscendentalParameter Γ C) (hI : subgroup_growth_condition I) (blo_104 : subgroup_growth_condition J)
    (hA : parameterized_family_condition Γ (fun π => I π × J π) A) (hQ : place_family_condition_1 Γ C J Q) (hf : coordinate_family_compatible Γ C I f) :
    matrix_abs_value Γ fun π x => ∀ t : I π × J π, A π x t = (Q π x t.2).val (f π x t.1) :=
  nhds_within_eq_of_generation_bounds.defs.hom_bound (R := fun π x (t : I π × J π) => A π x t = (Q π x t.2).val (f π x t.1)) (hI.witt_filtration_finset_prod blo_104)
    fun _ ρ j => nhds_within_eq_of_generation_bounds.homogeneous_term_weight.eq (hA.pullback_of_parameter_condition ρ j)
      (nhds_within_eq_of_generation_bounds.pl.val (h.pull ρ) (hQ.pullback_of_parameter_condition ρ fun π => (j π).2) (hf.pullback_of_parameter_condition ρ fun π => (j π).1))

theorem card_le_pow_of_binary_map_height_bound (wl : ProjectiveModelCriteria) {P : Type} [Pol_100 P] {V κ : P → Type} {n : P → ℕ} (hn : SublatticeShiftAndTailConditions n) (a : ∀ π, κ π → V π)
    (co : ∀ π, Box (n π) → κ π) (S : ∀ π, (V π → ℂ) → ComplexFieldWithCoordinates → Prop)
    (hS : ∀ (Γ : AnalyticLocalSection) (ρ : Γ.P → P) (y : ∀ π, Γ.X π → V (ρ π) → ℂ) C, SublatticeShiftAndTailConditions ρ → parameterized_family_condition Γ (fun π => V (ρ π)) y →
      TranscendentalParameter Γ C → matrix_abs_value Γ fun π x => S (ρ π) (y π x) (C π x))
    (hc : ∀ π C, complex_realization_condition (a π) fun y => S π y C) :
    uniform_complex_relation V (fun π y => ∃ C : ComplexFieldWithCoordinates, C.PolynomialGrowthFiltration (2 * n π) ∧ ProjectiveImageCriterion (fun t => y (a π (co π t))) C.z ∧ S π y C) ∧
      ∀ π, complex_realization_condition (a π) fun y => ∃ C : ComplexFieldWithCoordinates, C.PolynomialGrowthFiltration (2 * n π) ∧ ProjectiveImageCriterion (fun t => y (a π (co π t))) C.z ∧ S π y C := by
  have d : local_section_relation ((AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters V) fun π x C => S π x.2 C := fun Γ ρ C hC =>
    hS Γ ρ.par _ C ρ.inertia_action_of_finite_order ((nhds_within_eq_of_generation_bounds.defs.var (Γ := .exists_valuation_adapted_coordinates P) V).pull ρ) hC
  refine ⟨nhds_within_eq_of_generation_bounds.cur.ex (Γ := (AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters V)
    (R := fun π x C => ProjectiveImageCriterion (fun t => x.2 (a π (co π t))) C.z ∧ S π x.2 C) ((SublatticeShiftAndTailConditions.const 2).mul hn)
    fun Γ ρ C hC => nhds_within_eq_of_generation_bounds.defs.and (wl.model hC (hn.comp ρ.inertia_action_of_finite_order)
      (fg_adjoin_and_is_transcendence_basis ((nhds_within_eq_of_generation_bounds.defs.var (Γ := .exists_valuation_adapted_coordinates P) V).pull ρ) fun π t => a _ (co _ t))) (d Γ ρ C hC), fun π c => ?_⟩
  by_cases h0 : (fun t => c (co π t)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := nhds_within_eq_of_generation_bounds.cur.list _ (polynomial_solution_ne_zero h0)
  refine (Set.countable_iUnion fun i => hc π (T i) c).mono ?_
  rintro y ⟨⟨C, -, h, h'⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((matrix_solution_eval _ _).trans h.2)
  exact Set.mem_iUnion.2 ⟨i, (hi _ _ d π (PUnit.unit, y)).1 h', rfl⟩

end w_arith.EffectiveForm_1.IntermediateFieldPolynomial_7
