module

public import P.MatrixListProdBound_M52671
public import P.ChartValueBounds_M38633
public import P.EllipticRelationDescent_M58451
public import P.ExistsBoundedIntEvalNeZero_M71008
import P.DifferentialHeightData_M19465

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def LocalMatrixApproximation.Pair (S : LocalMatrixApproximation dep) (Z : S.Ω.Sub Unit)
    (b : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)) : Prop :=
  (∃ z T θ, (exists_field_extension_of_integral dep T).Nonempty ∧ Z = S.weighted_threshold_event z T θ ∧ b = S.weighted_elimination_submodule z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : PolynomialElimination_2.RelationTerm dep, 1 / 2 ≤ ω β.1.1) ∧
    Z = S.weighted_threshold_subspace ω γ ∧ b = S.weighted_height_submodule ω γ
private theorem eval_comp_lattice_hom {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'}
    (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b) (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L)
    (x : BoundedLatticePairs α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x <;> simp [BoundedLatticePairs.eval, *]

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ)
  (b b' : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N))
private theorem weighted_submodule_subobject_sup : S.subobject_of_weighted_submodule t (b ⊔ b') = S.subobject_of_weighted_submodule t b ⊔ S.subobject_of_weighted_submodule t b' := by
  simp only [subobject_of_weighted_submodule, Submodule.map_sup, bilinear_columns_submodule_sup]
private theorem weighted_subobject_inf : S.subobject_of_weighted_submodule t (b ⊓ b') = S.subobject_of_weighted_submodule t b ⊓ S.subobject_of_weighted_submodule t b' := by
  simp only [subobject_of_weighted_submodule, Submodule.map_inf _ S.h.bas.equivFun.injective, bilinear_columns_submodule_inf]
private theorem basis_card_pos : 0 < Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) := by
  have := S.ok.exi_138
  rw [S.ok.discriminant_eq] at this
  refine Fintype.card_pos_iff.2 ⟨⟨0, ?_⟩⟩
  simp only [PolynomialElimination_2.weighted_span_value, map_zero]
  nlinarith [mul_pos S.ok.ε_pos S.ok.ε_pos]
private theorem subspace_distance_le_card_witnesses : 0 ≤ subspace_distance_3 b b' ∧ subspace_distance_3 b b' ≤ Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) := by
  haveI := Module.Finite.of_basis S.h.bas
  have h₁ : (Module.finrank (preserves_product_and_polynomial S.p) b' : ℝ) ≤ Module.finrank (preserves_product_and_polynomial S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have h₂ : (Module.finrank (preserves_product_and_polynomial S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) := by
    rw [← Module.finrank_eq_card_basis S.h.bas]; exact Nat.cast_le.2 (Submodule.finrank_le _)
  exact ⟨sub_nonneg.2 h₁, by
    unfold subspace_distance_3; linarith [(Module.finrank (preserves_product_and_polynomial S.p) b').cast_nonneg (α := ℝ)]⟩
private theorem elimination_dimension_bound {e : ℝ}
    (total : |Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P| ≤ e) :
    |subspace_distance_3 b b' * eta_100 (S.one_le_valuation_of_integral_ratios t) -
      S.X.analytic_at_of_local_condition S.P * (subspace_distance_3 b b' /
        Module.finrank (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N))| ≤ e := by
  obtain ⟨h₀, h₁⟩ := subspace_distance_le_card_witnesses S b b'
  have hn : (0 : ℝ) < Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) := by exact_mod_cast basis_card_pos S
  rw [Module.finrank_eq_card_basis S.h.bas]
  have : subspace_distance_3 b b' * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P * (subspace_distance_3 b b' / Fintype.card (FiniteRelationWitnesses S.p dep S.P.N)) =
      subspace_distance_3 b b' / Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) *
        (Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P) := by
    field_simp
  rw [this, abs_mul, abs_of_nonneg (div_nonneg h₀ hn.le)]
  exact (mul_le_mul (div_le_one_of_le₀ h₁ hn.le) total (abs_nonneg _) zero_le_one).trans
    (one_mul e).le
end LocalMatrixApproximation

theorem LocalMatrixApproximation.local_matrix_evaluation_distance (S : LocalMatrixApproximation dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ) {α : Type}
    (b : α → Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)) (x y : BoundedLatticePairs α) :
    Con_101.rel (x.eval fun a => S.subobject_of_weighted_submodule t (b a)) (y.eval fun a => S.subobject_of_weighted_submodule t (b a)) =
      subspace_distance_3 (x.eval b) (y.eval b) * eta_100 (S.one_le_valuation_of_integral_ratios t) := by
  rw [eval_comp_lattice_hom (LocalMatrixApproximation.weighted_submodule_subobject_sup S t) (LocalMatrixApproximation.weighted_subobject_inf S t), eval_comp_lattice_hom (LocalMatrixApproximation.weighted_submodule_subobject_sup S t) (LocalMatrixApproximation.weighted_subobject_inf S t),
    Con_101.rel_eq_val_sup_sub, ← LocalMatrixApproximation.weighted_submodule_subobject_sup]
  show eta_100 _ - eta_100 _ = _
  rw [PolynomialMeasure_5.valuation_multiplier_product S t, PolynomialMeasure_5.valuation_multiplier_product S t, subspace_distance_3, sub_mul]

private theorem AbelianUniformization.eve_100 {Q Q' : LocalMatrixApproximation dep → ℝ → Prop} (h : AbelianUniformization dep Q) (h' : AbelianUniformization dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    AbelianUniformization dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε, hC, hε, q⟩ := h
  obtain ⟨C', ε', -, hε', q'⟩ := h'
  exact ⟨max C C', min ε ε', le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left _ _) (q S (hS.trans (min_le_left _ _))),
      mono' S _ _ (le_max_right _ _) (q' S (hS.trans (min_le_right _ _)))⟩⟩

private theorem LocalMatrixApproximation.neg_mul_error_bound_mono_1 (S : LocalMatrixApproximation dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analytic_at_of_local_condition S.P ≤ C' * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  gcongr
  exacts [S.analytic_parameter_pos.le, S.ok.ε_pos.le]

private theorem local_parameter_submodule_bound (dep : ι → ℕ) (C₀ : ℝ) :
    AbelianUniformization dep fun S C => ∀ t, S.GeneralPosition_1 t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.Pol_101 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      Con_101.is_term_conditional_prod (S.exists_compact_nonvanishing_control_1 t Z) (S.subobject_of_weighted_submodule t b) ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C, ε, hC, hε, q⟩ := (uniformization_general_position dep C₀).eve_100 (uniformization_weighted_general_position dep C₀)
    (fun S _ _ h q t g z T θ n => (q t g z T θ n).trans (S.neg_mul_error_bound_mono_1 h))
    (fun S _ _ h q t g ω γ h₁ h₂ => (q t g ω γ h₁ h₂).trans (S.neg_mul_error_bound_mono_1 h))
  refine ⟨C, ε, hC, hε, fun S hS t g Z b hP => ?_⟩
  rcases hP with ⟨z, T, θ, n, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  exacts [⟨⟨le_sup_right, sup_le inf_le_left S.polynomial_atlas_le⟩, (q S hS).1 t g z T θ n⟩,
    ⟨⟨le_sup_right, sup_le inf_le_left S.polynomial_atlas_le⟩, (q S hS).2 t g ω γ h₁ h₂⟩]

theorem abs_rel_eval_sub_bound (dep : ι → ℕ) :
    AbelianUniformization dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : BoundedLatticePairs α),
    (x.box_parametrization_principle fun a => S.Pair (Z a) (b a)) → (y.box_parametrization_principle fun a => S.Pair (Z a) (b a)) →
    |Con_101.rel (x.eval Z) (y.eval Z) - S.X.analytic_at_of_local_condition S.P * (subspace_distance_3 (x.eval b) (y.eval b) /
      Module.finrank (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N))| ≤
        C * (matrix_list_prod_bound x + matrix_list_prod_bound y) * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := exists_witt_coefficients_of_support_bound dep
  obtain ⟨C₁, ε₁, hC₁, hε₁, mab_100⟩ := local_parameter_submodule_bound dep C₀
  obtain ⟨C₂, ε₂, -, hε₂, exists_compact_nonvanishing_control_1⟩ := analytic_chart_error_bound dep C₀
  obtain ⟨C₃, ε₃, -, h_lt_712, tot⟩ := lie_word_functional_of_graph_condition dep C₀
  refine ⟨6 * max C₁ (max C₂ C₃), min ε₀ (min ε₁ (min ε₂ ε₃)), by positivity,
    lt_min hε₀ (lt_min hε₁ (lt_min hε₂ h_lt_712)), fun S hS α Z b x y hx hy => ?_⟩
  simp only [le_min_iff] at hS
  obtain ⟨s₀, s₁, s₂, s₃⟩ := hS
  obtain ⟨t, ht⟩ := gen S s₀
  have k₁ := S.neg_mul_error_bound_mono_1 (le_max_left C₁ (max C₂ C₃))
  have k₂ := S.neg_mul_error_bound_mono_1 ((le_max_left C₂ C₃).trans (le_max_right C₁ _))
  have k₃ := S.neg_mul_error_bound_mono_1 ((le_max_right C₂ C₃).trans (le_max_right C₁ _))
  have pair : ∀ a, S.Pair (Z a) (b a) → _ := fun a h =>
    (mab_100 S s₁ t ht (Z a) (b a) h).imp_right fun d => d.trans k₁
  have rel := lattice_evaluation_error_bound (O := S.X.Pol_101 S.P) (M := S.X.M S.P) (c := eta_100 (S.X.Pol_101 S.P))
    (fun A _ h => S.compact_control_inf t A h) (fun A h₁ h₂ => (exists_compact_nonvanishing_control_1 S s₂ t ht A h₁ h₂).trans k₂)
    (hx.mono pair) (hy.mono pair)
  rw [LocalMatrixApproximation.local_matrix_evaluation_distance] at rel
  have tt := (tot S s₃ t ht).trans k₃
  have pow_100 := LocalMatrixApproximation.elimination_dimension_bound S t (x.eval b) (y.eval b) tt
  have hw : (1 : ℝ) ≤ matrix_list_prod_bound x + matrix_list_prod_bound y := by exact_mod_cast (one_le_list_prod_bound x).trans (Nat.le_add_right _ _)
  have := abs_sub_le (Con_101.rel (x.eval Z) (y.eval Z)) (subspace_distance_3 (x.eval b) (y.eval b) * eta_100 (S.one_le_valuation_of_integral_ratios t))
    (S.X.analytic_at_of_local_condition S.P * (subspace_distance_3 (x.eval b) (y.eval b) /
      Module.finrank (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)))
  nlinarith [mul_nonneg (sub_nonneg.2 hw) ((abs_nonneg _).trans tt)]

end Ari_102.Pri_101.prime_power_bound_condition
