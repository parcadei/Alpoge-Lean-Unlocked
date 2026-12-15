module

public import P.MatrixListProdBound_M52671
public import P.ChartValueBounds_M38633
public import P.EllipticRelationDescent_M58451
public import P.ExistsBoundedIntEvalNeZero_M71008

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def LocalMatrixApproximation.Pair (S : LocalMatrixApproximation dep) (Z : S.Ω.Sub Unit) (b : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)) : Prop :=
  (∃ z T θ, (exists_field_extension_of_integral dep T).Nonempty ∧ Z = S.weighted_threshold_event z T θ ∧ b = S.weighted_elimination_submodule z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : PolynomialElimination_2.RelationTerm dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.weighted_threshold_subspace ω γ ∧ b = S.weighted_height_submodule ω γ
private theorem eval_comp_lattice_hom {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : BoundedLatticePairs α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [BoundedLatticePairs.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [BoundedLatticePairs.eval, ih, ih', inf]

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ) (b b' : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N))
private theorem weighted_submodule_subobject_sup : S.subobject_of_weighted_submodule t (b ⊔ b') = S.subobject_of_weighted_submodule t b ⊔ S.subobject_of_weighted_submodule t b' := by
  rw [subobject_of_weighted_submodule, Submodule.map_sup, bilinear_columns_submodule_sup, subobject_of_weighted_submodule, subobject_of_weighted_submodule]
private theorem weighted_subobject_inf : S.subobject_of_weighted_submodule t (b ⊓ b') = S.subobject_of_weighted_submodule t b ⊓ S.subobject_of_weighted_submodule t b' := by
  rw [subobject_of_weighted_submodule, Submodule.map_inf _ S.h.bas.equivFun.injective, bilinear_columns_submodule_inf, subobject_of_weighted_submodule, subobject_of_weighted_submodule]
private theorem valuation_multiplier_product : eta_100 (S.subobject_of_weighted_submodule t b) = Module.finrank (preserves_product_and_polynomial S.p) b * eta_100 (S.one_le_valuation_of_integral_ratios t) := by
  rw [subobject_of_weighted_submodule, column_weight_eq_finrank_mul, LinearEquiv.finrank_map_eq]
private theorem relation_card_eq_witness_card :
    Module.finrank (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N) = Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
private theorem basis_card_pos : 0 < Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [PolynomialElimination_2.weighted_span_value] using S.period_index_pos⟩⟩
private theorem subspace_distance_le_card_witnesses : 0 ≤ subspace_distance_3 b b' ∧ subspace_distance_3 b b' ≤ Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (preserves_product_and_polynomial S.p) b' : ℝ) ≤ Module.finrank (preserves_product_and_polynomial S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (preserves_product_and_polynomial S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.relation_card_eq_witness_card)
  rw [subspace_distance_3]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (preserves_product_and_polynomial S.p) b')]
private theorem elimination_dimension_bound {e : ℝ} (total : |Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P| ≤ e) :
    |subspace_distance_3 b b' * eta_100 (S.one_le_valuation_of_integral_ratios t) -
      S.X.analytic_at_of_local_condition S.P * (subspace_distance_3 b b' / Module.finrank (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) := Nat.cast_pos.2 S.basis_card_pos
  obtain ⟨low, high⟩ := S.subspace_distance_le_card_witnesses b b'
  have factor : subspace_distance_3 b b' * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P * (subspace_distance_3 b b' / Fintype.card (FiniteRelationWitnesses S.p dep S.P.N)) =
      subspace_distance_3 b b' / Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) *
        (Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P) := by
    field_simp
  rw [S.relation_card_eq_witness_card, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end LocalMatrixApproximation

theorem LocalMatrixApproximation.local_matrix_evaluation_distance (S : LocalMatrixApproximation dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ) {α : Type}
    (b : α → Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)) (x y : BoundedLatticePairs α) :
    Con_101.rel (x.eval fun a => S.subobject_of_weighted_submodule t (b a)) (y.eval fun a => S.subobject_of_weighted_submodule t (b a)) =
      subspace_distance_3 (x.eval b) (y.eval b) * eta_100 (S.one_le_valuation_of_integral_ratios t) := by
  rw [eval_comp_lattice_hom (S.weighted_submodule_subobject_sup t) (S.weighted_subobject_inf t), eval_comp_lattice_hom (S.weighted_submodule_subobject_sup t) (S.weighted_subobject_inf t), Con_101.rel_eq_val_sup_sub, ← S.weighted_submodule_subobject_sup,
    val_eq_ratio_multiplier, val_eq_ratio_multiplier, S.valuation_multiplier_product, S.valuation_multiplier_product, subspace_distance_3, sub_mul]

private theorem AbelianUniformization.eve_100 {Q Q' : LocalMatrixApproximation dep → ℝ → Prop} (h : AbelianUniformization dep Q) (h' : AbelianUniformization dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    AbelianUniformization dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', h_arg_11161, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ h_arg_11161, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩

private theorem LocalMatrixApproximation.neg_mul_error_bound_mono_1 (S : LocalMatrixApproximation dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analytic_at_of_local_condition S.P ≤ C' * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  gcongr
  exacts [S.analytic_parameter_pos.le, S.ok.ε_pos.le]

private theorem local_parameter_submodule_bound (dep : ι → ℕ) (C₀ : ℝ) : AbelianUniformization dep fun S C => ∀ t, S.GeneralPosition_1 t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.Pol_101 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ Con_101.is_term_conditional_prod (S.exists_compact_nonvanishing_control_1 t Z) (S.subobject_of_weighted_submodule t b) ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (uniformization_general_position dep C₀).eve_100 (uniformization_weighted_general_position dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.neg_mul_error_bound_mono_1 le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.neg_mul_error_bound_mono_1 le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.chart_value_bounds z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.weighted_measure_bounds ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩

theorem abs_rel_eval_sub_bound (dep : ι → ℕ) : AbelianUniformization dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : BoundedLatticePairs α),
    (x.box_parametrization_principle fun a => S.Pair (Z a) (b a)) → (y.box_parametrization_principle fun a => S.Pair (Z a) (b a)) →
    |Con_101.rel (x.eval Z) (y.eval Z) - S.X.analytic_at_of_local_condition S.P * (subspace_distance_3 (x.eval b) (y.eval b) /
      Module.finrank (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N))| ≤ C * (matrix_list_prod_bound x + matrix_list_prod_bound y) * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := exists_witt_coefficients_of_support_bound dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((local_parameter_submodule_bound dep C₀).eve_100 (analytic_chart_error_bound dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.neg_mul_error_bound_mono_1 le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.neg_mul_error_bound_mono_1 le)).eve_100 (lie_word_functional_of_graph_condition dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.neg_mul_error_bound_mono_1 le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.neg_mul_error_bound_mono_1 le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.neg_mul_error_bound_mono_1 le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨derivation_minor_term, auxiliary_scale_bounds_1⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have differential_membership_iff := lattice_evaluation_error_bound (f := S.exists_compact_nonvanishing_control_1 t) (b := fun a => S.subobject_of_weighted_submodule t (b a)) (fun Z _ => S.compact_control_inf t Z) (auxiliary_scale_bounds_1 t ht)
    (hx.mono fun a => derivation_minor_term t ht _ _) (hy.mono fun a => derivation_minor_term t ht _ _)
  have finrank_and_independence_of_span := S.elimination_dimension_bound t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := (abs_nonneg _).trans finrank_and_independence_of_span
  have size : (1 : ℝ) ≤ matrix_list_prod_bound x + matrix_list_prod_bound y := by exact_mod_cast (one_le_list_prod_bound x).trans (Nat.le_add_right ..)
  rw [S.local_matrix_evaluation_distance] at differential_membership_iff
  calc _ ≤ _ := abs_sub_le _ (subspace_distance_3 (x.eval b) (y.eval b) * eta_100 (S.one_le_valuation_of_integral_ratios t)) _
    _ ≤ 5 * (matrix_list_prod_bound x + matrix_list_prod_bound y) * (C * S.P.ε * S.X.analytic_at_of_local_condition S.P) + (matrix_list_prod_bound x + matrix_list_prod_bound y) * (C * S.P.ε * S.X.analytic_at_of_local_condition S.P) :=
      add_le_add differential_membership_iff (finrank_and_independence_of_span.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end Ari_102.Pri_101.prime_power_bound_condition
