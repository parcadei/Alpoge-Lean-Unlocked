module

public import P.ExistsBoundAfterMatrixMap_M44535

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace Ari_102.ProjectiveMatrix
open int_102 Fin_101
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem exists_common_field_of_definition [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F), F₀ ≤ F ∧ s.map F.val = t := by
  let T : Set K' := Set.range fun p : κ × ι => t p.1 p.2
  have : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have mem : ∀ k i, t k i ∈ F₀ ⊔ IntermediateField.adjoin K T := fun k i =>
    (le_sup_right : _ ≤ F₀ ⊔ _) (IntermediateField.subset_adjoin K T ⟨(k, i), rfl⟩)
  exact ⟨F₀ ⊔ .adjoin K T, inferInstance, Matrix.of fun k i => ⟨t k i, mem k i⟩, le_sup_left, rfl⟩

def point_preserves_bounded_nonvanishing (M : int_102.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
    (X : M.Sub (ι × n)), SubmoduleDescent b S X

theorem SubmoduleDescent.polynomial_condition_of_descent {M : int_102.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : SubmoduleDescent b S X) :
    point_preserves_bounded_nonvanishing M S := ⟨F, n, _, inferInstance, b, X, h⟩

variable {M : Fin_101.{u} K} [Fintype ι] [Fintype κ]

theorem basis_card_pos {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n := by
  have := b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem exists_complete_strict_rank_quotient (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), SubmoduleDescent b S X → eta_100 X = Fintype.card n * r := by
  by_cases hS : point_preserves_bounded_nonvanishing M.toint_102 S
  swap
  · exact ⟨0, fun _ _ _ _ _ _ h => (hS h.polynomial_condition_of_descent).elim⟩
  obtain ⟨F₀, n₀, _, _, b₀, X₀, h₀⟩ := hS
  refine ⟨eta_100 (M := M) X₀ / Fintype.card n₀, fun F n _ _ b X h => ?_⟩
  have : FiniteDimensional K F₀ := .of_basis b₀
  have : FiniteDimensional K F := .of_basis b
  let c := Module.finBasis K (F₀ ⊔ F : IntermediateField K K')
  obtain ⟨Y₀, k₀, e₀⟩ := h₀.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) c
  obtain ⟨Y, k, e⟩ := h.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) c
  cases k₀.valuation_extension_unique k
  have := basis_card_pos b₀
  rw [← mul_div_assoc, eq_div_iff this.ne']
  refine mul_left_cancel₀ (basis_card_pos c).ne' ?_
  linear_combination Fintype.card n * e₀ - Fintype.card n₀ * e

def sum_nat_abs_coeff_le (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (exists_complete_strict_rank_quotient S).choose

theorem SubmoduleDescent.relation_eq_of_same_power_classes {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : SubmoduleDescent b S X) :
    eta_100 X = Fintype.card n * sum_nat_abs_coeff_le S := (exists_complete_strict_rank_quotient S).choose_spec F n b X h

variable [Algebra.IsAlgebraic K K']

theorem exists_common_number_field_extension {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : point_preserves_bounded_nonvanishing M.toint_102 S) (hT : point_preserves_bounded_nonvanishing M.toint_102 T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
      (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      SubmoduleDescent b S X ∧ SubmoduleDescent b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, X₂, h₂⟩ := hT
  have : FiniteDimensional K F₁ := .of_basis b₁
  have : FiniteDimensional K F₂ := .of_basis b₂
  obtain ⟨F, _, s, le, e⟩ := exists_common_field_of_definition t (F₁ ⊔ F₂)
  let c := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans le)) (fun _ => rfl) c
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans le)) (fun _ => rfl) c
  exact ⟨F, _, _, inferInstance, c, X, Y, s, hX, hY, e⟩

omit [Algebra.IsAlgebraic K K'] in
theorem point_coordinate_scalar_extension {M : int_102.{u} K} (A : M.Sub ι) : point_preserves_bounded_nonvanishing M (eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1) :=
  (SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep (Module.finBasis K (⊥ : IntermediateField K K')) A).polynomial_condition_of_descent

theorem scalar_extension_submodule_axioms (M : Fin_101.{u} K) : SubmoduleFamilyAxioms K' (K' ⊗[K] M.W) fun _ => {S | point_preserves_bounded_nonvanishing M.toint_102 S} where
  bot_mem _ _ := (SubmoduleDescent.box_parametrization_bot (Module.finBasis K (⊥ : IntermediateField K K'))).polynomial_condition_of_descent
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_number_field_extension hA hB 0
    exact (hX.log_quadratic_bound hY).polynomial_condition_of_descent
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_number_field_extension hA hB 0
    exact (hX.ana_100 hY).polynomial_condition_of_descent
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, -, s, hX, -, rfl⟩ := exists_common_number_field_extension hA (point_coordinate_scalar_extension ⊥) t
    exact (hX.map s).polynomial_condition_of_descent
  mem_comap_of_mem_fixed t _ hB := by
    obtain ⟨F, n, _, _, b, -, Y, s, -, hY, rfl⟩ := exists_common_number_field_extension (point_coordinate_scalar_extension ⊥) hB t
    exact (hY.exi_108 s).polynomial_condition_of_descent

variable (K') in
def extend_rank_measure (M : Fin_101.{u} K) : int_102.{u} K' := int_102.reindex_bounded_family (K' ⊗[K] M.W) (fun _ => {S | point_preserves_bounded_nonvanishing M.toint_102 S}) (scalar_extension_submodule_axioms M)

theorem coefficient_sum_mono {S T : (extend_rank_measure K' M).Sub ι} (h : S ≤ T) : sum_nat_abs_coeff_le (M := M) S.1 ≤ sum_nat_abs_coeff_le (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_number_field_extension S.2 T.2 0
  have := ratio_multiplier_mono ((hX.valuation_le_iff_inv_mul_mem_comap hY).1 h)
  rw [hX.relation_eq_of_same_power_classes, hY.relation_eq_of_same_power_classes] at this
  exact le_of_mul_le_mul_left this (basis_card_pos b)

theorem scalar_extension_distance_map_bound (t : Matrix κ ι K') (S : (extend_rank_measure K' M).Sub ι) (T : (extend_rank_measure K' M).Sub κ) :
    sum_nat_abs_coeff_le (M := M) (S.map t ⊔ T).1 - sum_nat_abs_coeff_le (M := M) T.1 = sum_nat_abs_coeff_le (M := M) S.1 - sum_nat_abs_coeff_le (M := M) (S ⊓ T.exi_108 t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := exists_common_number_field_extension S.2 T.2 t
  have e := congrArg ENNReal.toReal (M.rel_map (restrict_scalars_matrix_1 b s) X Y)
  rw [relative_rank_eq_sub le_sup_right, ← M.rel_inf_right, relative_rank_eq_sub inf_le_left, ((hX.map s).ana_100 hY).relation_eq_of_same_power_classes,
    (hX.log_quadratic_bound (hY.exi_108 s)).relation_eq_of_same_power_classes, hX.relation_eq_of_same_power_classes, hY.relation_eq_of_same_power_classes, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (basis_card_pos b).ne' e

theorem scalar_extension_distance_axioms (M : Fin_101.{u} K) : SubobjectDistanceAxioms (extend_rank_measure K' M)
    fun S T => ENNReal.ofReal (sum_nat_abs_coeff_le (M := M) S.1 - sum_nat_abs_coeff_le (M := M) (S ⊓ T).1) where
  ree_100 h := by rw [inf_eq_left.2 h, sub_self, ENNReal.ofReal_zero]
  rel_inf_right A B := by rw [← inf_assoc, inf_idem]
  rel_add h h' := by
    rw [inf_eq_right.2 h, inf_eq_right.2 h', inf_eq_right.2 (h.trans h'),
      ← ENNReal.ofReal_add (sub_nonneg.2 (coefficient_sum_mono h')) (sub_nonneg.2 (coefficient_sum_mono h)), sub_add_sub_cancel]
  rel_map t A B := by rw [inf_eq_right.2 le_sup_right, scalar_extension_distance_map_bound]

variable (K') in
def restrict_submodule_measure (M : Fin_101.{u} K) : RelativeSubmoduleMeasure.{u} K' :=
  RelativeSubmoduleMeasure.reindex_bounded_family (extend_rank_measure K' M) (fun S T => ENNReal.ofReal (sum_nat_abs_coeff_le (M := M) S.1 - sum_nat_abs_coeff_le (M := M) (S ⊓ T).1)) (scalar_extension_distance_axioms M)

variable (K') in
def scalar_extension_lattice_hom (M : Fin_101.{u} K) (ι : Type) [Fintype ι] : BoundedLatticeHom (M.Sub ι) ((restrict_submodule_measure K' M).toint_102.Sub ι) where
  toFun A := ⟨eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1, point_coordinate_scalar_extension A⟩
  map_sup' A B := Subtype.ext (adic_pushout_sup A B)
  map_inf' A B := Subtype.ext (adic_pushout_inf A B)
  map_top' := Subtype.ext (adic_pushout_top (M := M.toint_102))
  map_bot' := Subtype.ext (adic_pushout_bot (M := M.toint_102))

theorem scalar_extension_map (t : Matrix κ ι K) (A : M.Sub ι) :
    scalar_extension_lattice_hom K' M κ (A.map t) = (scalar_extension_lattice_hom K' M ι A).map (t.map (algebraMap K K')) := Subtype.ext (adic_pushout_map t A)

theorem scalar_extension_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    scalar_extension_lattice_hom K' M ι (B.exi_108 t) = (scalar_extension_lattice_hom K' M κ B).exi_108 (t.map (algebraMap K K')) := Subtype.ext (adic_pushout_comap t B)

theorem descent_dimension_distance_bound {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : (restrict_submodule_measure K' M).toint_102.Sub ι} {X : M.Sub (ι × n)} (h : SubmoduleDescent b S.1 X) :
    Fintype.card n * ((restrict_submodule_measure K' M).rel S ⊥).toReal = eta_100 X := by
  have h₀ : sum_nat_abs_coeff_le (M := M) (⊥ : (extend_rank_measure K' M).Sub ι).1 = 0 :=
    (mul_eq_zero.1 ((SubmoduleDescent.box_parametrization_bot b).relation_eq_of_same_power_classes.symm.trans bottom_weight_eq_zero)).resolve_left (basis_card_pos b).ne'
  have h₁ : sum_nat_abs_coeff_le (M := M) (⊥ : (extend_rank_measure K' M).Sub ι).1 ≤ sum_nat_abs_coeff_le (M := M) S.1 := coefficient_sum_mono (bot_le (a := S))
  rw [h.relation_eq_of_same_power_classes]
  change _ * (ENNReal.ofReal (sum_nat_abs_coeff_le (M := M) S.1 - sum_nat_abs_coeff_le (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq]
  exact congrArg _ ((ENNReal.toReal_ofReal (sub_nonneg.2 h₁)).trans (by rw [h₀, sub_zero]))

theorem scalar_extension_rank_map {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((restrict_submodule_measure K' M).rel ((scalar_extension_lattice_hom K' M ι A).map (t.map F.val)) ⊥).toReal =
      eta_100 (M := M) ((Sub.wei_100 fun _ : n => A).map (restrict_scalars_matrix_1 b t)) := descent_dimension_distance_bound ((SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep b A).map t)

theorem scalar_extension_preserves_rank (A : M.Sub ι) : ((restrict_submodule_measure K' M).rel (scalar_extension_lattice_hom K' M ι A) ⊥).toReal = eta_100 A := by
  let b := Module.finBasis K (⊥ : IntermediateField K K')
  refine mul_left_cancel₀ (basis_card_pos b).ne' ?_
  rw [descent_dimension_distance_bound (S := scalar_extension_lattice_hom K' M ι A) (SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep b A), product_dimension_eq_sum]
  simp

theorem exists_scalar_extension_presentation (S : (restrict_submodule_measure K' M).toint_102.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (scalar_extension_lattice_hom K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, _, Subtype.ext h.map_frobenius_matrix_equation⟩

theorem rel_ne_top_of_generic_fiberwise (S T : (restrict_submodule_measure K' M).toint_102.Sub ι) : (restrict_submodule_measure K' M).rel S T ≠ ∞ := ENNReal.ofReal_ne_top

end Ari_102.ProjectiveMatrix
