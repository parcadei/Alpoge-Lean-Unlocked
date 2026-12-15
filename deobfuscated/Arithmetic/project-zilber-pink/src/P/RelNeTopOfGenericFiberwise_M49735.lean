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
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F),
      F₀ ≤ F ∧ s.map F.val = t := by
  let E := IntermediateField.adjoin K (Set.range fun p : κ × ι => t p.1 p.2)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨F₀ ⊔ E, inferInstance, Matrix.of fun k i => ⟨t k i, (le_sup_right : E ≤ F₀ ⊔ E)
    (IntermediateField.subset_adjoin K _ ⟨(k, i), rfl⟩)⟩, le_sup_left, rfl⟩

def point_preserves_bounded_nonvanishing (M : int_102.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (b : Module.Basis n K F) (X : M.Sub (ι × n)), SubmoduleDescent b S X

theorem SubmoduleDescent.polynomial_condition_of_descent {M : int_102.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n]
    [DecidableEq n] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)}
    {X : M.Sub (ι × n)} (h : SubmoduleDescent b S X) :
    point_preserves_bounded_nonvanishing M S := ⟨F, n, inferInstance, inferInstance, b, X, h⟩

variable {M : Fin_101.{u} K} [Fintype ι] [Fintype κ]

theorem basis_card_pos {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr b.index_nonempty)

private theorem basis_extension_submodule_comparison {S : Submodule K' (ι → K' ⊗[K] M.W)} {F E : IntermediateField K K'}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {c : Module.Basis m K E} {X : M.Sub (ι × n)} {Y : M.Sub (ι × m)} (hX : SubmoduleDescent b S X)
    (hY : SubmoduleDescent c S Y) : (Fintype.card m : ℝ) * eta_100 X = Fintype.card n * eta_100 Y := by
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis c
  have d := Module.finBasis K ↥(F ⊔ E)
  obtain ⟨Z, int_109, e₁⟩ := hX.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) d
  obtain ⟨Z', hZ', e₂⟩ := hY.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) d
  cases int_109.valuation_extension_unique hZ'
  refine mul_left_cancel₀ (basis_card_pos d).ne' ?_
  linear_combination (-(Fintype.card m : ℝ)) * e₁ + (Fintype.card n : ℝ) * e₂

theorem exists_complete_strict_rank_quotient (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), SubmoduleDescent b S X → eta_100 X = Fintype.card n * r := by
  by_cases hS : point_preserves_bounded_nonvanishing M.toint_102 S
  · obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
    refine ⟨eta_100 X₁ / Fintype.card n₁, fun F n _ _ b X h => ?_⟩
    rw [mul_div_assoc', eq_div_iff (basis_card_pos b₁).ne']
    linear_combination -basis_extension_submodule_comparison h₁ h
  · exact ⟨0, fun F n _ _ b X h => (hS h.polynomial_condition_of_descent).elim⟩

def sum_nat_abs_coeff_le (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (exists_complete_strict_rank_quotient S).choose

theorem SubmoduleDescent.relation_eq_of_same_power_classes {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : SubmoduleDescent b S X) :
    eta_100 X = Fintype.card n * sum_nat_abs_coeff_le S :=
  (exists_complete_strict_rank_quotient S).choose_spec F n b X h

private theorem point_coordinate_bot {M : int_102.{u} K} : point_preserves_bounded_nonvanishing M (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) :=
  (SubmoduleDescent.box_parametrization_bot (M := M) (ι := ι) (Module.finBasis K (⊥ : IntermediateField K K'))).polynomial_condition_of_descent

variable [Algebra.IsAlgebraic K K']

theorem exists_common_number_field_extension {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : point_preserves_bounded_nonvanishing M.toint_102 S) (hT : point_preserves_bounded_nonvanishing M.toint_102 T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (b : Module.Basis n K F) (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      SubmoduleDescent b S X ∧ SubmoduleDescent b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, Y₁, h₂⟩ := hT
  have := Module.Finite.of_basis b₁
  have := Module.Finite.of_basis b₂
  obtain ⟨F, hF, s, hle, hs⟩ := exists_common_field_of_definition t (F₁ ⊔ F₂)
  have d := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans hle)) (fun _ => rfl) d
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans hle)) (fun _ => rfl) d
  exact ⟨F, _, inferInstance, inferInstance, d, X, Y, s, hX, hY, hs⟩

omit [Algebra.IsAlgebraic K K'] in
theorem point_coordinate_scalar_extension {M : int_102.{u} K} (A : M.Sub ι) : point_preserves_bounded_nonvanishing M (eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1) :=
  (SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep (Module.finBasis K (⊥ : IntermediateField K K')) A).polynomial_condition_of_descent

theorem scalar_extension_submodule_axioms (M : Fin_101.{u} K) : SubmoduleFamilyAxioms K' (K' ⊗[K] M.W) fun _ => {S | point_preserves_bounded_nonvanishing M.toint_102 S} where
  bot_mem _ := point_coordinate_bot
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_number_field_extension (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.log_quadratic_bound hY).polynomial_condition_of_descent
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_number_field_extension (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.ana_100 hY).polynomial_condition_of_descent
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, Y, s, hX, -, rfl⟩ := exists_common_number_field_extension (M := M) hA point_coordinate_bot t
    exact (hX.map s).polynomial_condition_of_descent
  mem_comap_of_mem_fixed t _ hB := by
    obtain ⟨F, n, _, _, b, X, Y, s, -, hY, rfl⟩ := exists_common_number_field_extension (M := M) point_coordinate_bot hB t
    exact (hY.exi_108 s).polynomial_condition_of_descent

variable (K') in
def extend_rank_measure (M : Fin_101.{u} K) : int_102.{u} K' :=
  int_102.reindex_bounded_family (K' ⊗[K] M.W) (fun _ => {S | point_preserves_bounded_nonvanishing M.toint_102 S}) (scalar_extension_submodule_axioms M)

theorem coefficient_sum_mono {S T : (extend_rank_measure K' M).Sub ι} (h : S ≤ T) : sum_nat_abs_coeff_le (M := M) S.1 ≤ sum_nat_abs_coeff_le (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_number_field_extension (M := M) S.2 T.2 (0 : Matrix ι ι K')
  have h' := subspace_measure_strict_mono.monotone ((hX.valuation_le_iff_inv_mul_mem_comap hY).mp h)
  rw [hX.relation_eq_of_same_power_classes, hY.relation_eq_of_same_power_classes] at h'
  exact le_of_mul_le_mul_left h' (basis_card_pos b)

theorem scalar_extension_distance_map_bound (t : Matrix κ ι K') (S : (extend_rank_measure K' M).Sub ι) (T : (extend_rank_measure K' M).Sub κ) :
    sum_nat_abs_coeff_le (M := M) (S.map t ⊔ T).1 - sum_nat_abs_coeff_le (M := M) T.1 =
      sum_nat_abs_coeff_le (M := M) S.1 - sum_nat_abs_coeff_le (M := M) (S ⊓ T.exi_108 t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := exists_common_number_field_extension (M := M) S.2 T.2 t
  have e₁ : eta_100 (M := M) (X.map (restrict_scalars_matrix_1 b s) ⊔ Y) =
      Fintype.card n * sum_nat_abs_coeff_le (M := M) (S.map (s.map (algebraMap F K')) ⊔ T).1 :=
    ((hX.map s).ana_100 hY).relation_eq_of_same_power_classes
  have e₄ : eta_100 (M := M) (X ⊓ Y.exi_108 (restrict_scalars_matrix_1 b s)) =
      Fintype.card n * sum_nat_abs_coeff_le (M := M) (S ⊓ T.exi_108 (s.map (algebraMap F K'))).1 :=
    (hX.log_quadratic_bound (hY.exi_108 s)).relation_eq_of_same_power_classes
  have key := congrArg ENNReal.toReal (M.rel_map (restrict_scalars_matrix_1 b s) X Y)
  rw [rel_to_real_eq_sub, rel_to_real_eq_sub] at key
  simp only [Con_101.rel, val_eq_ratio_multiplier,
    inf_eq_right.mpr (le_sup_right : Y ≤ X.map (restrict_scalars_matrix_1 b s) ⊔ Y)] at key
  refine mul_left_cancel₀ (basis_card_pos b).ne' ?_
  linear_combination -e₁ + hY.relation_eq_of_same_power_classes + hX.relation_eq_of_same_power_classes - e₄ + key

theorem scalar_extension_distance_axioms (M : Fin_101.{u} K) : SubobjectDistanceAxioms (extend_rank_measure K' M)
    fun S T => ENNReal.ofReal (sum_nat_abs_coeff_le (M := M) S.1 - sum_nat_abs_coeff_le (M := M) (S ⊓ T).1) where
  ree_100 h := by simp only [inf_eq_left.mpr h, sub_self, ENNReal.ofReal_zero]
  rel_inf_right A B := by simp only [← inf_assoc, inf_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.mpr (hCB.trans hBA), inf_eq_right.mpr hBA, inf_eq_right.mpr hCB]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (coefficient_sum_mono hBA)) (sub_nonneg.mpr (coefficient_sum_mono hCB))]
    congr 1
    ring
  rel_map t A B := by
    simp only [inf_eq_right.mpr (le_sup_right : B ≤ A.map t ⊔ B)]
    rw [scalar_extension_distance_map_bound]

variable (K') in
def restrict_submodule_measure (M : Fin_101.{u} K) : RelativeSubmoduleMeasure.{u} K' :=
  RelativeSubmoduleMeasure.reindex_bounded_family (extend_rank_measure K' M) (fun S T => ENNReal.ofReal (sum_nat_abs_coeff_le (M := M) S.1 - sum_nat_abs_coeff_le (M := M) (S ⊓ T).1))
    (scalar_extension_distance_axioms M)

variable (K') in
def scalar_extension_lattice_hom (M : Fin_101.{u} K) (ι : Type) [Fintype ι] :
    BoundedLatticeHom (M.Sub ι) ((restrict_submodule_measure K' M).toint_102.Sub ι) where
  toFun A := ⟨eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1, point_coordinate_scalar_extension A⟩
  map_sup' A B := Subtype.ext (adic_pushout_sup A B)
  map_inf' A B := Subtype.ext (adic_pushout_inf A B)
  map_top' := Subtype.ext adic_pushout_top
  map_bot' := Subtype.ext adic_pushout_bot

theorem scalar_extension_map (t : Matrix κ ι K) (A : M.Sub ι) :
    scalar_extension_lattice_hom K' M κ (A.map t) = (scalar_extension_lattice_hom K' M ι A).map (t.map (algebraMap K K')) :=
  Subtype.ext (adic_pushout_map t A)

theorem scalar_extension_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    scalar_extension_lattice_hom K' M ι (B.exi_108 t) = (scalar_extension_lattice_hom K' M κ B).exi_108 (t.map (algebraMap K K')) :=
  Subtype.ext (adic_pushout_comap t B)

theorem descent_dimension_distance_bound {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : (restrict_submodule_measure K' M).toint_102.Sub ι} {X : M.Sub (ι × n)} (h : SubmoduleDescent b S.1 X) :
    Fintype.card n * ((restrict_submodule_measure K' M).rel S ⊥).toReal = eta_100 X := by
  have d := Module.finBasis K (⊥ : IntermediateField K K')
  have h0 := (SubmoduleDescent.box_parametrization_bot (M := M.toint_102) (ι := ι) (K' := K') d).relation_eq_of_same_power_classes
  rw [bottom_weight_eq_zero, zero_eq_mul] at h0
  replace h0 := h0.resolve_left (basis_card_pos d).ne'
  change _ * (ENNReal.ofReal (_ - sum_nat_abs_coeff_le (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq, h.relation_eq_of_same_power_classes, ENNReal.toReal_ofReal] <;> erw [h0]
  · ring
  · exact sub_nonneg.mpr (h0.ge.trans (coefficient_sum_mono bot_le))

theorem scalar_extension_rank_map {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((restrict_submodule_measure K' M).rel ((scalar_extension_lattice_hom K' M ι A).map (t.map F.val)) ⊥).toReal =
      eta_100 (M := M) ((Sub.wei_100 fun _ : n => A).map (restrict_scalars_matrix_1 b t)) :=
  descent_dimension_distance_bound ((SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep b A).map t)

theorem scalar_extension_preserves_rank (A : M.Sub ι) : ((restrict_submodule_measure K' M).rel (scalar_extension_lattice_hom K' M ι A) ⊥).toReal = eta_100 A := by
  have b := Module.finBasis K (⊥ : IntermediateField K K')
  have h := descent_dimension_distance_bound (S := scalar_extension_lattice_hom K' M ι A) (SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep b A)
  rw [product_dimension_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (basis_card_pos b).ne' h

theorem exists_scalar_extension_presentation (S : (restrict_submodule_measure K' M).toint_102.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (scalar_extension_lattice_hom K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ : point_preserves_bounded_nonvanishing M.toint_102 S.1 := S.2
  exact ⟨ι × n, inferInstance, X, (basis_expansion_matrix b ι).map (algebraMap F K'), Subtype.ext h.map_frobenius_matrix_equation⟩

theorem rel_ne_top_of_generic_fiberwise (S T : (restrict_submodule_measure K' M).toint_102.Sub ι) : (restrict_submodule_measure K' M).rel S T ≠ ∞ :=
  ENNReal.ofReal_ne_top

end Ari_102.ProjectiveMatrix
