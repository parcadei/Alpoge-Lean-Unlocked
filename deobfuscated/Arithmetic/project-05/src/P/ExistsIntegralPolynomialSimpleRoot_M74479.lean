module

public import P.FieldRangeLeOfRatiosGenerate_M66197
public import P.ExistsBoundAfterMatrixMap_M03255

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def valuation_transfer_family (a : ι → Moc_101 A) : FinitelyIndexedTypes where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  weight_blank _ := rfl

@[reducible] def exists_integral_polynomial_simple_root (a : ι → Moc_101 A) (v : Matrix ρ ι ℚ) : WeightedIrreducibilityBounds (valuation_transfer_family a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * FiniteVariableFamily.partial_assignment_value (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).wei_121

def subset_index_embedding (ρ A : Type) [Fintype A] (c : ℝ) : ρ → Moc_101 A := fun _ => (Moc_101.finite_family_of_curried_bounds A).up c

open Classical in
def minor_coordinate_section (c : ℝ) (k : ρ × A) : ∀ l, (Moc_101.eval_sum_elim_eq_algebra_map_mul (subset_index_embedding ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem matrix_parameter_map_injective (c : ℝ) : Function.Injective (minor_coordinate_section (ρ := ρ) (A := A) c) := by
  classical
  rintro ⟨r, ω⟩ ⟨r', ω'⟩ e
  obtain rfl : r = r' := congrFun e none
  have key : ∀ ω : A, minor_coordinate_section c (r, ω) (some ⟨r, ()⟩) = some ω := fun _ => ite_eq_left rfl
  rw [Option.some_injective _ ((key ω).symm.trans ((congrFun e _).trans (key ω')))]

theorem embedding_entry_eq_one (c : ℝ) (k : ρ × A) : (Moc_101.eval_sum_elim_eq_algebra_map_mul (subset_index_embedding ρ A c)).T k (minor_coordinate_section c k) = 1 := by
  refine (ite_eq_left rfl).trans ((partial_assignment_value_single (X := fun r => (subset_index_embedding ρ A c r).X) (x := fun _ => k.2)
    (fun j _ hj => ite_eq_right hj) fun _ => ite_eq_left rfl).trans (ite_eq_left rfl))

theorem nonzero_entry_index {c : ℝ} {k : ρ × A} {z} (h : (Moc_101.eval_sum_elim_eq_algebra_map_mul (subset_index_embedding ρ A c)).T k z ≠ 0) : z = minor_coordinate_section c k := by
  classical
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨h3, x, hx, h4⟩ := support_of_nonzero_block_value h2
  have h5 : x () = k.2 := (ite_ne_right_iff.1 h4).1
  funext l
  rcases l with _ | ⟨r, l⟩
  · exact h1
  · by_cases hr : r = k.1
    · subst hr
      exact (hx l).trans ((congrArg some h5).trans (ite_eq_left rfl).symm)
    · exact (h3 r l hr).trans (ite_eq_right hr).symm

variable (s c : ℝ) (a : ι → Moc_101 A) (v : Matrix ρ ι ℚ)

def restrict_transfer_family (i : ι) (k : ρ × A) (x : ∀ l, (valuation_transfer_family a).X l) : ∀ l, (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).X l :=
  Sum.rec (minor_coordinate_section c k) (Option.rec i x)

theorem homogeneous_test_factorization (i k x) : (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).T (restrict_transfer_family s c a v i k x) = (exists_integral_polynomial_simple_root a v).T i () k x := by
  classical
  refine (sum_eq_single k (fun β _ hβ => sum_eq_zero fun α _ => ?_) (by simp)).trans ?_
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hβ ?_)) _
    exact (matrix_parameter_map_injective c (nonzero_entry_index h)).symm
  · refine (sum_eq_single (i, k.2) (fun α _ hα => ?_) (by simp)).trans ?_
    · by_cases h1 : k.2 = α.2
      · exact mul_eq_zero_of_right _ (ite_eq_right fun h2 : i = α.1 => hα (Prod.ext h2.symm h1.symm))
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (ite_eq_right h1) _) _
    · exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) (ite_eq_left rfl) (embedding_entry_eq_one c k)).trans (mul_one _))
        (ite_eq_left rfl)

theorem exists_support_parameterization (z) (h : (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).T z ≠ 0) : ∃ i k x, z = restrict_transfer_family s c a v i k x := by
  obtain ⟨β, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := nonzero_entry_index (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  refine ⟨z (.inr none), β, fun p => z (.inr (some p)), funext ?_⟩
  rintro (l | _ | p)
  exacts [congrFun h3 l, rfl, rfl]

theorem transfer_weight_eq (i k x) : (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).norm_sum_le_homogeneous_card (restrict_transfer_family s c a v i k x) =
    c + ((a i).wei_121 + ∑ l, (valuation_transfer_family a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  have h1 : ∑ l, (Moc_101.eval_sum_elim_eq_algebra_map_mul (subset_index_embedding ρ A c)).wt l (minor_coordinate_section c k l) = c := by
    refine (Fintype.sum_option _).trans
      ((congrArg₂ (· + ·) (zero_add c) (sum_eq_zero fun p _ => ?_)).trans (add_zero c))
    change Option.elim (minor_coordinate_section c k (some p)) 0 (fun _ => (0 : ℝ)) = 0
    cases minor_coordinate_section c k (some p) <;> rfl
  have h2 : ∑ l, (Moc_101.eval_sum_elim_eq_algebra_map_mul a).wt l (Option.rec (motive := (Moc_101.eval_sum_elim_eq_algebra_map_mul a).X) i x l) =
      (a i).wei_121 + ∑ l, (valuation_transfer_family a).wt l (x l) := Fintype.sum_option _
  refine (congrArg₂ (· + ·) ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) h1 h2)) rfl).trans ?_
  change _ + (0 + 0 + -(s * Real.log (Fintype.card A))) = _
  ring

theorem exponential_card_factor (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) : (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).ex F G =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * (exists_integral_polynomial_simple_root a v).ex F s s G := by
  let b := ((exists_integral_polynomial_simple_root a v).finite_variable_family_of_weighted_bounds s s).up (-(s * Real.log (Fintype.card A)))
  have key : b.labelled_configuration_relation (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v) ∧ (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).labelled_configuration_relation b := by
    refine labelled_relation_of_reindex (fun x => restrict_transfer_family s c a v (x .o) (x .t) fun l => x (.local_valuation_transfer_of_variable_family l)) ?_ (fun x x' e => ?_)
      (fun x => (homogeneous_test_factorization s c a v _ _ _).symm) (fun z hz => ?_) fun x _ => ?_
    · rintro (l | _ | p) x₁ x₂ e
      · have : x₁ .t = x₂ .t := e .t (by rcases l with _ | p <;> exact (zero_add _).symm)
        exact congrFun (congrArg (minor_coordinate_section c) this) l
      exacts [e .o rfl, e (.local_valuation_transfer_of_variable_family p) rfl]
    · funext l
      rcases l with _ | _ | _ | p
      exacts [congrFun e (.inr none), rfl, matrix_parameter_map_injective c (funext fun l => congrFun e (.inl l)),
        congrFun e (.inr (some p))]
    · obtain ⟨i, k, x, rfl⟩ := exists_support_parameterization s c a v z hz
      exact ⟨MarkedLabel.assemble_indexed_family i () k x, rfl⟩
    · obtain ⟨i, _, k, x, rfl⟩ := MarkedLabel.derivation_embedding_induction x
      refine Eq.trans ?_ (transfer_weight_eq s c a v i k x).symm
      have := (exists_integral_polynomial_simple_root a v).marked_label_weight s s i () k x
      simp only [FiniteVariableFamily.norm_sum_le_homogeneous_card, add_zero] at this
      refine (congrArg₂ (· + ·) this rfl).trans ?_
      change _ + (0 + -(s * Real.log (Fintype.card A))) = _
      rw [hc]
      ring
  exact (le_antisymm (key.2.ex_le_exp_mul F hG) (key.1.ex_le_exp_mul F hG)).trans (FiniteVariableFamily.ex_up_eq_int_cast F _ _)

@[reducible] def product_valuation_bounds : WeightedIrreducibilityBounds (valuation_transfer_family a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (exists_integral_polynomial_simple_root a v).T (WeightedIrreducibilityBounds.relation_height_data (valuation_transfer_family a) (ρ × A)).T
  w := Sum.elim (exists_integral_polynomial_simple_root a v).w fun _ => 0

theorem based_comparison_family_product_valuation_bounds : (WeightedIrreducibilityBounds.relation_height_data (valuation_transfer_family a) (ρ × A)).BasedComparisonFamily (product_valuation_bounds a v) :=
  .based_comparison_of_weight_le .inr id (fun _ _ => rfl) fun _ => le_rfl

theorem left_component_eq_simple_root : (product_valuation_bounds a v).fg_adjoin_and_is_transcendence_basis .inl = exists_integral_polynomial_simple_root a v := rfl

def extend_valuation_family (ρ : Type) (a : ι → Moc_101 A) : ι ⊕ ρ → Moc_101 A := Sum.elim a (subset_index_embedding ρ A 0)

open Classical in
def extend_optional_coordinates (o : ι ⊕ ρ × A) (x : ∀ l, (valuation_transfer_family a).X l) : ∀ l, (valuation_transfer_family (extend_valuation_family ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem partial_assignment_component (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    FiniteVariableFamily.partial_assignment_value (X := fun i => (a i).X) i T x =
      FiniteVariableFamily.partial_assignment_value (X := fun j => (extend_valuation_family ρ a j).X) (.inl i) T (extend_optional_coordinates a (.inl i) x) := by
  by_cases h : (∀ j l, j ≠ i → x ⟨j, l⟩ = none) ∧ ∃ y : ∀ l, (a i).X l, ∀ l, x ⟨i, l⟩ = some (y l)
  · obtain ⟨h1, y, hy⟩ := h
    refine (partial_assignment_value_single h1 hy).trans (partial_assignment_value_single (X := fun j => (extend_valuation_family ρ a j).X) (i := .inl i) (x := y)
      (z := extend_optional_coordinates a (.inl i) x) ?_ hy).symm
    rintro (j | r) l hj
    exacts [h1 j l fun e => hj (congrArg _ e), rfl]
  · refine Eq.trans (b := 0) (not_not.1 fun h' => h ?_) (Eq.symm (not_not.1 fun h' => h ?_))
    · obtain ⟨h1, y, hy, -⟩ := support_of_nonzero_block_value h'
      exact ⟨h1, y, hy⟩
    · obtain ⟨h1, y, hy, -⟩ := support_of_nonzero_block_value h'
      exact ⟨fun j l hj => h1 (.inl j) l fun e => hj (Sum.inl_injective e), y, hy⟩

open Classical in
theorem partial_assignment_embedding (k : ρ × A) (ω : A) (x) :
    FiniteVariableFamily.partial_assignment_value (X := fun j => (extend_valuation_family ρ a j).X) (.inr k.1) ((Moc_101.finite_family_of_curried_bounds A).T ω) (extend_optional_coordinates a (.inr k) x) =
      if k.2 = ω ∧ x = (valuation_transfer_family a).blank then 1 else 0 := by
  by_cases hx : x = (valuation_transfer_family a).blank
  · refine (partial_assignment_value_single (X := fun j => (extend_valuation_family ρ a j).X) (i := .inr k.1) (x := fun _ => k.2) ?_
      fun _ => ite_eq_left rfl).trans (ite_congr (propext (and_iff_left hx).symm) (fun _ => rfl) fun _ => rfl)
    rintro (j | r) l hj
    exacts [congrFun hx ⟨j, l⟩, ite_eq_right fun e => hj (congrArg _ e)]
  · refine Eq.trans (not_not.1 fun h' => hx (funext fun p => ?_)) (ite_eq_right fun e => hx e.2).symm
    exact (support_of_nonzero_block_value h').1 (.inl p.1) p.2 Sum.inl_ne_inr

theorem sum_transfer_weight_eq (o : ι ⊕ ρ × A) (x) :
    ∑ l, (valuation_transfer_family (extend_valuation_family ρ a)).wt l (extend_optional_coordinates a o x l) = ∑ l, (valuation_transfer_family a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  refine add_eq_left.2 (sum_eq_zero fun r _ => sum_eq_zero fun l _ => ?_)
  change Option.elim (extend_optional_coordinates a o x ⟨.inr r, l⟩) 0 (fun _ => (0 : ℝ)) = 0
  cases extend_optional_coordinates a o x ⟨.inr r, l⟩ <;> rfl

theorem augmented_matrix_family_finite [DecidableEq ρ] (h : ℝ) :
    ((product_valuation_bounds a v).finite_variable_family_of_weighted_bounds h s).labelled_configuration_relation ((exists_integral_polynomial_simple_root (extend_valuation_family ρ a) (Matrix.fromCols v 1)).finite_variable_family_of_weighted_bounds h s) := by
  classical
  refine transfer_of_fiberwise_map (fun x => MarkedLabel.assemble_indexed_family (Sum.map id Prod.fst (x .o)) () (x .t) (extend_optional_coordinates a (x .o) fun l => x (.local_valuation_transfer_of_variable_family l)))
    ?_ (fun x => ?_) fun x _ => ?_
  · rintro (_ | _ | _ | ⟨i | r, l⟩) x₁ x₂ e
    exacts [congrArg (Sum.map id Prod.fst) (e .o rfl), rfl, e .t rfl, e (.local_valuation_transfer_of_variable_family ⟨i, l⟩) rfl,
      congrArg (fun o => extend_optional_coordinates a o (fun l => x₁ (.local_valuation_transfer_of_variable_family l)) ⟨.inr r, l⟩) (e .o rfl)]
  · obtain ⟨o, _, k, x, rfl⟩ := MarkedLabel.derivation_embedding_induction x
    rcases o with i | k'
    · exact congrArg (v k.1 i * ·) (partial_assignment_component a i _ x)
    · refine Eq.trans ?_ (congrArg ((1 : Matrix ρ ρ ℚ) k.1 k'.1 * ·) (partial_assignment_embedding a k' k.2 x).symm)
      change (WeightedIrreducibilityBounds.relation_height_data (valuation_transfer_family a) (ρ × A)).T k' () k x = _
      simp only [Matrix.one_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, eq_comm (a := k.1), and_assoc, ite_and]
  · obtain ⟨o, _, k, x, rfl⟩ := MarkedLabel.derivation_embedding_induction x
    refine (WeightedIrreducibilityBounds.marked_label_weight _ _ _ _ _ _ _).trans_le (le_of_le_of_eq ?_ (WeightedIrreducibilityBounds.marked_label_weight _ _ _ _ _ _ _).symm)
    refine add_le_add ?_ (sum_transfer_weight_eq a o x).ge
    rcases o with i | k'
    exacts [le_rfl, (add_zero (0 : ℝ)).ge]

end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
