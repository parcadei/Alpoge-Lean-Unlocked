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
  intro k k' h
  have h1 : k.1 = k'.1 := congrFun h none
  have h2 := congrFun h (some ⟨k.1, ()⟩)
  simp [minor_coordinate_section, h1] at h2
  exact Prod.ext h1 (Option.some.inj h2)

theorem embedding_entry_eq_one (c : ℝ) (k : ρ × A) : (Moc_101.eval_sum_elim_eq_algebra_map_mul (subset_index_embedding ρ A c)).T k (minor_coordinate_section c k) = 1 := by
  classical
  show (if k.1 = k.1 then _ else 0) = 1
  simp only [eq_self, ite_true]
  refine (partial_assignment_value_single (X := fun r => (subset_index_embedding ρ A c r).X) (i := k.1) (x := fun _ => k.2) ?_ ?_).trans
    ?_
  · intro j l hj
    simp [minor_coordinate_section, hj]
  · intro l
    simp [minor_coordinate_section]
  · simp [subset_index_embedding, Moc_101.up, Moc_101.finite_family_of_curried_bounds]

theorem nonzero_entry_index {c : ℝ} {k : ρ × A} {z} (h : (Moc_101.eval_sum_elim_eq_algebra_map_mul (subset_index_embedding ρ A c)).T k z ≠ 0) :
    z = minor_coordinate_section c k := by
  classical
  change (if z none = k.1 then _ else 0) ≠ 0 at h
  split_ifs at h with h0
  · obtain ⟨h1, x, h2, h3⟩ := support_of_nonzero_block_value h
    simp [subset_index_embedding, Moc_101.up, Moc_101.finite_family_of_curried_bounds] at h3
    funext l
    rcases l with _ | ⟨r, ⟨⟩⟩
    · exact h0
    · by_cases hr : r = k.1
      · subst hr
        exact (h2 ()).trans ((congrArg some h3).trans (ite_eq_left rfl).symm)
      · exact (h1 r () hr).trans (ite_eq_right hr).symm
  · exact absurd rfl h

private theorem option_elim_zero {α : Type} (o : Option α) : o.elim 0 (fun _ => (0 : ℝ)) = 0 := by
  cases o <;> rfl

private theorem assemble_marked_family_eta {L O Z K : Type} {X : L → Type} (x : ∀ v, MarkedLabel.pro_100 O Z K X v) :
    MarkedLabel.assemble_indexed_family (x .o) (x .z) (x .t) (fun l => x (.local_valuation_transfer_of_variable_family l)) = x := by
  funext v
  cases v <;> rfl

variable (s c : ℝ) (a : ι → Moc_101 A) (v : Matrix ρ ι ℚ)

def restrict_transfer_family (i : ι) (k : ρ × A) (x : ∀ l, (valuation_transfer_family a).X l) :
    ∀ l, (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).X l :=
  Sum.rec (minor_coordinate_section c k) (Option.rec i x)

theorem homogeneous_test_factorization (i k x) :
    (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).T (restrict_transfer_family s c a v i k x) = (exists_integral_polynomial_simple_root a v).T i () k x := by
  classical
  have hb : ∀ β, β ≠ k →
      (Moc_101.eval_sum_elim_eq_algebra_map_mul (subset_index_embedding ρ A c)).T β (fun l => restrict_transfer_family s c a v i k x (.inl l)) = 0 := fun β hβ => by
    by_contra h
    exact hβ (matrix_parameter_map_injective c (a₁ := k) (nonzero_entry_index h)).symm
  show ∑ β, ∑ α, _ = _
  rw [Finset.sum_eq_single k (fun β _ hβ => by simp [hb β hβ]) (by simp)]
  rw [Finset.sum_eq_single (i, k.2) ?_ (by simp)]
  · erw [embedding_entry_eq_one, mul_one]
    exact congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)
  · rintro ⟨j, ω⟩ _ eva_108
    by_cases hj : i = j
    · subst hj
      have : k.2 ≠ ω := fun e => eva_108 (by rw [e])
      simp [this]
    · have : (Moc_101.eval_sum_elim_eq_algebra_map_mul a).T (j, ω) (fun l => restrict_transfer_family s c a v i k x (.inr l)) = 0 := ite_eq_right hj
      simp [this]

theorem exists_support_parameterization (z) (h : (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).T z ≠ 0) :
    ∃ i k x, z = restrict_transfer_family s c a v i k x := by
  classical
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  have hr := nonzero_entry_index (right_ne_zero_of_mul (left_ne_zero_of_mul hα))
  have ha := right_ne_zero_of_mul hα
  change (if z (.inr none) = α.1 then _ else 0) ≠ 0 at ha
  split_ifs at ha with h0
  · refine ⟨α.1, β, fun p => z (.inr (some p)), funext fun l => ?_⟩
    rcases l with l | _ | p
    · exact congrFun hr l
    · exact h0
    · rfl
  · exact absurd rfl ha

theorem transfer_weight_eq (i k x) : (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).norm_sum_le_homogeneous_card (restrict_transfer_family s c a v i k x) =
    c + ((a i).wei_121 + ∑ l, (valuation_transfer_family a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  simp only [FiniteVariableFamily.norm_sum_le_homogeneous_card]
  erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp [homogeneous_zero_of_linear_tests, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, Moc_101.eval_sum_elim_eq_algebra_map_mul, subset_index_embedding, Moc_101.up, Moc_101.finite_family_of_curried_bounds, restrict_transfer_family]
  erw [Finset.sum_eq_zero fun p _ => option_elim_zero (minor_coordinate_section c k (some p))]
  ring

theorem exponential_card_factor (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) :
    (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).ex F G =
      Real.exp (-(s * Real.log (Fintype.card A)) / G) * (exists_integral_polynomial_simple_root a v).ex F s s G := by
  have hi := labelled_relation_of_reindex (a := ((exists_integral_polynomial_simple_root a v).finite_variable_family_of_weighted_bounds s s).up (-(s * Real.log (Fintype.card A))))
    (b := homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v) (fun x => restrict_transfer_family s c a v (x .o) (x .t) fun l => x (.local_valuation_transfer_of_variable_family l))
    ?_ ?_ ?_ ?_ ?_
  · rw [← le_antisymm (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F hi.1 hG) (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F hi.2 hG), FiniteVariableFamily.ex_up_eq_int_cast]
  · intro v' x₁ x₂ hx
    rcases v' with l | _ | p
    · have : x₁ .t = x₂ .t := hx .t (by
        cases l <;> simp [homogeneous_zero_of_linear_tests, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, Moc_101.eval_sum_elim_eq_algebra_map_mul, subset_index_embedding, Moc_101.up, Moc_101.finite_family_of_curried_bounds, FinitelyIndexedTypes.exists_alg_closed_valuation_extension]
        rfl)
      show minor_coordinate_section c (x₁ .t) l = minor_coordinate_section c (x₂ .t) l
      rw [this]
    · exact hx .o (by simp [homogeneous_zero_of_linear_tests, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, Moc_101.eval_sum_elim_eq_algebra_map_mul, FinitelyIndexedTypes.exists_alg_closed_valuation_extension])
    · exact hx (.local_valuation_transfer_of_variable_family p) rfl
  · intro x₁ x₂ h
    funext v
    rcases v with _ | _ | _ | l
    · exact congrFun h (.inr none)
    · rfl
    · exact matrix_parameter_map_injective c (funext fun l => congrFun h (.inl l))
    · exact congrFun h (.inr (some l))
  · intro x
    exact (homogeneous_test_factorization s c a v _ _ _).symm
  · intro x' hx'
    obtain ⟨i, k, x, rfl⟩ := exists_support_parameterization s c a v x' hx'
    exact ⟨MarkedLabel.assemble_indexed_family i () k x, rfl⟩
  · intro x _
    obtain ⟨i, b, k, y, rfl⟩ : ∃ i b k y, x = MarkedLabel.assemble_indexed_family i b k y := ⟨_, _, _, _, (assemble_marked_family_eta x).symm⟩
    show _ = (homogeneous_zero_of_linear_tests s (subset_index_embedding ρ A c) a v).norm_sum_le_homogeneous_card (restrict_transfer_family s c a v i k y)
    rw [transfer_weight_eq]
    have hu : (((exists_integral_polynomial_simple_root a v).finite_variable_family_of_weighted_bounds s s).up (-(s * Real.log (Fintype.card A)))).norm_sum_le_homogeneous_card
        (MarkedLabel.assemble_indexed_family i b k y) =
          ((exists_integral_polynomial_simple_root a v).finite_variable_family_of_weighted_bounds s s).norm_sum_le_homogeneous_card (MarkedLabel.assemble_indexed_family i b k y) - s * Real.log (Fintype.card A) := by
      simp only [FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.up]
      rw [zero_add, add_zero, ← sub_eq_add_neg]
      rfl
    rw [hu, WeightedIrreducibilityBounds.marked_label_weight, hc]
    ring

@[reducible] def product_valuation_bounds : WeightedIrreducibilityBounds (valuation_transfer_family a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (exists_integral_polynomial_simple_root a v).T (WeightedIrreducibilityBounds.relation_height_data (valuation_transfer_family a) (ρ × A)).T
  w := Sum.elim (exists_integral_polynomial_simple_root a v).w fun _ => 0

theorem based_comparison_family_product_valuation_bounds : (WeightedIrreducibilityBounds.relation_height_data (valuation_transfer_family a) (ρ × A)).BasedComparisonFamily (product_valuation_bounds a v) :=
  WeightedIrreducibilityBounds.BasedComparisonFamily.based_comparison_of_weight_le Sum.inr id (fun _ _ => rfl) fun _ => le_rfl

theorem left_component_eq_simple_root : (product_valuation_bounds a v).fg_adjoin_and_is_transcendence_basis .inl = exists_integral_polynomial_simple_root a v := rfl

def extend_valuation_family (ρ : Type) (a : ι → Moc_101 A) : ι ⊕ ρ → Moc_101 A := Sum.elim a (subset_index_embedding ρ A 0)

open Classical in
def extend_optional_coordinates (o : ι ⊕ ρ × A) (x : ∀ l, (valuation_transfer_family a).X l) : ∀ l, (valuation_transfer_family (extend_valuation_family ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem partial_assignment_component (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    FiniteVariableFamily.partial_assignment_value (X := fun i => (a i).X) i T x =
      FiniteVariableFamily.partial_assignment_value (X := fun j => (extend_valuation_family ρ a j).X) (.inl i) T (extend_optional_coordinates a (.inl i) x) := by
  unfold FiniteVariableFamily.partial_assignment_value
  congr 1
  refine propext
    ⟨fun h j l hj => ?_, fun h j l hj => h (.inl j) l fun e => hj (Sum.inl_injective e)⟩
  rcases j with j | r
  · exact h j l fun e => hj (congrArg _ e)
  · rfl

open Classical in
theorem partial_assignment_embedding (k : ρ × A) (ω : A) (x) :
    FiniteVariableFamily.partial_assignment_value (X := fun j => (extend_valuation_family ρ a j).X) (.inr k.1) ((Moc_101.finite_family_of_curried_bounds A).T ω)
        (extend_optional_coordinates a (.inr k) x) =
      if k.2 = ω ∧ x = (valuation_transfer_family a).blank then 1 else 0 := by
  by_cases hx : x = (valuation_transfer_family a).blank
  · subst hx
    refine (partial_assignment_value_single (x := fun _ => k.2) ?_ ?_).trans ?_
    · rintro (j | r) l hj
      · rfl
      · exact ite_eq_right fun e => hj (by rw [e])
    · intro l
      exact ite_eq_left rfl
    · simp [Moc_101.finite_family_of_curried_bounds]
  · rw [ite_eq_right fun h => hx h.2]
    by_contra h
    exact hx (funext fun ⟨i, l⟩ => (support_of_nonzero_block_value h).1 (.inl i) l Sum.inl_ne_inr)

theorem sum_transfer_weight_eq (o : ι ⊕ ρ × A) (x) :
    ∑ l, (valuation_transfer_family (extend_valuation_family ρ a)).wt l (extend_optional_coordinates a o x l) = ∑ l, (valuation_transfer_family a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  simp [extend_optional_coordinates, extend_valuation_family, subset_index_embedding, Moc_101.up, Moc_101.finite_family_of_curried_bounds, option_elim_zero]
  rfl

theorem augmented_matrix_family_finite [DecidableEq ρ] (h : ℝ) :
    ((product_valuation_bounds a v).finite_variable_family_of_weighted_bounds h s).labelled_configuration_relation ((exists_integral_polynomial_simple_root (extend_valuation_family ρ a) (Matrix.fromCols v 1)).finite_variable_family_of_weighted_bounds h s) := by
  refine transfer_of_fiberwise_map (fun x => MarkedLabel.assemble_indexed_family (Sum.map id Prod.fst (x .o)) () (x .t)
    (extend_optional_coordinates a (x .o) fun l => x (.local_valuation_transfer_of_variable_family l))) ?_ ?_ ?_
  · intro v' x₁ x₂ hx
    rcases v' with _ | _ | _ | ⟨j | r, l⟩
    · exact congrArg _ (hx .o rfl)
    · rfl
    · exact hx .t rfl
    · exact hx (.local_valuation_transfer_of_variable_family ⟨j, l⟩) rfl
    · exact congrArg (fun o => extend_optional_coordinates a o (fun l => x₁ (.local_valuation_transfer_of_variable_family l)) ⟨.inr r, l⟩)
        (hx .o (by simp [FinitelyIndexedTypes.exists_alg_closed_valuation_extension, extend_valuation_family, subset_index_embedding, Moc_101.up, Moc_101.finite_family_of_curried_bounds]))
  · intro x
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = MarkedLabel.assemble_indexed_family o b k y := ⟨_, _, _, _, (assemble_marked_family_eta x).symm⟩
    rcases o with i | k'
    · show v k.1 i * _ = Matrix.fromCols v 1 k.1 (.inl i) * _
      rw [Matrix.fromCols_apply_inl, partial_assignment_component (ρ := ρ)]
      rfl
    · show (WeightedIrreducibilityBounds.relation_height_data (valuation_transfer_family a) (ρ × A)).T k' () k y = (1 : Matrix ρ ρ ℚ) k.1 k'.1 *
          FiniteVariableFamily.partial_assignment_value (X := fun j => (extend_valuation_family ρ a j).X) (.inr k'.1) ((Moc_101.finite_family_of_curried_bounds A).T k.2)
            (extend_optional_coordinates a (.inr k') y)
      rw [Matrix.one_apply, partial_assignment_embedding]
      by_cases h1 : k'.1 = k.1 <;> by_cases h2 : k'.2 = k.2
      · obtain rfl : k' = k := Prod.ext h1 h2
        by_cases hy : y = fun _ => none
        · rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hy⟩, one_mul]
          exact ite_eq_left ⟨rfl, hy⟩
        · rw [ite_eq_left rfl, ite_eq_right fun h => hy h.2, one_mul]
          exact ite_eq_right fun h => hy h.2
      all_goals simp [h1, h2, Prod.ext_iff, eq_comm (a := k.1)]
  · intro x _
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = MarkedLabel.assemble_indexed_family o b k y := ⟨_, _, _, _, (assemble_marked_family_eta x).symm⟩
    apply le_of_eq
    erw [WeightedIrreducibilityBounds.marked_label_weight, WeightedIrreducibilityBounds.marked_label_weight, sum_transfer_weight_eq]
    rcases o with i | k'
    · rfl
    · simp [extend_valuation_family, subset_index_embedding, Moc_101.up, Moc_101.finite_family_of_curried_bounds, MarkedLabel.assemble_indexed_family]

end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
