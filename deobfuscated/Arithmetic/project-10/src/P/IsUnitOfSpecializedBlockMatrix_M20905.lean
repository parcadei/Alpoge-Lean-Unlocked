module

public import P.NonemptyMonotoneSubspacePair_M65924
public import P.FlatConditionTranspose_M10269
public import P.IdentityMatrixConstructionsEq_M58584
public import P.RelSupAddRelInf_M21322
public import P.BasePowMono_M19577

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixSums
open int_102 int_102.Sub

section lattice
variable (M : RelativeSubmoduleMeasure.{0} ℚ) {σ : Type} [Fintype σ] (K : M.toint_102.Sub σ)

def prime_submodule_distance (X : M.toint_102.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.toint_102.Sub σ}

theorem prime_submodule_distance_monotone (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : prime_submodule_distance M K X ≤ prime_submodule_distance M K Y :=
  ENNReal.toReal_mono hY (M.rel_monotone_left h K)

theorem prime_submodule_distance_lattice_identity (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    prime_submodule_distance M K (X ⊓ Y) = prime_submodule_distance M K X + prime_submodule_distance M K Y - prime_submodule_distance M K (X ⊔ Y) := by
  have fin {Z : M.toint_102.Sub σ} (h : Z ≤ T) : M.rel Z K ≠ ∞ := ne_top_of_le_ne_top hT (M.rel_monotone_left h K)
  have h := congrArg ENNReal.toReal (M.rel_sup_add_rel_inf hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (fin hX') (fin hY'),
    ENNReal.toReal_add (fin (sup_le hX' hY')) (fin (inf_le_left.trans hX'))] at h
  simp only [prime_submodule_distance]
  linarith

theorem prime_submodule_distance_inf_le {a b c d : M.toint_102.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    prime_submodule_distance M K (a ⊓ c) + prime_submodule_distance M K (b ⊓ d) - prime_submodule_distance M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤ prime_submodule_distance M K (a ⊓ d) := by
  have fin {Z : M.toint_102.Sub σ} (h : Z ≤ a ⊔ b) : M.rel Z K ≠ ∞ :=
    ne_top_of_le_ne_top hT (M.rel_monotone_left (h.trans le_sup_left) K)
  have sym_101 := prime_submodule_distance_lattice_identity (fin le_rfl) (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans le_sup_left)
    (inf_le_left.trans le_sup_right)
  have meet : prime_submodule_distance M K ((a ⊓ c) ⊓ (b ⊓ d)) ≤ prime_submodule_distance M K (a ⊓ d) :=
    prime_submodule_distance_monotone (inf_le_inf inf_le_left inf_le_right) (fin (inf_le_left.trans le_sup_left))
  have join : prime_submodule_distance M K ((a ⊓ c) ⊔ (b ⊓ d)) ≤ prime_submodule_distance M K ((a ⊔ b) ⊓ (c ⊔ d)) :=
    prime_submodule_distance_monotone (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
      (fin inf_le_left)
  linarith
end lattice

section exists_independent_test_columns
variable {M : int_102.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem column_image_le_matrix_image (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : homogeneous_gradient_estimate (fun m => q m i) (U i) ≤ exists_independent_test_columns q U :=
  le_sup (f := fun i => homogeneous_gradient_estimate (fun m => q m i) (U i)) (mem_univ i)

theorem gradient_le_pow (v : σ → ℚ) (U : M.Sub Unit) : homogeneous_gradient_estimate v U ≤ pow σ U := by
  simpa only [pow_unit_1, homogeneous_gradient_estimate] using map_pow_le_pow_1 (Matrix.of fun i (_ : Unit) => v i) U

theorem identity_minor_eq_power [DecidableEq σ] (K : M.Sub Unit) : exists_complementary_rank_minor (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [weighted_pow_eq_aeval, exists_complementary_rank_minor]
  congr 1
  funext k
  congr 1
  funext _ m
  simp [complexity_select_option, Matrix.one_apply, eq_comm]

theorem identity_matrix_constructions_eq [DecidableEq σ] (U : M.Sub Unit) : exists_independent_test_columns (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U :=
  (MatrixFamily.identity_matrix_constructions_eq _).trans (identity_minor_eq_power U)
end exists_independent_test_columns

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : FilteredMatrixGauge C R} (ρ : MonotoneSubspacePair r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def is_unit_of_specialized_block_matrix (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := exists_independent_test_columns v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem map_coefficient_matrix_le_1 (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ is_unit_of_specialized_block_matrix ρ k a v := le_sup_right

theorem gradient_estimate_le_matrix_bound (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) : homogeneous_gradient_estimate (fun m => v m i) (ρ.U (a i)) ≤ is_unit_of_specialized_block_matrix ρ k a v :=
  (column_image_le_matrix_image v (ρ.U ∘ a) i).trans le_sup_left

theorem witt_lift_of_coordinate_congruence {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, homogeneous_gradient_estimate (fun m => v m i) (ρ.U (a i)) ≤ T) : is_unit_of_specialized_block_matrix ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem bounded_correspondence_span (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (is_unit_of_specialized_block_matrix ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have h := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at h
  rw [is_unit_of_specialized_block_matrix, ρ.M.rel_sup_right_1, ← identity_minor_eq_power]
  exact h

theorem block_relative_measure_ne_top (a : ι → C) (v : Matrix σ ι ℚ) : ρ.M.rel (is_unit_of_specialized_block_matrix ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [bounded_correspondence_span]
  exact ENNReal.coe_ne_top

theorem specialized_block_action_eq (a : ι → C) (v : Matrix σ ι ℚ) :
    prime_submodule_distance ρ.M.toRelativeSubmoduleMeasure (pow σ (ρ.K k)) (is_unit_of_specialized_block_matrix ρ k a v) = r.N (fun _ : σ => k) a v :=
  congrArg ENNReal.toReal (bounded_correspondence_span ρ k a v)

theorem block_specialization_sup (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    is_unit_of_specialized_block_matrix ρ k (Sum.elim a a') (Matrix.fromCols v v') = is_unit_of_specialized_block_matrix ρ k a v ⊔ is_unit_of_specialized_block_matrix ρ k a' v' := by
  rw [is_unit_of_specialized_block_matrix, Sum.comp_elim, MatrixFamily.test_columns_append_eq_sup, sup_sup_distrib_right]
  rfl

theorem block_rank_inclusion_exclusion (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    prime_submodule_distance ρ.M.toRelativeSubmoduleMeasure (pow σ (ρ.K k)) (is_unit_of_specialized_block_matrix ρ k a v ⊓ is_unit_of_specialized_block_matrix ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := block_relative_measure_ne_top ρ k (Sum.elim a a') (Matrix.fromCols v v')
  rw [block_specialization_sup] at hT
  rw [prime_submodule_distance_lattice_identity hT (map_coefficient_matrix_le_1 ..) (map_coefficient_matrix_le_1 ..) le_sup_left le_sup_right, ← block_specialization_sup, specialized_block_action_eq, specialized_block_action_eq,
    specialized_block_action_eq]

theorem identity_block_eq_power [DecidableEq σ] (c : C) : is_unit_of_specialized_block_matrix ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  rw [sup_pow_eq_sup, ← identity_matrix_constructions_eq (ρ.U c)]
  rfl
end span

theorem constant_family_norm_eq_card_mul {C R : Type} [Preorder C] [Preorder R] (r : FilteredMatrixGauge C R) (k : R) (c : C) (σ : Type) [Fintype σ]
    [DecidableEq σ] : (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.tendsto_of_flat_valuation_transfer k c := by
  obtain ⟨ρ⟩ := r.nonempty_monotone_subspace_pair
  have h (τ : Type) [Fintype τ] [DecidableEq τ] : (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    rw [← specialized_block_action_eq ρ, identity_block_eq_power, prime_submodule_distance, ρ.M.relative_measure_pow_1, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [FilteredMatrixGauge.tendsto_of_flat_valuation_transfer, h σ, h Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section exists_pos_of_local_eval_bounds
variable {C C' R : Type} {r : FinitelyGeneratedRelAlgClosedBase (C × C') R} (ρ : MonotoneSubspacePair r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ] [Fintype σ']

def exists_pos_of_local_eval_bounds (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) : ρ.Sub (σ × σ') :=
  is_unit_of_specialized_block_matrix ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem product_power_le_eval_bound (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ exists_pos_of_local_eval_bounds ρ k a v a' v' := le_sup_right

theorem gradient_le_local_bound (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) (i : ι) (j : ι') :
    homogeneous_gradient_estimate (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ exists_pos_of_local_eval_bounds ρ k a v a' v' :=
  gradient_estimate_le_matrix_bound ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem local_evaluation_from_columns (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ) (a' : ι' → Tag C')
    (v' : Matrix σ' ι' ℚ) :
    exists_pos_of_local_eval_bounds ρ k a v a' v' ⊔ exists_pos_of_local_eval_bounds ρ k b w a' v' = exists_pos_of_local_eval_bounds ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  refine le_antisymm (sup_le (witt_lift_of_coordinate_congruence ρ k (map_coefficient_matrix_le_1 ..) fun i => ?_) (witt_lift_of_coordinate_congruence ρ k (map_coefficient_matrix_le_1 ..) fun i => ?_))
    (witt_lift_of_coordinate_congruence ρ k (le_sup_of_le_left (map_coefficient_matrix_le_1 ..)) ?_)
  · exact gradient_le_local_bound ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact gradient_le_local_bound ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  · rintro ⟨i | i, j⟩
    · exact le_sup_of_le_left (gradient_le_local_bound ρ k a v a' v' i j)
    · exact le_sup_of_le_right (gradient_le_local_bound ρ k b w a' v' i j)

theorem local_eval_sup_eq_from_cols (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C') (v' : Matrix σ' ι' ℚ)
    (w' : Matrix σ' κ' ℚ) :
    exists_pos_of_local_eval_bounds ρ k a v a' v' ⊔ exists_pos_of_local_eval_bounds ρ k a v b' w' = exists_pos_of_local_eval_bounds ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  refine le_antisymm (sup_le (witt_lift_of_coordinate_congruence ρ k (map_coefficient_matrix_le_1 ..) fun i => ?_) (witt_lift_of_coordinate_congruence ρ k (map_coefficient_matrix_le_1 ..) fun i => ?_))
    (witt_lift_of_coordinate_congruence ρ k (le_sup_of_le_left (map_coefficient_matrix_le_1 ..)) ?_)
  · exact gradient_le_local_bound ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact gradient_le_local_bound ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  · rintro ⟨i, j | j⟩
    · exact le_sup_of_le_left (gradient_le_local_bound ρ k a v a' v' i j)
    · exact le_sup_of_le_right (gradient_le_local_bound ρ k a v b' w' i j)
end exists_pos_of_local_eval_bounds

theorem rational_matrix_norm_bound {C R : Type} (r : FinitelyGeneratedRelAlgClosedBase C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.regular_function_pair_condition c c₀) {ι σ : Type}
    [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v + r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.nonempty_monotone_subspace_pair
  have high : is_unit_of_specialized_block_matrix ρ k (fun i => ⟨a i, 0⟩) v ≤ is_unit_of_specialized_block_matrix ρ k (fun i => ⟨a i, c⟩) v :=
    witt_lift_of_coordinate_congruence ρ k (map_coefficient_matrix_le_1 ..) fun i =>
      (gradient_estimate_mono _ (ρ.representation_identity (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (gradient_estimate_le_matrix_bound ρ k (fun i => ⟨a i, c⟩) v i)
  have plain : is_unit_of_specialized_block_matrix ρ k (fun i => ⟨a i, 0⟩) v ≤ is_unit_of_specialized_block_matrix ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine witt_lift_of_coordinate_congruence ρ k (map_coefficient_matrix_le_1 ..) fun i => (gradient_le_pow ..).trans ?_
    rw [identity_block_eq_power]
    simpa [MonotoneSubspacePair.low] using span_insert_one_pow_mono (ι := σ) (ρ.regular_upper_le_sup (hc (a i)) 0 fun _ : Unit => k)
  have meet := prime_submodule_distance_monotone (le_inf high plain)
    (ne_top_of_le_ne_top (block_relative_measure_ne_top ρ k _ v) (ρ.M.rel_monotone_left inf_le_left _))
  rw [block_rank_inclusion_exclusion, specialized_block_action_eq] at meet
  linarith

end Ari_102.FiniteConfigurations.FiniteMatrixSums
