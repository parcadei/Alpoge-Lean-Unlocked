module

public import P.FinrankAdjoinLeCardOfGaloisLabels_M76971
public import P.WeightedSumOnCountFibre_M13762

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteFamilies_4
open FiniteVariableFamily
open Flat (half_support_integral)
variable (F : Flat) {a b : FiniteVariableFamily}

theorem eval_eq_half_support_integral {V : Type} [Fintype V] [DecidableEq V] (y : V → double_block_equiv) : F.g y = half_support_integral y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun u => hV.elim u, zero_div, ← half_support_integral_const (V := V) 0]
    exact congrArg half_support_integral (Subsingleton.elim ..)
  · exact F.eval_eq_half_support_integral y

theorem linear_forms_eq_of_is_empty (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.is_analytic_over_of_involution_preserving F = a.wei_121 := by
  rw [is_analytic_over_of_involution_preserving, show a.wt = 0 from Subsingleton.elim .., BoundedTensorFunctional.tensor_size_zero _ ha, section_value_1,
    F.number_field_polynomial_of_local_data _ _ fun u => hV.elim u, zero_add]

theorem mul_ne_zero_of_regular (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec x x', _root_.mul_ne_zero hx hx'⟩

theorem degree_mul_of_ne_zero (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).is_analytic_over_of_involution_preserving F = a.is_analytic_over_of_involution_preserving F + b.is_analytic_over_of_involution_preserving F := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x₁, -⟩ := Function.ne_iff.1 hb
  let y : a.V ⊕ b.V → double_block_equiv := Sum.elim a.y b.y
  have h1 := tensor_weight_sum_eq_size F.toMonotoneTensorFunctional y (push_ne_zero ha Sum.inl) (push_ne_zero hb Sum.inr)
    (fun o α => ∑ v with Sum.inl v = o, a.wt v (α v)) fun o β => ∑ v with Sum.inr v = o, b.wt v (β v)
  rw [tensor_functional_push _ _ ha, tensor_functional_push _ _ hb] at h1
  let : ∀ v : a.V ⊕ b.V, Fintype ((a.mul b).X v) := (a.mul b).sum_index_eq
  have h2 : (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size (X := (a.mul b).X) (a.mul b).T (a.mul b).wt =
      (canonical_tensor_functional F.toMonotoneTensorFunctional a.y).weighted_tensor_size a.T a.wt + (canonical_tensor_functional F.toMonotoneTensorFunctional b.y).weighted_tensor_size b.T b.wt := by
    refine Eq.trans (le_antisymm ?_ ?_) h1
    · refine (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size_le_of_pullback (X := (a.mul b).X) (Y := fun _ => (∀ v, a.X v) × ∀ v, b.X v)
        (Sum.rec (fun v x => (Function.update x₀ v x, x₁)) fun v x => (x₀, Function.update x₁ v x))
        (fun z => congrArg₂ (· * ·) (congrArg a.T (funext fun _ => (Function.update_self ..).symm))
          (congrArg b.T (funext fun _ => (Function.update_self ..).symm))) (mul_ne_zero_of_regular ha hb) ?_
      rintro (v | v) x
      · simp only [Sum.inl.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, add_zero]
        exact (congrArg (a.wt v) (Function.update_self ..)).ge
      · simp only [Sum.inr.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, zero_add]
        exact (congrArg (b.wt v) (Function.update_self ..)).ge
    · refine (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size_le_of_pullback (X := fun _ => (∀ v, a.X v) × ∀ v, b.X v) (Y := (a.mul b).X)
        (Sum.rec (fun v x => x.1 v) fun v x => x.2 v) (fun z => by rfl)
        (siegel_product_ne_zero (push_ne_zero ha _) (push_ne_zero hb _)) ?_
      rintro (v | v) x <;> simp [mul, filter_eq']
  change (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size (X := (a.mul b).X) (a.mul b).T (a.mul b).wt + (a.wei_121 + b.wei_121) = _
  rw [h2, is_analytic_over_of_involution_preserving, is_analytic_over_of_involution_preserving]
  ring

open Classical in
@[reducible] def wei_100 {M : Type} [Fintype M] (Y : M → FiniteVariableFamily) : FiniteVariableFamily where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  wei_121 := ∑ m, (Y m).wei_121

theorem product_norm_sum {M : Type} [Fintype M] (Y : M → FiniteVariableFamily) (z : ∀ p, (wei_100 Y).X p) :
    (wei_100 Y).norm_sum_le_homogeneous_card z = ∑ m, (Y m).norm_sum_le_homogeneous_card fun l => z ⟨m, l⟩ := by
  have : (wei_100 Y).norm_sum_le_homogeneous_card z = ∑ p : Σ m, (Y m).V, (Y p.1).wt p.2 (z p) + ∑ m, (Y m).wei_121 := rfl
  rw [this, Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem product_coordinate_ne_zero {M : Type} [Fintype M] {Y : M → FiniteVariableFamily} (h : ∀ m, (Y m).T ≠ 0) : (wei_100 Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem siegel_step_reindex {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → FiniteVariableFamily) :
    (wei_100 Y).SiegelGeneratorStep (wei_100 fun m => Y (e m)) :=
  SiegelGeneratorStep.comparison_of_reindex_on_support (a := wei_100 Y) (b := wei_100 fun m => Y (e m)) (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => by
      rw [product_norm_sum, product_norm_sum]
      exact (e.sum_comp fun m => (Y m).norm_sum_le_homogeneous_card fun l => z ⟨m, l⟩).ge

theorem coordinate_form_sum {M : Type} [Fintype M] [IsEmpty M] (Y : M → FiniteVariableFamily) (h : ∀ m, (Y m).T ≠ 0) :
    (wei_100 Y).is_analytic_over_of_involution_preserving F = ∑ m, (Y m).is_analytic_over_of_involution_preserving F := by
  rw [linear_forms_eq_of_is_empty F (a := wei_100 Y) ⟨fun p => isEmptyElim p.1⟩ (product_coordinate_ne_zero h)]
  simp

theorem weighted_product_linear_forms_mem {M : Type} [Fintype M] (Y : Option M → FiniteVariableFamily) (h : ∀ m, (Y m).T ≠ 0) :
    (wei_100 Y).is_analytic_over_of_involution_preserving F = ((Y none).mul (wei_100 fun m => Y (some m))).is_analytic_over_of_involution_preserving F := by
  refine le_antisymm (SiegelGeneratorStep.linear_forms_le_twice_bound F ?_ (product_coordinate_ne_zero h)) (SiegelGeneratorStep.linear_forms_le_twice_bound F ?_ (mul_ne_zero_of_regular (h _) (product_coordinate_ne_zero fun _ => h _)))
  · refine SiegelGeneratorStep.comparison_of_reindex_on_support (a := wei_100 Y) (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ _ => True) (Sum.rec (fun _ x => x) fun _ x => x)
      (fun z _ => by exact Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((product_norm_sum Y z).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (product_family_value ..).trans (congrArg _ (product_norm_sum ..))).le
  · refine SiegelGeneratorStep.comparison_of_reindex_on_support (b := wei_100 Y)
      (fun p => match p with | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩)
      (fun p => match p with | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl) (fun _ _ => True)
      (fun p => match p with | ⟨none, _⟩ => fun x => x | ⟨some _, _⟩ => fun x => x)
      (fun z _ => Eq.symm (Fintype.prod_option _)) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((product_norm_sum ..).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (product_family_value ..).trans (congrArg _ (product_norm_sum ..))).ge

theorem linear_forms_sum {M : Type} [Fintype M] (Y : M → FiniteVariableFamily) (h : ∀ m, (Y m).T ≠ 0) : (wei_100 Y).is_analytic_over_of_involution_preserving F = ∑ m, (Y m).is_analytic_over_of_involution_preserving F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → FiniteVariableFamily, (∀ m, (Y m).T ≠ 0) → (wei_100 Y).is_analytic_over_of_involution_preserving F = ∑ m, (Y m).is_analytic_over_of_involution_preserving F)
    (fun M' M _ e ih Y h => ?_) (fun Y h => ?_) (fun M _ ih Y h => ?_) M
  · let : Fintype M' := .ofEquiv M e.symm
    rw [← e.sum_comp, ← ih (fun m => Y (e m)) fun m => h _]
    refine le_antisymm (SiegelGeneratorStep.linear_forms_le_twice_bound F (siegel_step_reindex e Y) (product_coordinate_ne_zero h)) ?_
    have := SiegelGeneratorStep.linear_forms_le_twice_bound F (siegel_step_reindex e.symm fun m => Y (e m)) (product_coordinate_ne_zero fun m => h _)
    simpa only [e.apply_symm_apply] using this
  · exact coordinate_form_sum F Y h
  · rw [weighted_product_linear_forms_mem F Y h, degree_mul_of_ne_zero F (h _) (product_coordinate_ne_zero fun _ => h _), ih _ fun _ => h _, Fintype.sum_option]

@[reducible] def pow (a : FiniteVariableFamily) (n : ℕ) : FiniteVariableFamily where
  V := a.V
  X v := Fin n → a.X v
  T := exists_uniform_valuation_bound_of_is_algebraic n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  wei_121 := n * a.wei_121

theorem linear_forms_pow (ha : a.T ≠ 0) (n : ℕ) : (pow a n).is_analytic_over_of_involution_preserving F = n * a.is_analytic_over_of_involution_preserving F := by
  rw [is_analytic_over_of_involution_preserving, is_analytic_over_of_involution_preserving, mul_add, ← BoundedTensorFunctional.weighted_tensor_size_pow _ ha]

theorem norm_pow_eq_sum (a : FiniteVariableFamily) (n : ℕ) (z : ∀ v, (pow a n).X v) : (pow a n).norm_sum_le_homogeneous_card z = ∑ i, a.norm_sum_le_homogeneous_card fun v => z v i := by
  have : (pow a n).norm_sum_le_homogeneous_card z = ∑ v : a.V, ∑ i, a.wt v (z v i) + n * a.wei_121 := rfl
  rw [this, sum_comm]
  simp [norm_sum_le_homogeneous_card, sum_add_distrib]

open Classical in
@[reducible] def scaled_pair_sum (a : FiniteVariableFamily) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) : FiniteVariableFamily :=
  { pow a n with T := fun z => if lie_102 c (z u) = k then exists_uniform_valuation_bound_of_is_algebraic n a.T z else 0 }

theorem linear_forms_le_of_scaled_bounds (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (scaled_pair_sum a u c n k).T ≠ 0 → (scaled_pair_sum a u c n k).is_analytic_over_of_involution_preserving F ≤ n * s) : a.is_analytic_over_of_involution_preserving F ≤ s := by
  classical
  rw [is_analytic_over_of_involution_preserving, ← le_sub_iff_add_le]
  refine BoundedTensorFunctional.weighted_slope_le_of_fiber_bounds _ ha fun n τ hp => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hp
  have hT (z : ∀ v, Fin n → a.X v) (hz : ∀ v, lie_102 (fun a => a) (z v) = τ v) :
      weighted_sum_on_count_fibre (fun _ a => a) a.T n τ z = (scaled_pair_sum a u c n (lie_102 c (z₀ u))).T z :=
    (weighted_sum_on_count_fibre_eq _ _ hz).trans
      (ite_eq_left (embedding_bound_congr c ((hz u).trans (counts_eq_of_weighted_sum_ne_zero hz₀ u).symm))).symm
  have h0 : (scaled_pair_sum a u c n (lie_102 c (z₀ u))).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, hT z₀ (counts_eq_of_weighted_sum_ne_zero hz₀) ▸ hz₀⟩
  have h1 := (canonical_tensor_functional F.toMonotoneTensorFunctional a.y).weight_bound_of_support (n := 1) (T := (scaled_pair_sum a u c n (lie_102 c (z₀ u))).T)
    (wt := (pow a n).wt) (w := weighted_degree_sum a.wt τ) (fun _ x _ => x) (fun v x => lie_102 (fun a => a) x = τ v)
    (fun z hz => by simp [exists_uniform_valuation_bound_of_is_algebraic, hT z hz]) (fun _ => weighted_sum_eq_zero_of_count_ne _ _)
    (fun z hz => by simp [weighted_count_eq_sum a.wt hz]) hp
  have h2 : (canonical_tensor_functional F.toMonotoneTensorFunctional a.y).weighted_tensor_size (scaled_pair_sum a u c n (lie_102 c (z₀ u))).T (pow a n).wt + n * a.wei_121 ≤ n * s := h n _ h0
  rw [Nat.cast_one, one_mul] at h1
  linarith

end Ari_102.FiniteConfigurations.FiniteFamilies_4
