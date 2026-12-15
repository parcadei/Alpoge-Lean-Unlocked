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
  · obtain rfl : y = fun _ => 0 := funext hV.elim
    rw [half_support_integral_const, MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun u => hV.elim u, zero_div]
  · exact F.eval_eq_half_support_integral y

theorem linear_forms_eq_of_is_empty (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.is_analytic_over_of_involution_preserving F = a.wei_121 := by
  have hw : a.wt = 0 := funext hV.elim
  rw [is_analytic_over_of_involution_preserving, hw, BoundedTensorFunctional.tensor_size_zero _ ha]
  simp [canonical_tensor_functional, F.number_field_polynomial_of_local_data _ _ fun u => hV.elim u]

theorem mul_ne_zero_of_regular (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec (motive := (a.mul b).X) x x', _root_.mul_ne_zero hx hx'⟩

theorem degree_mul_of_ne_zero (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).is_analytic_over_of_involution_preserving F = a.is_analytic_over_of_involution_preserving F + b.is_analytic_over_of_involution_preserving F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  have e := le_antisymm
    (BoundedTensorFunctional.weighted_tensor_size_le_of_pullback (canonical_tensor_functional F.toMonotoneTensorFunctional (a.mul b).y) (T := exists_bounded_integer_kernel_generators (push Sum.inl a.T) (push Sum.inr b.T))
      (Sum.rec (motive := fun v => (a.mul b).X v → _) (fun v z => (Function.update x v z, x'))
        fun v z => (x, Function.update x' v z))
      (fun z => by
        simp only [exists_bounded_integer_kernel_generators, push, FiniteVariableFamily.mul]
        congr 1 <;> congr 1 <;> funext v
        exacts [(Function.update_self (β := a.X) v (z (.inl v)) x).symm,
          (Function.update_self (β := b.X) v (z (.inr v)) x').symm])
      (mul_ne_zero_of_regular ha hb) (ws := (a.mul b).wt) fun v z => by
        cases v with
        | inl v => simpa [FiniteVariableFamily.mul, filter_eq'] using
            (congrArg (a.wt v) (Function.update_self v z x)).ge
        | inr v => simpa [FiniteVariableFamily.mul, filter_eq'] using
            (congrArg (b.wt v) (Function.update_self v z x')).ge)
    (BoundedTensorFunctional.weighted_tensor_size_le_of_pullback (canonical_tensor_functional F.toMonotoneTensorFunctional (a.mul b).y) (T := (a.mul b).T)
      (Sum.rec (motive := fun v => _ → (a.mul b).X v) (fun v p => p.1 v) fun v p => p.2 v)
      (fun _ => rfl) (Function.ne_iff.2 ⟨fun _ => (x, x'), _root_.mul_ne_zero hx hx'⟩)
      (ws := fun (v : a.V ⊕ b.V) p => (∑ u with Sum.inl u = v, a.wt u (p.1 u)) +
        ∑ u with Sum.inr u = v, b.wt u (p.2 u))
      fun v z => by cases v <;> simp [FiniteVariableFamily.mul, filter_eq'])
  have k := tensor_weight_sum_eq_size F.toMonotoneTensorFunctional (a.mul b).y (S := push Sum.inl a.T)
    (T := push Sum.inr b.T) (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x, hx⟩)
    (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x', hx'⟩)
    (fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inl u = v, a.wt u (q u))
    fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inr u = v, b.wt u (q u)
  beta_reduce at k
  have := (e.trans k).trans (congrArg₂ (· + ·) (tensor_functional_push F.toMonotoneTensorFunctional Sum.inl ha (a.mul b).y a.wt)
    (tensor_functional_push F.toMonotoneTensorFunctional Sum.inr hb (a.mul b).y b.wt))
  change _ = (canonical_tensor_functional F.toMonotoneTensorFunctional a.y).weighted_tensor_size a.T a.wt + (canonical_tensor_functional F.toMonotoneTensorFunctional b.y).weighted_tensor_size b.T b.wt at this
  have h0 : (a.mul b).wei_121 = a.wei_121 + b.wei_121 := rfl
  rw [is_analytic_over_of_involution_preserving, is_analytic_over_of_involution_preserving, is_analytic_over_of_involution_preserving]
  linarith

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
  simp [norm_sum_le_homogeneous_card, Fintype.sum_sigma, sum_add_distrib]

theorem product_coordinate_ne_zero {M : Type} [Fintype M] {Y : M → FiniteVariableFamily} (h : ∀ m, (Y m).T ≠ 0) :
    (wei_100 Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem siegel_step_reindex {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → FiniteVariableFamily) :
    (wei_100 Y).SiegelGeneratorStep (wei_100 fun m => Y (e m)) := by
  refine SiegelGeneratorStep.comparison_of_reindex_on_support (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
    (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => ?_
  rw [product_norm_sum, product_norm_sum]
  exact (e.sum_comp fun m => (Y m).norm_sum_le_homogeneous_card fun l => z ⟨m, l⟩).ge

private def option_fiber_reindex {M : Type} [Fintype M] (Y : Option M → FiniteVariableFamily) :
    (wei_100 Y).V → ((Y none).mul (wei_100 fun m => Y (some m))).V
  | ⟨none, l⟩ => .inl l
  | ⟨some m, l⟩ => .inr ⟨m, l⟩

private def weighted_product_coordinate_map {M : Type} [Fintype M] (Y : Option M → FiniteVariableFamily) :
    ∀ p, ((Y none).mul (wei_100 fun m => Y (some m))).X (option_fiber_reindex Y p) → (wei_100 Y).X p
  | ⟨none, _⟩, x => x
  | ⟨some _, _⟩, x => x

theorem weighted_product_linear_forms_mem {M : Type} [Fintype M] (Y : Option M → FiniteVariableFamily) (h : ∀ m, (Y m).T ≠ 0) :
    (wei_100 Y).is_analytic_over_of_involution_preserving F = ((Y none).mul (wei_100 fun m => Y (some m))).is_analytic_over_of_involution_preserving F := by
  refine le_antisymm (SiegelGeneratorStep.linear_forms_le_twice_bound F ?_ (product_coordinate_ne_zero h))
    (SiegelGeneratorStep.linear_forms_le_twice_bound F ?_ (mul_ne_zero_of_regular (h none) (product_coordinate_ne_zero fun m => h (some m))))
  · refine SiegelGeneratorStep.comparison_of_reindex_on_support (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (fun v => by cases v <;> rfl) (fun _ _ => True)
      (Sum.rec (motive := fun v => (wei_100 Y).X (Sum.elim (fun l => ⟨none, l⟩)
        (fun p => ⟨some p.1, p.2⟩) v) → ((Y none).mul (wei_100 fun m => Y (some m))).X v)
        (fun _ => id) fun _ => id)
      (fun z _ => Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => by
      rw [product_family_value, product_norm_sum, Fintype.sum_option]
      exact add_le_add le_rfl (product_norm_sum (fun m => Y (some m)) fun p => z ⟨some p.1, p.2⟩).ge
  · refine SiegelGeneratorStep.comparison_of_reindex_on_support (option_fiber_reindex Y) (fun p => by rcases p with ⟨_ | m, l⟩ <;> rfl)
      (fun _ _ => True) (weighted_product_coordinate_map Y) (fun z _ => (Fintype.prod_option fun o =>
        (Y o).T fun l => weighted_product_coordinate_map Y ⟨o, l⟩ (z (option_fiber_reindex Y ⟨o, l⟩))).symm)
      (fun _ _ _ => trivial) fun z _ => by
      rw [product_family_value, product_norm_sum Y, Fintype.sum_option]
      exact add_le_add le_rfl (product_norm_sum _ _).le

theorem linear_forms_sum {M : Type} [Fintype M] (Y : M → FiniteVariableFamily) (h : ∀ m, (Y m).T ≠ 0) :
    (wei_100 Y).is_analytic_over_of_involution_preserving F = ∑ m, (Y m).is_analytic_over_of_involution_preserving F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → FiniteVariableFamily, (∀ m, (Y m).T ≠ 0) → (wei_100 Y).is_analytic_over_of_involution_preserving F = ∑ m, (Y m).is_analytic_over_of_involution_preserving F)
    ?_ ?_ ?_ M
  · intro α β _ e ih Y h
    let : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := SiegelGeneratorStep.linear_forms_le_twice_bound F (siegel_step_reindex e Y) (product_coordinate_ne_zero h)
    have h2 := SiegelGeneratorStep.linear_forms_le_twice_bound F (siegel_step_reindex e.symm fun m => Y (e m)) (product_coordinate_ne_zero fun _ => h _)
    simp only [Equiv.apply_symm_apply] at h2
    rw [le_antisymm h1 h2, ih _ fun _ => h _]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro Y h
    rw [linear_forms_eq_of_is_empty (a := wei_100 Y) F ⟨fun p => p.1.elim⟩ (product_coordinate_ne_zero h)]
    simp
  · intro α _ ih Y h
    rw [weighted_product_linear_forms_mem F Y h, degree_mul_of_ne_zero F (h none) (product_coordinate_ne_zero fun _ => h _), ih _ fun _ => h _,
      Fintype.sum_option]

@[reducible] def pow (a : FiniteVariableFamily) (n : ℕ) : FiniteVariableFamily where
  V := a.V
  X v := Fin n → a.X v
  T := exists_uniform_valuation_bound_of_is_algebraic n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  wei_121 := n * a.wei_121

theorem linear_forms_pow (ha : a.T ≠ 0) (n : ℕ) : (pow a n).is_analytic_over_of_involution_preserving F = n * a.is_analytic_over_of_involution_preserving F := by
  simp only [is_analytic_over_of_involution_preserving, pow, BoundedTensorFunctional.weighted_tensor_size_pow _ ha]
  ring

theorem norm_pow_eq_sum (a : FiniteVariableFamily) (n : ℕ) (z : ∀ v, (pow a n).X v) :
    (pow a n).norm_sum_le_homogeneous_card z = ∑ i, a.norm_sum_le_homogeneous_card fun v => z v i := by
  simp only [norm_sum_le_homogeneous_card, pow, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]

open Classical in
@[reducible] def scaled_pair_sum (a : FiniteVariableFamily) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) :
    FiniteVariableFamily :=
  { pow a n with T := fun z => if lie_102 c (z u) = k then exists_uniform_valuation_bound_of_is_algebraic n a.T z else 0 }

theorem linear_forms_le_of_scaled_bounds (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (scaled_pair_sum a u c n k).T ≠ 0 → (scaled_pair_sum a u c n k).is_analytic_over_of_involution_preserving F ≤ n * s) : a.is_analytic_over_of_involution_preserving F ≤ s := by
  rw [is_analytic_over_of_involution_preserving, ← le_sub_iff_add_le]
  refine BoundedTensorFunctional.weighted_slope_le_of_fiber_bounds _ ha fun n τ hP => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hP
  have hτ := counts_eq_of_weighted_sum_ne_zero hz₀
  have hk : ∀ z : ∀ v, Fin n → a.X v, (∀ v, lie_102 (fun x => x) (z v) = τ v) →
      lie_102 c (z u) = lie_102 c (z₀ u) :=
    fun z hz => embedding_bound_congr c ((hz u).trans (hτ u).symm)
  generalize lie_102 c (z₀ u) = k at hk
  have key := BoundedTensorFunctional.weight_bound_of_support (canonical_tensor_functional F.toMonotoneTensorFunctional a.y) (T := (scaled_pair_sum a u c n k).T) (n := 1)
    (wt := (scaled_pair_sum a u c n k).wt) (w := weighted_degree_sum a.wt τ) (fun _ x _ => x)
    (fun v x => lie_102 (fun x => x) x = τ v)
    (fun z hz => (weighted_sum_on_count_fibre_eq _ _ hz).trans ((ite_eq_left (hk z hz)).symm.trans
      (Fin.prod_univ_one fun _ => (scaled_pair_sum a u c n k).T z).symm))
    (fun _ => weighted_sum_eq_zero_of_count_ne _ _) (fun z hz => by rw [weighted_count_eq_sum a.wt hz]; simp) hP
  have hL : (scaled_pair_sum a u c n k).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, by simpa [scaled_pair_sum, hk z₀ hτ, weighted_sum_on_count_fibre_eq _ _ hτ] using hz₀⟩
  have h0 : (scaled_pair_sum a u c n k).is_analytic_over_of_involution_preserving F = (canonical_tensor_functional F.toMonotoneTensorFunctional a.y).weighted_tensor_size (scaled_pair_sum a u c n k).T (scaled_pair_sum a u c n k).wt +
    n * a.wei_121 := rfl
  rw [Nat.cast_one, one_mul] at key
  change (canonical_tensor_functional F.toMonotoneTensorFunctional a.y).val (weighted_sum_on_count_fibre (fun _ x => x) a.T n τ) + _ ≤ _ at key
  linarith [h n k hL]

end Ari_102.FiniteConfigurations.FiniteFamilies_4
