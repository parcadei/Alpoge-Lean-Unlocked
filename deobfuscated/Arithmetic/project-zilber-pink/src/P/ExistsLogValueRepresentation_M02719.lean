module

public import P.Eval2PderivSumSmulMap_M69609

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : LabelledConfigurationFunctional P B G)

theorem le_of_mul_le_add_log {a b C : ℝ} (D : ℕ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (D * n + 1 : ℕ)) :
    a ≤ b := by
  have hL : Tendsto (fun n : ℕ => C * Real.log (D + 1) / n + C * (Real.log n / n)) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (C * Real.log (D + 1))).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul C)
  refine sub_nonpos.1 (ge_of_tendsto hL (eventually_atTop.2 ⟨1, fun n hn => ?_⟩))
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn : (0 : ℝ) < n := by linarith
  have hl : Real.log (D * n + 1 : ℕ) ≤ Real.log (D + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity : (D + 1 : ℝ) ≠ 0) hn.ne']
    exact Real.log_le_log (by positivity) (by push_cast; nlinarith)
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ hn]
  nlinarith [h n, mul_le_mul_of_nonneg_left hl hC]

theorem siegel_family_val_add_bound {Y : V → Type} [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (hT : T ≠ 0) (y : V → P) :
    ψ.val (Inv_100.siegel_family_of_rat_function B (exists_bounded_integer_kernel_generators S T)) y = ψ.val (Inv_100.siegel_family_of_rat_function B S) y + ψ.val (Inv_100.siegel_family_of_rat_function B T) y := by
  rw [← ψ.mul y (siegel_family_ne_zero_iff.2 hS) (siegel_family_ne_zero_iff.2 hT)]
  exact binary_monomial_row_succ ψ (labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id)
    (fun v _ _ h => h v rfl) fun _ _ _ => rfl) (labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit _) (fun _ => ())
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

theorem siegel_family_of_pointwise_comparison {n : ℕ} {T : Fin n → (∀ v, X v) → ℚ} (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (Inv_100.siegel_family_of_rat_function B (family_comparison_of_pointwise (X := fun _ => X) T)) y = ∑ i, ψ.val (Inv_100.siegel_family_of_rat_function B (T i)) y := by
  rw [← valuation_product_eq_sum ψ _ (fun i => siegel_family_ne_zero_iff.2 (h i))]
  exact binary_monomial_row_succ ψ (labelled_configuration_relation.square_corner_bounds_reindex (.ofUnique _ _) (fun _ _ => ()) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (labelled_configuration_relation.square_corner_bounds_reindex (.ofUnique _ _) (fun _ => ()) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl)

def filtered_matrix_bound {n : ℕ} (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨Fintype.card {i // σ i = true},
    Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem exists_perm_bool_of_eq_count {n : ℕ} {σ τ : Fin n → Bool} (h : filtered_matrix_bound σ = filtered_matrix_bound τ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have hc : ∀ c, Fintype.card {i // τ i = c} = Fintype.card {i // σ i = c} := by
    rintro (_ | _)
    · simpa using Fintype.card_compl_eq_card_compl (τ · = true) (σ · = true)
        (congrArg Fin.val h).symm
    · exact (congrArg Fin.val h).symm
  exact ⟨.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

theorem siegel_functional_comparison (hG : 0 < G) {S T : (∀ v, X v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : S + T ≠ 0) :
    ψ.val (Inv_100.siegel_family_of_rat_function B (S + T)) y ≤ max (ψ.val (Inv_100.siegel_family_of_rat_function B S) y) (ψ.val (Inv_100.siegel_family_of_rat_function B T) y) +
      ψ.val (Inv_100.siegel_family_of_rat_function B (finite_product_integrality (A := Bool) (univ : Finset V))) y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h1 : ∀ {X : V → Type} [∀ v, Fintype (X v)] (R : (∀ v, X v) → ℚ),
        ψ.val (Inv_100.siegel_family_of_rat_function B R) y = 0 := fun R => ψ.number_field_polynomial_of_local_data R y fun u => isEmptyElim u
    simp [h1]
  refine le_of_mul_le_add_log 1 hG.le fun n => ?_
  set m := max (ψ.val (Inv_100.siegel_family_of_rat_function B S) y) (ψ.val (Inv_100.siegel_family_of_rat_function B T) y)
  set t := fun σ : Fin n → Bool => family_comparison_of_pointwise (X := fun _ => X) fun i => cond (σ i) S T
  have hc : ∀ σ : Fin n → Bool, ∀ i, cond (σ i) S T ≠ 0 := fun σ i => by
    cases σ i; exacts [hT, hS]
  set U := fun k : Fin (n + 1) => ∑ σ : {σ // filtered_matrix_bound σ = k}, t σ.1
  have hu := siegel_family_of_pointwise_comparison ψ (fun _ : Fin n => finite_assignment_bound (A := Bool) univ) y
  have hk : ∀ k : Fin (n + 1), Inv_100.siegel_family_of_rat_function B (U k) ≠ 0 →
      ψ.val (Inv_100.siegel_family_of_rat_function B (U k)) y ≤
        n * m + n * ψ.val (Inv_100.siegel_family_of_rat_function B (finite_product_integrality (A := Bool) univ)) y := by
    intro k hk
    rcases isEmpty_or_nonempty {σ // filtered_matrix_bound σ = k} with _ | eva_108
    · exact (hk ((congrArg (Inv_100.siegel_family_of_rat_function B) (Fintype.sum_empty _)).trans siegel_family_of_rat_zero)).elim
    obtain ⟨σ₀⟩ := id eva_108
    have hr : Ari_102.BasedComparisonFamily (U k) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := {σ // filtered_matrix_bound σ = k}) univ) (t σ₀.1)) :=
      BasedComparisonFamily.pol_100 fun σ => by
        obtain ⟨e, he⟩ := exists_perm_bool_of_eq_count (σ₀.2.trans σ.2.symm)
        refine BasedComparisonFamily.sub' (fun v a j => a (e.symm j)) fun z => ?_
        simp only [t, family_comparison_of_pointwise]
        refine Eq.trans ?_ (e.prod_comp _)
        simp [he]
    calc _ ≤ _ := value_mono_of_labelled ψ (labelled_configuration_relation.siegel_rational_family_comparison hr)
      _ = _ := siegel_family_val_add_bound ψ (finite_assignment_bound _) (product_form_ne_zero (hc σ₀.1)) y
      _ ≤ ψ.val (Inv_100.siegel_family_of_rat_function B (exists_uniform_valuation_bound_of_is_algebraic n (finite_product_integrality (A := Bool) univ))) y + n * m := by
        refine add_le_add ((value_mono_of_labelled ψ (labelled_configuration_relation.siegel_rational_family_comparison ((tensor_comparison_of_card_le univ
          (Fintype.card_subtype_le _)).exists_residue_specialization))).trans
          (value_mono_of_labelled ψ (labelled_configuration_relation.siegel_rational_family_comparison (finite_product_weight_compatibility univ n).2.exists_residue_specialization))) ?_
        rw [siegel_family_of_pointwise_comparison ψ (hc σ₀.1)]
        refine (sum_le_sum fun i _ => (?_ : _ ≤ m)).trans (by simp)
        cases (σ₀ : Fin n → Bool) i
        exacts [le_max_right _ _, le_max_left _ _]
      _ = _ := by rw [tensor_power_eq_family_comparison, hu]; simp [add_comm]
  have hF : Inv_100.siegel_family_of_rat_function B (family_comparison_of_pointwise (X := fun _ => X) fun _ : Fin n => S + T) =
      ∑ k, Inv_100.siegel_family_of_rat_function B (U k) := by
    funext z w x
    simp only [Inv_100.siegel_family_of_rat_function, Finset.sum_apply, U]
    rw [Fintype.sum_fiberwise filtered_matrix_bound fun σ => t σ x]
    simp only [t, family_comparison_of_pointwise]
    exact (prod_congr rfl fun i _ => by simp [Fintype.sum_bool]).trans
      (Fintype.prod_sum fun i c => cond c S T fun v => x v i)
  have := bound_of_disjoint_prime_supports ψ hG _ y hk (by rw [← hF]; exact siegel_family_ne_zero_iff.2 (product_form_ne_zero fun _ => h))
  rw [← hF, siegel_family_of_pointwise_comparison ψ fun _ => h] at this
  simp at this
  push_cast [one_mul]
  nlinarith

theorem exists_log_value_representation (hG : 0 < G) : ∃ F : MonotoneTensorFunctional P, ψ.edge_embedding_compatible F id id :=
  ⟨{ val := fun x => ψ.val (Inv_100.siegel_family_of_rat_function B x.T) x.y
     zero := ψ.zero
     mono := fun _ _ _ h _ => value_mono_of_labelled ψ (labelled_configuration_relation.siegel_rational_family_comparison h)
     mul := fun _ _ y hS hT => siegel_family_val_add_bound ψ hS hT y
     push := fun h _ y hT => ψ.push h y (siegel_family_ne_zero_iff.2 hT)
     add := fun _ _ => siegel_functional_comparison ψ hG
     number_field_polynomial_of_local_data := ψ.number_field_polynomial_of_local_data }, fun _ _ => rfl⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem exists_binary_weight_reduction (T : Inv_100 B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.exists_uniform_valuation_bound_of_is_algebraic (m * ν)).differential_family_estimate u' θ' x =
        ∏ s, (T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  set e := @finProdFinEquiv m ν
  refine ⟨fun b z k => u (e.symm k).1 b (fun i => z (e ((e.symm k).1, i))) (e.symm k).2,
    fun b z => ∏ s, θ s b fun i => z (e (s, i)), fun b z => ?_, fun x => ?_⟩
  · exact prod_induction _ (fun a => a = 0 ∨ a = 1) (fun a b ha hb => by
      rcases ha with rfl | rfl <;> simpa) (.inr rfl) fun s _ => hθ _ _ _
  simp only [Inv_100.differential_family_estimate, Inv_100.exists_uniform_valuation_bound_of_is_algebraic, Fintype.prod_sum]
  refine Fintype.sum_equiv ⟨fun z s b i => z b (e (s, i)),
    fun z b k => z (e.symm k).1 b (e.symm k).2,
    fun z => by simp, fun z => by simp⟩ _ _ fun z => ?_
  rw [prod_mul_distrib]
  congr 1
  · exact prod_comm
  · rw [← e.prod_comp, ← univ_product_univ, prod_product]
    simp

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
