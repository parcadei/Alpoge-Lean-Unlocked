module

public import P.Eval2PderivSumSmulMap_M69609

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : LabelledConfigurationFunctional P B G)

theorem le_of_mul_le_add_log {a b C : ℝ} (D : ℕ) (hC : 0 ≤ C) (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (D * n + 1 : ℕ)) :
    a ≤ b := by
  have l1 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have exists_square_decomposition_of_quartic := (tendsto_const_nhds (x := b)).add
    (((tendsto_const_div_atTop_nhds_zero_nat (Real.log (D + 1))).add l1).const_mul C)
  rw [add_zero, mul_zero, add_zero] at exists_square_decomposition_of_quartic
  refine ge_of_tendsto exists_square_decomposition_of_quartic (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : Real.log (D * n + 1 : ℕ) ≤ Real.log (D + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    push_cast; linarith
  have h2 := (h n).trans (add_le_add_right (mul_le_mul_of_nonneg_left this hC) _)
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) (zero_lt_one.trans_le hn')
  field_simp

theorem siegel_family_val_add_bound {Y : V → Type} [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (hT : T ≠ 0) (y : V → P) :
    ψ.val (Inv_100.siegel_family_of_rat_function B (exists_bounded_integer_kernel_generators S T)) y = ψ.val (Inv_100.siegel_family_of_rat_function B S) y + ψ.val (Inv_100.siegel_family_of_rat_function B T) y := by
  rw [← ψ.mul y (siegel_family_ne_zero_iff.2 hS) (siegel_family_ne_zero_iff.2 hT)]
  exact binary_monomial_row_succ ψ (labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit _).symm default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

theorem siegel_family_of_pointwise_comparison {n : ℕ} {T : Fin n → (∀ v, X v) → ℚ} (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (Inv_100.siegel_family_of_rat_function B (family_comparison_of_pointwise (X := fun _ => X) T)) y = ∑ i, ψ.val (Inv_100.siegel_family_of_rat_function B (T i)) y := by
  rw [← valuation_product_eq_sum ψ _ (fun i => siegel_family_ne_zero_iff.2 (h i))]
  exact binary_monomial_row_succ ψ (labelled_configuration_relation.square_corner_bounds_reindex (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (labelled_configuration_relation.square_corner_bounds_reindex (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def filtered_matrix_bound {n : ℕ} (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨Fintype.card {i // σ i = true}, Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem exists_perm_bool_of_eq_count {n : ℕ} {σ τ : Fin n → Bool} (h : filtered_matrix_bound σ = filtered_matrix_bound τ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have h1 : Fintype.card {i // τ i = true} = Fintype.card {i // σ i = true} := (congrArg Fin.val h).symm
  have h2 : Fintype.card {i // τ i = false} = Fintype.card {i // σ i = false} := by
    have := Fintype.card_compl_eq_card_compl _ _ h1
    simpa only [Bool.not_eq_true] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (by cases c; exacts [h2, h1]),
    Equiv.ofFiberEquiv_map _⟩

theorem siegel_functional_comparison (hG : 0 < G) {S T : (∀ v, X v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (h : S + T ≠ 0) :
    ψ.val (Inv_100.siegel_family_of_rat_function B (S + T)) y ≤ max (ψ.val (Inv_100.siegel_family_of_rat_function B S) y) (ψ.val (Inv_100.siegel_family_of_rat_function B T) y) +
      ψ.val (Inv_100.siegel_family_of_rat_function B (finite_product_integrality (A := Bool) (univ : Finset V))) y := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [ψ.number_field_polynomial_of_local_data _ y fun u => isEmptyElim u]
    exact add_nonneg (le_max_of_le_left (nonneg_of_invariant_approximation ..)) (nonneg_of_invariant_approximation ..)
  refine le_of_mul_le_add_log 1 hG.le fun n => ?_
  let t : (Fin n → Bool) → (∀ v, Fin n → X v) → ℚ := fun σ => family_comparison_of_pointwise (X := fun _ => X) fun i => cond (σ i) S T
  have hc : ∀ β : Bool, cond β S T ≠ 0 := fun β => by cases β <;> assumption
  have expand : Inv_100.siegel_family_of_rat_function B (family_comparison_of_pointwise (X := fun _ => X) fun _ : Fin n => S + T) =
      ∑ k : Fin (n + 1), Inv_100.siegel_family_of_rat_function B (∑ σ : {σ // filtered_matrix_bound σ = k}, t σ) := by
    funext z w x
    simp only [Finset.sum_apply, Inv_100.siegel_family_of_rat_function, Fintype.sum_fiberwise filtered_matrix_bound fun σ => t σ x]
    simp only [t, family_comparison_of_pointwise]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i β => cond β S T fun v => x v i]
    simp
  have h1 := siegel_family_of_pointwise_comparison ψ (T := fun _ : Fin n => S + T) (fun _ => h) y
  have h0 := (siegel_family_ne_zero_iff (B := B)).2 (product_form_ne_zero (X := fun _ => X) (T := fun _ : Fin n => S + T) fun _ => h)
  rw [expand] at h1 h0
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [← h1, one_mul]
  refine (bound_of_disjoint_prime_supports ψ hG _ y (fun k hk => ?_) h0).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨σ₀⟩ : Nonempty {σ // filtered_matrix_bound σ = k} := by
    by_contra eva_108
    rw [not_nonempty_iff] at eva_108
    exact hk (by rw [sum_of_isEmpty]; rfl)
  have : Nonempty {σ // filtered_matrix_bound σ = k} := ⟨σ₀⟩
  have r1 : ∀ σ : {σ // filtered_matrix_bound σ = k}, BasedComparisonFamily (t σ) (t σ₀) := fun σ => by
    obtain ⟨e, he⟩ := exists_perm_bool_of_eq_count (σ.2.trans σ₀.2.symm)
    refine BasedComparisonFamily.sub' (fun v a i => a (e i)) fun x => ?_
    simp only [t, family_comparison_of_pointwise, ← he]
    exact (e.prod_comp fun i => cond (σ.1 i) S T fun v => x v i).symm
  have r2 : BasedComparisonFamily (finite_product_integrality (A := {σ // filtered_matrix_bound σ = k}) (univ : Finset V)) (exists_uniform_valuation_bound_of_is_algebraic n (finite_product_integrality (A := Bool) univ)) :=
    (tensor_comparison_of_card_le _ (Fintype.card_subtype_le _)).exists_residue_specialization.trans (finite_product_weight_compatibility univ n).2.exists_residue_specialization
  refine (value_mono_of_labelled ψ (labelled_configuration_relation.siegel_rational_family_comparison (BasedComparisonFamily.pol_100 r1))).trans ?_
  rw [siegel_family_val_add_bound ψ (finite_assignment_bound _) (product_form_ne_zero fun i => hc _), mul_add, add_comm]
  refine add_le_add ?_ ((value_mono_of_labelled ψ (labelled_configuration_relation.siegel_rational_family_comparison r2)).trans_eq ?_)
  · rw [siegel_family_of_pointwise_comparison ψ fun i => hc _]
    refine (sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    cases σ₀.1 i
    exacts [le_max_right .., le_max_left ..]
  · rw [tensor_power_eq_family_comparison, siegel_family_of_pointwise_comparison ψ fun _ => finite_assignment_bound _]; simp

theorem exists_log_value_representation (hG : 0 < G) : ∃ F : MonotoneTensorFunctional P, ψ.edge_embedding_compatible F id id :=
  ⟨{ val := fun x => ψ.val (Inv_100.siegel_family_of_rat_function B x.T) x.y
     zero := fun y => ψ.zero y
     mono := fun _ _ _ h _ => value_mono_of_labelled ψ (labelled_configuration_relation.siegel_rational_family_comparison h)
     mul := fun _ _ y hS hT => siegel_family_val_add_bound ψ hS hT y
     push := fun h _ y h0 => ψ.push h y (siegel_family_ne_zero_iff.2 h0)
     add := fun _ _ y hS hT h => siegel_functional_comparison ψ hG y hS hT h
     number_field_polynomial_of_local_data := fun T y h => ψ.number_field_polynomial_of_local_data T y h }, fun _ _ => rfl⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem exists_binary_weight_reduction (T : Inv_100 B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.exists_uniform_valuation_bound_of_is_algebraic (m * ν)).differential_family_estimate u' θ' x =
        ∏ s, (T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  classical
  refine ⟨fun b z k => u (finProdFinEquiv.symm k).1 b (fun i => z (finProdFinEquiv ((finProdFinEquiv.symm k).1, i)))
    (finProdFinEquiv.symm k).2, fun b z => ∏ s, θ s b fun i => z (finProdFinEquiv (s, i)), fun b z => ?_,
    fun x => ?_⟩
  · by_cases h : ∀ s, θ s b (fun i => z (finProdFinEquiv (s, i))) = 1
    · exact Or.inr (prod_eq_one fun s _ => h s)
    · obtain ⟨s, hs⟩ := not_forall.1 h
      exact Or.inl (prod_eq_zero (mem_univ s) ((hθ ..).resolve_right hs))
  · let e : (B → Fin (m * ν) → Z) ≃ (Fin m → B → Fin ν → Z) :=
      { toFun := fun z s b i => z b (finProdFinEquiv (s, i))
        invFun := fun z b k => z (finProdFinEquiv.symm k).1 b (finProdFinEquiv.symm k).2
        left_inv := fun z => by funext b k; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun z => by funext s b i; simp only [Equiv.symm_apply_apply] }
    simp only [Inv_100.differential_family_estimate, Inv_100.exists_uniform_valuation_bound_of_is_algebraic]
    rw [prod_univ_sum, Fintype.piFinset_univ, ← e.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, prod_comm (s := (univ : Finset B)), ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rfl

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
