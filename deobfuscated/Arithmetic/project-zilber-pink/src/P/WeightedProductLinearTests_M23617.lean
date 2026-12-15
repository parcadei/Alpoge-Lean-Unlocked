module

public import P.IndexedFamilyNormComparison_M85612

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
open Moc_101
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem matrix_relation_reindex_1 (t : Moc_101 B) (u : Moc_101 A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s (t.exi_108 φ) (u.exi_108 ψ) fun β α => k (φ β) (ψ α)) = matrix_relation_of_modular_compatibility s t u k := by
  refine transfer_matrix_comparison s t u φ ψ fun f => ?_
  exact Fintype.sum_equiv φ _ _ fun β => Fintype.sum_equiv ψ _ _ fun α => rfl

section mul
variable (b : κ → Moc_101 A) (a : ι → Moc_101 A) (m : Matrix κ ι ℚ) (b' : κ' → Moc_101 B) (a' : ι' → Moc_101 B)
  (m' : Matrix κ' ι' ℚ)

private theorem matrix_relation_prod_diagonal [Nonempty A] [Nonempty B] :
    (homogeneous_zero_of_linear_tests s b a m).ex F G * (homogeneous_zero_of_linear_tests s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (matrix_relation_of_modular_compatibility s (prod_local_transfer b b') (prod_local_transfer a a')
      fun β α => exists_bounded_eliminant_of_invariant_family (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [block_matrix_transfer_1, block_matrix_transfer_1, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, mul_mul_mul_comm, exp_neg_log_card_prod,
    ← matrix_relation_ex_mul, ← matrix_relation_reindex_1 _ _ (Equiv.prodProdProdComm κ κ' A B)
      (Equiv.prodProdProdComm ι ι' A B)]
  congr 1
  refine congrArg (fun k => (matrix_relation_of_modular_compatibility s (prod_local_transfer b b') (prod_local_transfer a a') k).ex F G) ?_
  ext β α
  rw [Prod.ext_iff, indicator_and]
  exact mul_mul_mul_comm ..

theorem homogeneous_test_kronecker [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (homogeneous_zero_of_linear_tests s b a m).ex F G * (homogeneous_zero_of_linear_tests s b' a' m').ex F G ≤
      (homogeneous_zero_of_linear_tests s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [matrix_relation_prod_diagonal, block_matrix_transfer_1, FiniteVariableFamily.ex_up_eq_int_cast]
  exact mul_le_mul_of_nonneg_left
    ((pair_step_of_loc (prod_transfer_local_relation b b') (prod_transfer_local_relation a a') _).prime_degree_bounds_map_cast_int_matrix.ex_le_exp_mul F hG) (Real.exp_nonneg _)

private theorem matrix_relation_prod {C : Type} [Fintype C] (t : Moc_101 C) (k : C → (ι × ι') × A × B → ℚ)
    (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (matrix_relation_of_modular_compatibility s t (eval_sum_elim_eq_algebra_map_mul fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (matrix_relation_of_modular_compatibility s t (prod_local_transfer a a') k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  have hq : ∀ l, ‖(prod_local_transfer a a').d l‖ ≤ R := by
    rintro (l | l)
    · exact norm_minor_derivative_le hR ha l
    · exact norm_minor_derivative_le hR ha' l
  refine ((pair_step_of_loc (Loc.exists_root_reflection_matrix t) (product_locality_scaled a a') k).prime_degree_bounds_map_cast_int_matrix.ex_le_exp_mul F hG).trans
    ((matrix_relation_ex_scaled_le F s t _ _ _ (prod_local_transfer a a').d (q₀ := .inl none) rfl k hR hq hG).trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((pair_step_of_loc (Loc.exists_root_reflection_matrix t) (product_locality_zero a a') k).prime_degree_bounds_map_cast_int_matrix.ex_le_exp_mul F hG) (Real.exp_nonneg _)

theorem homogeneous_product_bound [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R)
    (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R)
    (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (homogeneous_zero_of_linear_tests s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (homogeneous_zero_of_linear_tests s b a m).ex F G * (homogeneous_zero_of_linear_tests s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [matrix_relation_prod_diagonal, block_matrix_transfer_1, FiniteVariableFamily.ex_up_eq_int_cast, mul_assoc, mul_add, add_comm, add_div, Real.exp_add,
    ← mul_assoc (FiniteVariableFamily.ex ..)]
  refine mul_le_mul_of_nonneg_left ((matrix_relation_prod F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))) (Real.exp_nonneg _)
  rw [matrix_pairing_swap, matrix_pairing_swap F G s (prod_local_transfer b b')]
  exact matrix_relation_prod F b b' _ _ hR hb hb' hG
end mul

theorem homogenization_product_bound {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → Moc_101 A)
    (a : ι → Moc_101 A) (m : Matrix κ ι ℚ) : (homogeneous_zero_of_linear_tests s b a m).ex F G ^ Fintype.card P ≤
      (homogeneous_zero_of_linear_tests s (fun g : P → κ => Moc_101.wei_100 fun p => b (g p))
        (fun f : P → ι => Moc_101.wei_100 fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ∀ _ : P, Nonempty A
  · rw [← card_univ, ← prod_const, block_matrix_transfer_1, block_matrix_transfer_1, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, prod_mul_distrib,
      exp_neg_log_card_pi s G hA, ← matrix_relation_ex_pi,
      ← matrix_relation_reindex_1 _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
        (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
    refine mul_le_mul_of_nonneg_left (Eq.trans_le ?_
      ((pair_step_of_loc (coordinate_product_transfer b) (coordinate_product_transfer a) _).prime_degree_bounds_map_cast_int_matrix.ex_le_exp_mul F hG))
      (prod_nonneg fun _ _ => Real.exp_nonneg _)
    refine congrArg (fun k => (matrix_relation_of_modular_compatibility s (product_valuation_transfer b P) (product_valuation_transfer a P) k).ex F G) ?_
    ext β α
    rw [funext_iff, forall_indicator_eq_prod]
    exact prod_mul_distrib
  obtain ⟨p, hp⟩ := not_forall.1 hA
  haveI := not_nonempty_iff.1 hp
  rw [FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun _ => Fintype.sum_empty _),
    zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
  exact FiniteVariableFamily.ex_nonneg ..

theorem weighted_product_linear_tests {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : Moc_101 A)
    (a : ι → Moc_101 A) :
    (homogeneous_zero_of_linear_tests s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (homogeneous_zero_of_linear_tests s (fun _ : Unit => Moc_101.wei_100 fun _ : P => t)
        (fun f : P → ι => Moc_101.wei_100 fun p => a (f p)) fun _ _ => 1).ex F G := by
  calc _ ≤ _ := homogenization_product_bound F hG _ a _
    _ = _ := by
      rw [← homogenization_reindex F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
      exact congrArg (fun m => (homogeneous_zero_of_linear_tests s _ _ m).ex F G) (by ext; exact prod_const_one)

end Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
