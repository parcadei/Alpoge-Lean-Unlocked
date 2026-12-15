import P.LogTwoLeLogProduct_M33283

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.PrimeIndexedFamilies
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 MetricCone Con_101

private theorem val_reduction_unit (A : DenseRationalPlaceSystem) (P : Nat.Primes) (U : A.M.Sub Unit) :
    val (A.red P U) = val U :=
  A.eventually_exists_bounded_ratio_multiplier_1 P U

private theorem reduction_sup_gap_le_discrepancy (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (P : Nat.Primes)
    {U U' : A.M.Sub Unit} (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.prime_local_discrepancy P U U' := by
  have fin := DenseRationalPlaceSystem.prime_bound_sum_ne_top P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (DenseRationalPlaceSystem.generated_sublattice_combine h h'))
  have cast : ∀ (K : Type) [CommRing K],
      cast_int_matrix K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
        Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.relation_bound_map_int_matrix P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (DenseRationalPlaceSystem.is_big_o_finset_sum U U')
  have bound := ENNReal.toReal_mono fin index
  rw [Fin_101.relative_rank_eq_sub le, ← DenseRationalPlaceSystem.matrix_weight_eq_to_real, ← DenseRationalPlaceSystem.discrepancy_eq_block_weight] at bound
  simpa only [DenseRationalPlaceSystem.is_big_o_finset_sum, cast, A.scalar_extension_subspace_comparison, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1,
    Fin_101.val_eq_ratio_multiplier] using bound

theorem prime_window_condition_holds : prime_window_condition_3 := by
  intro A d P U U' h h'
  have bound := reduction_sup_gap_le_discrepancy A d P h h'
  rw [controlled_product_with_indicator_comm, relative_value_eq_sub_of_le ((A.red P).mono.le_map_sup U U'),
    relative_value_eq_sub_of_le ((A.red P).mono.map_inf_le U U')]
  have := sym_101 U U'
  have := sym_101 (A.red P U) (A.red P U')
  simp only [val_reduction_unit] at *
  constructor <;> linarith

private theorem controlled_product_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    is_term_conditional_prod (a ⊔ a') (b ⊔ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  have := join_contraction a' b' b
  rw [sup_comm a', sup_comm b'] at this
  linarith [symm_rel_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), join_contraction a b a']

private theorem lattice_inf_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  have := controlled_product_inf_le_1 a' b' b
  rw [inf_comm a', inf_comm b'] at this
  linarith [symm_rel_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), controlled_product_inf_le_1 a b a']

private theorem residue_degree_bound (A : DenseRationalPlaceSystem) {α : Type} (f : α → A.M.Sub Unit) (x : BoundedLatticePairs α)
    (hx : x.box_parametrization_principle fun a => A.GeneratedSublattice (f a)) : A.GeneratedSublattice (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ihx ihy => exact DenseRationalPlaceSystem.generated_sublattice_sup (ihx hx.1) (ihy hx.2)
  | inf x y ihx ihy => exact DenseRationalPlaceSystem.generated_sublattice_inf (ihx hx.1) (ihy hx.2)

theorem prime_matrix_estimate_1 : prime_span_condition := by
  intro A d P α f V x hx
  induction x with
  | atom a => simp [BoundedLatticePairs.eval, relation_prime_support, evaluate_prime_expression]
  | sup x y ihx ihy =>
    have e := (prime_window_condition_holds A d P _ _ (residue_degree_bound A f x hx.1) (residue_degree_bound A f y hx.2)).1
    simp only [BoundedLatticePairs.eval, relation_prime_support, evaluate_prime_expression]
    linarith [ihx hx.1, ihy hx.2, controlled_product_bound (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), symm_rel_triangle (A.red P (x.eval f ⊔ y.eval f))
      (A.red P (x.eval f) ⊔ A.red P (y.eval f)) (x.eval V ⊔ y.eval V)]
  | inf x y ihx ihy =>
    have e := (prime_window_condition_holds A d P _ _ (residue_degree_bound A f x hx.1) (residue_degree_bound A f y hx.2)).2
    simp only [BoundedLatticePairs.eval, relation_prime_support, evaluate_prime_expression]
    linarith [ihx hx.1, ihy hx.2, lattice_inf_bound (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), symm_rel_triangle (A.red P (x.eval f ⊓ y.eval f))
      (A.red P (x.eval f) ⊓ A.red P (y.eval f)) (x.eval V ⊓ y.eval V)]

theorem prime_matrix_finset_condition : prime_family_bound_5 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := prime_box_estimate A d α f D η x hx hη
  exact ⟨B, hB, fun P h_loc_24806 V => (prime_matrix_estimate_1 A d P α f V x (hx.mono fun _ h => h.1)).trans
    (add_le_add le_rfl (hP P h_loc_24806))⟩

end ExplicitBounds_1.PrimeIndexedFamilies
