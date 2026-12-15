module

public import P.AdmissibleHeightParameters_M54509
import P.MaskedCoefficientBot_M86432

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w_arith.E.ArithmeticHypotheses
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 MetricCone Con_101

private theorem val_reduction_unit (A : DenseRationalPlaceSystem) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) = val U := A.eventually_exists_bounded_ratio_multiplier_1 P U

private theorem reduction_sup_gap_le_discrepancy (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.prime_local_discrepancy P U U' := by
  have fin := DenseRationalPlaceSystem.prime_bound_sum_ne_top P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (DenseRationalPlaceSystem.generated_sublattice_combine h h'))
  have cast : ∀ (K : Type) [CommRing K],
      cast_int_matrix K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.relation_bound_map_int_matrix P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (DenseRationalPlaceSystem.is_big_o_finset_sum U U')
  have bound := ENNReal.toReal_mono fin index
  rw [Fin_101.relative_rank_eq_sub le, ← DenseRationalPlaceSystem.matrix_weight_eq_to_real, ← DenseRationalPlaceSystem.discrepancy_eq_block_weight] at bound
  simpa only [DenseRationalPlaceSystem.is_big_o_finset_sum, cast, A.scalar_extension_subspace_comparison, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1, Fin_101.val_eq_ratio_multiplier] using bound

theorem valuation_difference_maximal : maximal_valuation_difference := by
  intro A d P U U' h h'
  have bound := reduction_sup_gap_le_discrepancy A d P h h'
  rw [controlled_product_with_indicator_comm, relative_value_eq_sub_of_le ((A.red P).mono.le_map_sup U U'), relative_value_eq_sub_of_le ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := sym_101 U U'
  have below := sym_101 (A.red P U) (A.red P U')
  simp only [val_reduction_unit] at bound below ⊢
  linarith

private theorem controlled_product_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    is_term_conditional_prod (a ⊔ a') (b ⊔ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  have right := join_contraction a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [symm_rel_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), join_contraction a b a']

private theorem lattice_inf_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  have right := controlled_product_inf_le_1 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [symm_rel_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), controlled_product_inf_le_1 a b a']

private theorem residue_degree_bound (A : DenseRationalPlaceSystem) {α : Type} (f : α → A.M.Sub Unit) (x : BoundedLatticePairs α)
    (hx : x.box_parametrization_principle (fun a => A.GeneratedSublattice (f a))) : A.GeneratedSublattice (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact DenseRationalPlaceSystem.generated_sublattice_sup (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact DenseRationalPlaceSystem.generated_sublattice_inf (ih hx.1) (ih' hx.2)

theorem polynomial_relation_condition_holds_16 : prescribed_valuation_weights_of_polynomial_data := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show is_term_conditional_prod (A.red P (f a)) (V a) ≤ is_term_conditional_prod (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (residue_degree_bound A f x hx.1) (residue_degree_bound A f y hx.2)
    have t := symm_rel_triangle (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := controlled_product_bound (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have ist_101 := ih hx.1
    have ite_101 := ih' hx.2
    show is_term_conditional_prod (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (lattice_pair_atom_weight_sum (fun a => is_term_conditional_prod (A.red P (f a)) (V a)) x + lattice_pair_atom_weight_sum (fun a => is_term_conditional_prod (A.red P (f a)) (V a)) y) +
      (local_lattice_cost A P f x + local_lattice_cost A P f y + A.prime_local_discrepancy P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (residue_degree_bound A f x hx.1) (residue_degree_bound A f y hx.2)
    have t := symm_rel_triangle (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := lattice_inf_bound (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have ist_101 := ih hx.1
    have ite_101 := ih' hx.2
    show is_term_conditional_prod (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (lattice_pair_atom_weight_sum (fun a => is_term_conditional_prod (A.red P (f a)) (V a)) x + lattice_pair_atom_weight_sum (fun a => is_term_conditional_prod (A.red P (f a)) (V a)) y) +
      (local_lattice_cost A P f x + local_lattice_cost A P f y + A.prime_local_discrepancy P (x.eval f) (y.eval f))
    linarith [e.2]

end w_arith.E.ArithmeticHypotheses
