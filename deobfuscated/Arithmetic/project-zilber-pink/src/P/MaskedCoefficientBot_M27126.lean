import P.SharpPairingEstimates_M04220
import P.NumberFieldPrimeConditionHolds_M32153
import P.ImageTopEqPower_M06192
import P.LocalImageBot_M59406
import P.IntegralFiltrationAtInfty_M09645

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.EquivariantRadialContraction int_102.Sub

namespace sharp_pairing_ideal_divisibility_condition

section Graph
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem comparison_eq_graph_map (t : Matrix κ ι K) (Λ : M.Sub κ) :
    PrimeMatrixMethods.lattice_product_comparison t Λ = (Λ.exi_108 t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine ext_apply_of_mem fun x => ?_
  rw [PrimeMatrixMethods.mem_block_constraint_iff]
  simp only [variable_pow_eq_sum_iff_map, mem_matrix_preimage_iff, arithmetic_action_from_rows, one_matrix_action]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩

end Graph

variable (A : MaskedCoefficientBounds) (q : Nat.Primes) {n : A.X q}

theorem masked_coefficient_bot {ι : Type} [Fintype ι] (n : A.X q) : A.B.local_subspace_mass q (⊥ : A.M.Sub ι) n = 0 := by
  rw [PrimeLocalModels.local_subspace_mass, NumberFieldPrimeMeasures.valued_extension_condition_1.matrix_map_submodule_inclusion.local_image_bot, Closed_1.measure_bot_eq_zero n.pt.2]

theorem top_coeff_eq_zero_of_density_eq_zero {ι : Type} [Fintype ι] (hn : (A.exi_101 q).compact_chart_density_gluing n = 0) : A.B.local_subspace_mass q (⊤ : A.M.Sub ι) n = 0 := by
  have compact_chart_density_gluing : (A.exi_101 q).T.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0 := hn
  rw [PrimeLocalModels.local_subspace_mass, NumberFieldPrimeMeasures.valued_extension_condition_1.matrix_map_submodule_inclusion.image_top_eq_power, Closed_1.measure_pow_eq_card_mul n.pt.2, compact_chart_density_gluing, mul_zero]

theorem local_mass_direct_sum_1 {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.local_subspace_mass q (S.sum_index_submodule S' : A.M.Sub (ι ⊕ κ)) n = A.B.local_subspace_mass q S n + A.B.local_subspace_mass q S' n := by
  rw [PrimeLocalModels.local_subspace_mass, A.B.prime_comparison_eq, Closed_1.relative_weight_direct_sum (A.B.prime_congruence_1 q S).1 (A.B.prime_congruence_1 q S').1 n.pt.2]
  rfl

theorem local_mass_map_unimodular {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) :
    A.B.local_subspace_mass q (S.map (cast_int_matrix A.F t)) n = A.B.local_subspace_mass q S n := by
  rw [PrimeLocalModels.local_subspace_mass, PrimeDistributions.padic_weighted_pairing_bound.local_bounds_map A q h S, Closed_1.relative_weight_map h (A.B.prime_congruence_1 q S).1 n.pt.2]
  rfl

theorem local_mass_eq_of_subspace_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.local_subspace_mass q T n = A.B.local_subspace_mass q S n := by
  classical
  have act : ∀ x : ι → A.M.W, arithmeticAction_1 A.M.W (reindexing_matrix A.F e) x = fun k => x (e.symm k) :=
    matrix_action_eq_reindex e.symm _ (fun k => by simp [reindexing_matrix]) fun k i hi => by
      simp only [reindexing_matrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (cast_int_matrix A.F (reindexing_matrix ℤ e)) := by
    rw [cast_reindexing_matrix]
    refine ext_apply_of_mem fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, local_mass_map_unimodular A q (reindex_symm_mul_reindex e)]

theorem local_mass_empty {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.local_subspace_mass q S n = 0 := by
  have eq : S = ⊥ := ext_apply_of_mem fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, masked_coefficient_bot]

theorem local_mass_coordinate_product {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.local_subspace_mass q (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) n = ∑ j, A.B.local_subspace_mass q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.local_subspace_mass q (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) n = ∑ j, A.B.local_subspace_mass q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine local_mass_eq_of_subspace_equiv A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [mem_weighted_product_iff, mem_weighted_product_iff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (local_mass_empty A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← local_mass_direct_sum_1]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine local_mass_eq_of_subspace_equiv A q e _ (fun x => ?_) n
    rw [mem_weighted_product_iff, mem_sum_index_submodule_iff, mem_weighted_product_iff, Option.forall]
    rfl

theorem local_mass_direct_sum {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.local_subspace_mass q (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) n = ∑ j, A.B.local_subspace_mass q (U j) n := by
  rw [← local_mass_coordinate_product A q n ι U]
  refine local_mass_eq_of_subspace_equiv A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [mem_weighted_product_iff, weighted_atlas_transform.mem_coordinate_product_iff]
  rfl

variable {A q} {k : ℕ} (E : A.B.IntegralUnimodularTuple k)

theorem local_mass_eq_sum (hn : (A.exi_101 q).compact_chart_density_gluing n = 0) :
    A.B.local_subspace_mass q (PrimeMatrixMethods.lam E.z E.R) n = ∑ v, (A.exi_101 q).b (E.z v) n := by
  rw [PrimeMatrixMethods.lam, local_mass_direct_sum A q (fun i : PrimeMatrixMethods.ObservableFiltrationHypotheses E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [PrimeDistributions.weighted_log_prime_sum_lower_bound.local_mass_eq_sum_steps q (E.int v) hn,
    PrimeDistributions.weighted_log_prime_sum_lower_bound.sum_integer_interval_eq_range (E.R v) fun a => A.B.local_subspace_mass q ((E.z v).step a) n, Finset.sum_range]

theorem lambda_generated_sublattice : A.B.toNormalizedMeasureAction.GeneratedSublattice (PrimeMatrixMethods.lam E.z E.R) := by
  rw [PrimeMatrixMethods.lam, weighted_atlas_transform.deriv_eq_sum_of_weighted_sum, ← Finset.inf_univ_eq_iInf]
  exact int_102.GeneratedSublattice.ideal_condition_finset_inf _ fun i _ => ((E.fin i.1).2 _).comap _

theorem prime_matrix_vanishing (hn : (A.exi_101 q).compact_chart_density_gluing n = 0) {e : ℕ} (he : 2 * E.arithmetic_compatibility_of_three_comparisons ≤ e) :
    ∑ v, (A.exi_101 q).b (E.z v) n - (A.B.local_matrix_error q (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e))
      ((⊤ : A.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R))).toReal ≤ A.B.local_subspace_mass q (E.map_111 e) n := by
  classical
  set co := PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e
  set Λ := PrimeMatrixMethods.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ PrimeMatrixMethods.ObservableFiltrationHypotheses E.R) := (⊤ : A.M.Sub (Fin e)).sum_index_submodule Λ
  set t := PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix co
  have word : A.B.toNormalizedMeasureAction.GeneratedSublattice S :=
    int_102.GeneratedSublattice.sum_index_submodule (int_102.GeneratedSublattice.top _) (lambda_generated_sublattice E)
  have fin : A.B.local_matrix_error q t S ≠ ∞ := PrimeDistributions.number_field_prime_splitting_condition.prime_bound_sum_ne_top A q (A.dg.summable t S word)
  have hK : (A.exi_101 q).T.PrincipalPartBasis ((A.B.disjoint_average_norm_dist_bounds q S) ⊓ int_102.Sub.exi_108 t ⊥) := by
    rw [← NumberFieldPrimeMeasures.valued_extension_condition_1.matrix_map_submodule_inclusion.map_inf_int_matrix_ker]
    exact (A.B.prime_congruence_1 q _).1
  have law := Closed_1.relative_subobject_weight_le t (A.B.prime_congruence_1 q S).1 hK (A.B.prime_congruence_1 q (S.map (cast_int_matrix A.F t))).1
    (NumberFieldPrimeMeasures.valued_extension_condition_1.matrix_map_submodule_inclusion.map_average_bound_le A q t S) fin n.pt.2
  rw [← NumberFieldPrimeMeasures.valued_extension_condition_1.matrix_map_submodule_inclusion.map_inf_int_matrix_ker] at law
  change A.B.local_subspace_mass q S n ≤ A.B.local_subspace_mass q _ n + A.B.local_subspace_mass q (S.map (cast_int_matrix A.F t)) n + (A.B.local_matrix_error q t S).toReal at law
  have prime_degree_bounds_map_cast_int_matrix : S.map (cast_int_matrix A.F t) = ⊤ := by
    rw [PrimeMatrixMethods.map_residue_lifts]
    exact PrimeMatrixMethods.map_sum_top_eq_top _ _ (PrimeMatrixMethods.map_top_cast_matrix E.toData_1 E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (PrimeMatrixMethods.ObservableFiltrationHypotheses E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : cast_int_matrix A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) =
      Matrix.fromRows 1 (cast_int_matrix A.F co) := by
    ext (i | i) j <;> simp [cast_int_matrix, Matrix.one_apply]
  have ker : S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) ⊥ = (E.map_111 e).map (cast_int_matrix A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [PrimeMatrixMethods.map_residue_lifts, cast, PrimeMatrixMethods.degree_filtration_eq_matrix_image E.toData_1 E.cast E.one e]
    exact comparison_eq_graph_map _ _
  rw [ker, local_mass_map_unimodular A q split, prime_degree_bounds_map_cast_int_matrix, top_coeff_eq_zero_of_density_eq_zero A q hn, add_zero] at law
  rw [local_mass_direct_sum_1, top_coeff_eq_zero_of_density_eq_zero A q hn, zero_add, local_mass_eq_sum E hn] at law
  linarith

end sharp_pairing_ideal_divisibility_condition

open sharp_pairing_ideal_divisibility_condition in
theorem ideal_divisibility : sharp_pairing_ideal_divisibility_condition := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.prime_local_weight_1 q n (E.z v) = -A.D (E.z v) + Real.log q * (A.exi_101 q).b (E.z v) n := fun v => by
    rw [MaskedCoefficientBounds.prime_local_weight_1]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with hR | hR
  · have h_loc_16840 : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := NumberFieldPrimeMeasures.degree_eq_neg_sum.derivation_of_differential_mem_span A (E.z v) (E.int v)
      rw [h_loc_16840 v] at this
      simpa using this
    have hb : ∀ v, (A.exi_101 q).b (E.z v) n = 0 := fun v => by
      have := PrimeDistributions.weighted_log_prime_sum_lower_bound.local_mass_eq_sum_steps q (E.int v) hn
      rw [h_loc_16840 v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [masked_submodule_weight, hR, mul_zero, NumberFieldPrimeMeasures.degree_eq_neg_sum.degree_eq_zero_of_empty, local_mass_empty A q]
    simp
  · have recursive_weight_bound := NumberFieldPrimeMeasures.number_field_prime_condition_holds_7 A E (2 * E.arithmetic_compatibility_of_three_comparisons) {q} hR (by omega)
    rw [Finset.sum_singleton] at recursive_weight_bound
    have twist := prime_matrix_vanishing E hn (le_refl (2 * E.arithmetic_compatibility_of_three_comparisons))
    have exh_100 := PrimeDistributions.unimodular_tuple_degree_lower_bound.log_two_mul_mul_nonneg E.H E.arithmetic_compatibility_of_three_comparisons hR
    have hsq : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 := sq_nonneg _
    have exi_138 := mul_nonneg hsq exh_100
    have exists_ring_maps_with_nilpotent_images := mul_le_mul_of_nonneg_left twist hL
    rw [masked_submodule_weight]
    nlinarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
