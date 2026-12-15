import P.IntegralFiltrationAtInfty_M29951
import P.HilbertGrowthAndCardBound_M63122

section

open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace number_field_prime_splitting_condition
open int_102 int_102.Sub Closed_1 weighted_atlas_transform PolynomialMatrixMethods

variable (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem local_subspace_map (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.disjoint_average_norm_dist_bounds ℓ S).map t ≤ A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t)) := by
  have h := A.B.matrix_bound ℓ (cast_int_matrix (𝓞 A.F) t) S
  rwa [A.B.matrix_identity_at_prime, show integer_matrix_to_field (cast_int_matrix (𝓞 A.F) t) =
      cast_int_matrix A.F t by ext k i; simp [integer_matrix_to_field, cast_int_matrix]] at h

theorem image_top_eq_power : A.B.disjoint_average_norm_dist_bounds ℓ (⊤ : A.M.Sub ι) = (A.exi_101 ℓ).T.o.pow ι :=
  polynomial_matrix_compatibility.principal_basis_unique (A.B.prime_congruence_1 ℓ ⊤).1 polynomial_matrix_compatibility.principal_part_basis_pow (A.B.prime_congruence_1 ℓ ⊤).1.2.1 (by
    rw [(A.B.prime_congruence_1 ℓ ⊤).2, polynomial_matrix_compatibility.rank_pow_eq_card, Fin_101.rank_top_eq_card, A.paired_integrals_eq_diagonal, mul_one])

theorem power_inf_finite_bounds {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.disjoint_average_norm_dist_bounds ℓ (s.inf fun j => (S j).exi_108 (cast_int_matrix A.F (t j))) =
      (A.exi_101 ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.disjoint_average_norm_dist_bounds ℓ (S j)).exi_108 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using image_top_eq_power A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.local_lattice_map_eq_inf, ih, inf_assoc,
        inf_comm (s.inf _)]

open Classical in
theorem projection_matrix_bound (U : ι → A.M.Sub Unit) : A.B.disjoint_average_norm_dist_bounds ℓ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) =
    Finset.univ.inf fun j => (A.B.disjoint_average_norm_dist_bounds ℓ (U j)).exi_108 fun (_ : Unit) i => if i =
        j then 1 else 0 := by
  have h := power_inf_finite_bounds A ℓ Finset.univ (fun j : ι => reindex_matrix ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, cast_int_matrix A.F (reindex_matrix ℤ fun _ : Unit => j) = reindex_matrix A.F fun _ : Unit => j from
    fun j => map_reindex_matrix (Int.castRingHom A.F) _] at h
  rw [show weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U = Finset.univ.inf fun j => (U j).exi_108 (reindex_matrix A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => aeval_mem_submodule_pow.2 fun j => ?_
  have := (A.B.prime_congruence_1 ℓ (U j)).1.2.1 (mem_reindex_comap_iff.1
      (mem_finset_inf_iff.1 hx j (Finset.mem_univ j)))
  rwa [pow_unit_1] at this

theorem prime_bound_sum_ne_top {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.matrix_subspace_measure t S ≠ ∞) :
    A.B.local_matrix_error ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem cast_eval_eq_monomial_row (u : ℤ) (e : ℕ) : cast_int_matrix A.F (ev u e) = binary_monomial_row ((u : A.F), 1) e := by
  ext k i
  simp [binary_monomial_row]

theorem cast_shift_eq_coefficient_matrix (n : ℕ) : cast_int_matrix A.F (shift n) = rectangular_polynomial_matrix X n n := by
  ext r i
  simp [polynomial_coefficient_matrix_X]

theorem cast_int_matrix_trunc_1 (n e : ℕ) : cast_int_matrix A.F (trunc ℤ n e) = trunc A.F n e := by
  ext r i
  simp [trunc]

variable {A ℓ} {u : ℤ} (hu : u ≠ 0) {e n : ℕ}
include hu

theorem integral_matrix_average_bound (Γ : A.M.Sub (Fin e))
    (hlg : Fin_101.eta_100 (Γ.map (cast_int_matrix A.F (ev u e))) = Fin_101.eta_100 (Γ.map (cast_int_matrix A.F (ev 0 e)))) (n : ℕ) :
    (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (Γ.map (cast_int_matrix A.F (ev u e)))) ((A.B.disjoint_average_norm_dist_bounds ℓ Γ).map (ev u e) ⊔
      (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) (A.B.disjoint_average_norm_dist_bounds ℓ (Γ.map (cast_int_matrix A.F (ev u e))))) ≤
      n * A.B.local_matrix_error ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.prime_congruence_1 ℓ Γ).1
  refine (relative_measure_multiple_le (A.B.prime_congruence_1 ℓ _).1.1 ((A.exi_101 ℓ).T.matrix_mem_1 _ _ hΓ.1)
      (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [relation_sup_eq (A.B.prime_congruence_1 ℓ _).1 (A.B.prime_congruence_1 ℓ (Γ.map (cast_int_matrix A.F (ev 0 e)))).1
    (by rw [(A.B.prime_congruence_1 ℓ _).2, (A.B.prime_congruence_1 ℓ _).2, hlg]) (local_subspace_map A ℓ _ Γ) (local_subspace_map A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (map_le_sup_of_congruence (A.B.exists_monic_annihilator_of_commute ℓ) hu (dvd_eval_sub_eval_zero u) hΓ.2.1) le_sup_right)
      (sup_le (map_le_sup_of_congruence (A.B.exists_monic_annihilator_of_commute ℓ) hu
          (fun k i => dvd_sub_comm.1 (dvd_eval_sub_eval_zero u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.exi_101 ℓ).T.rel_antitone_right_1 _ le_sup_left

theorem padic_scaling_bound {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)}
    (blo_104 : Γ.map (cast_int_matrix A.F (trunc ℤ n e)) ≤ H) :
    (A.B.disjoint_average_norm_dist_bounds ℓ Γ).map (ev u e) ≤ (A.B.disjoint_average_norm_dist_bounds ℓ H).map (ev u n) ⊔
      (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) ((A.exi_101 ℓ).T.o.pow Unit) := by
  rw [← padic_val_int_pow_2]
  refine (map_le_sup_of_congruence (A.B.exists_monic_annihilator_of_commute ℓ) (pow_ne_zero n hu) (pow_dvd_eval_sub_trunc u n)
    (A.B.prime_congruence_1 ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.ring_map_comp_compatible]
  exact map_monomial_1 _ ((local_subspace_map A ℓ _ Γ).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono blo_104))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.exi_101 ℓ).T.Sub Unit}
  (h_loc_14661 : ∀ i : ℕ, (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (i * padicValInt ℓ u) (A.B.disjoint_average_norm_dist_bounds ℓ (U i)) ≤ 𝔫)
include mono top h_loc_14661

theorem monotone_submodule_family_bound {H : A.M.Sub (Fin n)} (hN : H.map (cast_int_matrix A.F (shift n)) ≤ H) :
    (A.exi_101 ℓ).T.rel ((A.B.disjoint_average_norm_dist_bounds ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 (M := A.M) (H ⊓ deriv_eq_sum_of_weighted_sum fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, product_top_eq_top, inf_top_eq]
  have low : (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ (u ^ n)) ((A.exi_101 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padic_val_int_pow_2, ← image_top_eq_power A ℓ, ← top]
    exact h_loc_14661 n
  have h := relative_measure_chain_bound (H := fun i => A.B.disjoint_average_norm_dist_bounds ℓ (F i)) (Z := 𝔫.exi_108 (ev u n))
      (q := padicValInt ℓ u)
    (fun i => (A.B.prime_congruence_1 ℓ _).1)
    (fun i => (A.B.disjoint_average_norm_dist_bounds ℓ).mono (inf_le_inf_left H (submodule_family_sum_mono fun j => mono (by omega)))) ?_
        (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.prime_congruence_1 ℓ _).2, (A.B.prime_congruence_1 ℓ _).2, last, ← RelativeSubmoduleMeasure.rel_map_eq_rel_preimage] at h
  · refine ((A.B.disjoint_average_norm_dist_bounds ℓ).mono inf_le_right).trans (map_le_iff_le_comap_2.1 ?_)
    rw [projection_matrix_bound]
    refine inf_map_le_of_scalar_maps _ _ fun j => ?_
    rw [ev_apply_eq_ev_proj, A.B.exists_monic_annihilator_of_commute ℓ _ (A.B.prime_congruence_1 ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_int_pow_2]
    exact h_loc_14661 j
  · have pure := (A.B.prime_congruence_1 ℓ (F (i + 1))).1
    rw [← A.B.exists_monic_annihilator_of_commute ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (map_add_le_sup _ _ _).trans (sup_le_sup ((local_subspace_map A ℓ _ _).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono ?_))
        (map_le_iff_le_comap_2.1 ?_))
    · refine (map_inf_le_1 _ _ _).trans (inf_le_inf hN ?_)
      rw [cast_shift_eq_coefficient_matrix]
      exact coefficient_matrix_le_shifted_sum U n i
    · rw [Sub.ring_map_comp_compatible]
      refine (map_le_sup_of_congruence (A.B.exists_monic_annihilator_of_commute ℓ) (pow_ne_zero n hu) (pow_dvd_eval_shift u) pure.2.1).trans ?_
      rwa [map_zero_matrix, bot_sup_eq]

theorem truncation_bound_of_evaluation_rank_equality {Γ : A.M.Sub (Fin e)}
    (hlg : Fin_101.eta_100 (Γ.map (cast_int_matrix A.F (ev u e))) = Fin_101.eta_100 (Γ.map (cast_int_matrix A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (blo_104 : Γ.map (cast_int_matrix A.F (trunc ℤ n e)) ≤ H)
    (hN : H.map (cast_int_matrix A.F (shift n)) ≤ H) :
    (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (Γ.map (cast_int_matrix A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 (M := A.M) (H ⊓ deriv_eq_sum_of_weighted_sum fun j : Fin n => U j)) ≤
      n * A.B.local_matrix_error ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 H) := by
  have low : (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) ((A.exi_101 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← image_top_eq_power A ℓ, ← top]
    exact h_loc_14661 n
  have pure := (A.B.prime_congruence_1 ℓ (Γ.map (cast_int_matrix A.F (ev u e)))).1
  have mid : (A.B.disjoint_average_norm_dist_bounds ℓ Γ).map (ev u e) ⊔
      (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) (A.B.disjoint_average_norm_dist_bounds ℓ (Γ.map (cast_int_matrix A.F (ev u e)))) ≤
      (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) ((A.exi_101 ℓ).T.o.pow Unit) ⊔ (A.B.disjoint_average_norm_dist_bounds ℓ H).map (ev u n) :=
    sup_le ((padic_scaling_bound hu blo_104).trans_eq (sup_comm _ _))
      (((transform_le_transform_iff _ pure.1 origin_mem_unit_cone_1).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.exi_101 ℓ).T.rel_monotone_left mid 𝔫
  rw [RelativeSubmoduleMeasure.rel_sup_left_of_le _ low] at h₂
  refine (add_le_add (((A.exi_101 ℓ).T.rel_triangle_1 _ _ 𝔫).trans
    (add_le_add (integral_matrix_average_bound hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (monotone_submodule_family_bound hu mono top h_loc_14661 hN)

omit hu mono top h_loc_14661

variable {k : ℕ} (E : A.B.IntegralUnimodularTuple k)

theorem generated_sublattice_of_weight_parity (e : ℕ) : A.B.toNormalizedMeasureAction.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2

theorem truncation_map_le_level_model (e n : ℕ) : (E.map_111 e).map (cast_int_matrix A.F (trunc ℤ n e)) ≤ (E.model_at_level e).exists_glued_residue_data 1 n := by
  refine le_iSup_of_le e ?_
  rw [symmetric_power_matrix_one, comap_valuation_eq_one_iff_3, cast_int_matrix_trunc_1]
  exact map_monomial_1 _ (E.degree_piece_le_of_le le_rfl)

theorem rank_map_eval_eq {u : ℤ} (h : E.uniform_polynomial_criterion ((u : A.F), 1)) (e : ℕ) :
    Fin_101.eta_100 ((E.map_111 e).map (cast_int_matrix A.F (ev u e))) = E.lie_representation_of_adjoint_generation e := by
  rw [cast_eval_eq_monomial_row]
  exact E.rank_map_eval_eq h e

end number_field_prime_splitting_condition

open number_field_prime_splitting_condition PolynomialMatrixMethods weighted_atlas_transform in
theorem ball_scale_weight : number_field_prime_splitting_condition := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := number_field_prime_splitting_condition.truncation_bound_of_evaluation_rank_equality (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.exi_101 ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (R * (padicValInt ℓ u : ℝ≥0))
        ((A.exi_101 ℓ).filtration_point ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.pointwise_eq]; exact scaled_step_le_filtration_point (A.exi_101 ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.map_111 e) (by rw [number_field_prime_splitting_condition.rank_map_eval_eq E hoff,
                             number_field_prime_splitting_condition.rank_map_eval_eq E (by exact_mod_cast h₀)])
    (number_field_prime_splitting_condition.truncation_map_le_level_model E e _)
    (by rw [number_field_prime_splitting_condition.cast_shift_eq_coefficient_matrix]; exact (E.model_at_level e).analytic_expansion_mul det _ _)
  have h_loc_24201 := number_field_prime_splitting_condition.prime_bound_sum_ne_top A ℓ (A.dg.summable (ev 0 e) _ (number_field_prime_splitting_condition.generated_sublattice_of_weight_parity E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * Fin_101.eta_100 S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1 S)
  have relation_fintype := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_loc_24201,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * Fin_101.eta_100 ((E.model_at_level e).exists_glued_residue_data 1 (2 * R)))⟩
  have commutator_of_weight_vector := ENNReal.toReal_mono relation_fintype key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top relation_fintype (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 relation_fintype).1 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, SaturatedSiegelFamilyData.rank_glued_eq_mul _ det,
    E.polynomial_rank_eq] at commutator_of_weight_vector
  have low := principal_part_real_le_weight (A.exi_101 ℓ) (A.B.prime_congruence_1 ℓ ((E.map_111 e).map (cast_int_matrix A.F (ev u e)))).1 z
      (padicValInt ℓ u) R
  rw [(A.B.prime_congruence_1 ℓ _).2, number_field_prime_splitting_condition.rank_map_eval_eq E hoff] at low
  rw [SaturatedSiegelFamilyData.matrix_action_weight, exists_common_integral_basis, E.polynomial_rank_eq, PrimeLocalModels.local_subspace_mass]
  push_cast at commutator_of_weight_vector low
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace hilbert_growth_prime_splitting_condition

theorem generated_sublattice_of_unimodular (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (e : ℕ) : A.B.toNormalizedMeasureAction.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2

theorem cast_binary_monomial_row_1 (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    cast_int_matrix F (binary_monomial_row p e) = binary_monomial_row ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [binary_monomial_row, cast_int_matrix]

theorem cast_linear_form_mul_matrix (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    cast_int_matrix F (linear_form_mul_matrix α β e) = linear_form_mul_matrix (α : F) (β : F) e := by
  ext i j
  simp [linear_form_mul_matrix, cast_int_matrix]

theorem monomial_row_filtration_map (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p : ℤ × ℤ}
    (hp : E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.map_111 (j + 1) ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (binary_monomial_row p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.map_111 j).map (cast_int_matrix A.F (linear_form_mul_matrix p.2 (-p.1) j)) := by
  have off : E.uniform_polynomial_criterion (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have wed_100 := hp.2 v
      simp only [Data_1.polynomial_expression_bound_map_of_monomials] at h wed_100
      exact wed_100 (by linear_combination -h)
  rw [cast_binary_monomial_row_1, binary_monomial_bound_of_ne_zero hp.1, cast_linear_form_mul_matrix, Int.cast_neg, ← E.pullback_degree_filtration_eq off j,
    int_102.Sub.map_inf_preimage_eq, inf_comm]

theorem fiber_step_eq (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p : ℤ × ℤ}
    (hp : E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.map_111 (j + 1)).map (cast_int_matrix A.F (binary_monomial_row p (j + 1))) =
      (E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) := by
  have hidx : E.exists_common_coordinate_indexing ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = j + 1 := by
    show ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - j⌉ = (E.arithmetic_compatibility_of_three_comparisons : ℤ) - j := by
      rw [show (E.arithmetic_compatibility_of_three_comparisons : ℝ) - j = (((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_eq_map_binary_monomial hp, hidx, cast_binary_monomial_row_1]

theorem sum_log_local_error_le_lifting (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {S : A.M.Sub ι}
    (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.local_matrix_error ℓ t S).toReal ≤ A.B.local_component_lifting t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end hilbert_growth_prime_splitting_condition

open hilbert_growth_prime_splitting_condition in
theorem prime_splitting_of_pairing_bound : ∀ (_ : arithmetic_prime_hypothesis) (_ : padic_weighted_pairing_bound), hilbert_growth_prime_splitting_condition := by
  intro hDiv h_loc_24266 A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.map_111 j) hc (generated_sublattice_of_unimodular A E j)
  have tau := sum_log_local_error_le_lifting A (binary_monomial_row p (j + 1)) (generated_sublattice_of_unimodular A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (h_loc_24266 A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [fiber_step_eq A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v,
      padicValInt ℓ (affine_function_ratio E v p) * Real.log ℓ) *
      Fin_101.eta_100 ((E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * padicValInt ℓ (affine_function_ratio E v p) *
        Fin_101.eta_100 ((E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold hilbert_growth_and_card_bound MaskedCoefficientBounds.finrank_adjoin_le_card_of_galois_labels
  rw [monomial_row_filtration_map A E hp, fiber_step_eq A E hp]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end
