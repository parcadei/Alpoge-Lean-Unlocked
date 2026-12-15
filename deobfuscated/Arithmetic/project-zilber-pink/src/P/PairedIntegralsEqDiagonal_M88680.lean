module
public import P.Core_M91773
public import P.EvalSumElimEqAlgebraMapMul_M31633
public import P.ExistsBoundedRationalWitness_M52918
import P.BasePowMono_M19577

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open int_102 int_102.Sub

namespace PrimeModularArithmetic_1
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : Closed_1) (ι : Type) [Fintype ι] : T.Sub ι := T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow ι)

theorem lie_commutator_criterion : low T ι ∈ T.C ι := T.iterate_mem_ratio_closure 1 _ Closed_1.origin_mem_unit_cone_1
theorem mul_lower_le_error : low T ι ≤ T.o.pow ι := T.ackermann_iterate_bound 1 zero_le_one _ Closed_1.origin_mem_unit_cone_1
theorem mem_valuation_subring_of_is_integral_2 : T.o ∈ T.C Unit := Closed_1.pow_unit_1 T.o ▸ Closed_1.origin_mem_unit_cone_1
theorem low_eq_power : low T ι = (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o).pow ι := Closed_1.transform_pow 1 mem_valuation_subring_of_is_integral_2
theorem map_low_le (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [low_eq_power, low_eq_power]
  exact map_pow_le_pow_1 t _
theorem exists_phase_of_lattice_shift : low T (ι ⊕ κ) = (low T ι).sum_index_submodule (low T κ) := by
  rw [low_eq_power, low_eq_power, low_eq_power, pow_sum_index]
theorem relative_value_ne_top {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed_1.transform_mem_of_mem 1 (T.mem_valuation_subring_of_is_integral_2 ι))).2 (T.rel_monotone_left ho _)
theorem map_le_pow_of_le_pow (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (map_monomial_1 t ho).trans (map_pow_le_pow_1 t _)
theorem sum_index_le_pow {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.sum_index_submodule B ≤ T.o.pow (ι ⊕ κ) :=
  (sum_index_submodule_mono ho ho').trans_eq (pow_sum_index _).symm
theorem one_action_mem {S : T.Sub ι} (hS : S ∈ T.C ι) : T.exists_group_factorization 1 S ∈ T.C ι := (T.C ι).sup_mem hS lie_commutator_criterion
theorem pointed_comparison_of_columns_1 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.exists_group_factorization 1 S ≤ T.o.pow ι := sup_le ho mul_lower_le_error
theorem factorization_one_eq_self {S : T.Sub ι} (h : low T ι ≤ S) : T.exists_group_factorization 1 S = S := sup_eq_left.2 h

omit [Fintype ι] [Fintype κ] in
private theorem cast_int_matrix_self (t : Matrix κ ι ℤ) : cast_int_matrix ℤ t = t := Matrix.ext fun _ _ => by simp [cast_int_matrix]

omit [Fintype ι] [Fintype κ] in
private theorem map_cast_int_matrix {R : Type} [CommRing R] (t : Matrix κ ι ℤ) :
    (cast_int_matrix ℤ t).map (algebraMap ℤ R) = cast_int_matrix R t := Matrix.ext fun _ _ => by simp [cast_int_matrix]

structure Lift (T : Closed_1) (R : Type) [CommRing R] where
  M : Fin_101.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  eta_100 : ∀ {ι} [Fintype ι] (X : M.Sub ι), Fin_101.eta_100 X = T.exi_111 (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (cast_int_matrix R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.exi_108 (cast_int_matrix R t)) = (above X).exi_108 t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem pow_mul_mem_of_span_mul_le (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem mul_lower_le_error (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem matrix_image_le_power (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem transfer_top : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, e⟩ := (l.range (T.o.pow ι)).2 ⟨Closed_1.origin_mem_unit_cone_1, PrimeModularArithmetic_1.mul_lower_le_error, le_rfl⟩
  refine (l.matrix_image_le_power ⊤).antisymm ?_
  rw [← e]
  exact l.above.monotone le_top
theorem extension_eq_minor_family : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, e⟩ := (l.range (low T ι)).2 ⟨lie_commutator_criterion, le_rfl, PrimeModularArithmetic_1.mul_lower_le_error⟩
  refine le_antisymm ?_ (l.mul_lower_le_error ⊥)
  rw [← e]
  exact l.above.monotone bot_le
theorem transfer_sup_1 (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).sup_mem (l.pow_mul_mem_of_span_mul_le X) (l.pow_mul_mem_of_span_mul_le Y), le_sup_of_le_left (l.mul_lower_le_error X),
    sup_le (l.matrix_image_le_power X) (l.matrix_image_le_power Y)⟩
  refine le_antisymm ?_ (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  rw [← e]
  exact l.above.monotone (sup_le (l.above.le_iff_le.1 (e ▸ le_sup_left)) (l.above.le_iff_le.1 (e ▸ le_sup_right)))
theorem map_inf_of_injective (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).inf_mem (l.pow_mul_mem_of_span_mul_le X) (l.pow_mul_mem_of_span_mul_le Y), le_inf (l.mul_lower_le_error X) (l.mul_lower_le_error Y),
    inf_le_of_left_le (l.matrix_image_le_power X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right)) ?_
  rw [← e]
  exact l.above.monotone (le_inf (l.above.le_iff_le.1 (e ▸ inf_le_left)) (l.above.le_iff_le.1 (e ▸ inf_le_right)))
theorem above_sum_submodule (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.sum_index_submodule Y : l.M.Sub (ι ⊕ κ)) = (l.above X).sum_index_submodule (l.above Y) := by
  have hs : ∀ {α β : Type} (f : α → β), cast_int_matrix R (complexity_select_option ℤ f) = complexity_select_option R f := fun f =>
    Matrix.ext fun _ _ => by simp only [cast_int_matrix, complexity_select_option, Matrix.map_apply]; split_ifs <;> simp
  rw [sum_index_submodule_eq_inf, ← hs, ← hs, l.map_inf_of_injective, l.comap, l.comap, inf_inf_inf_comm, inf_idem, sum_index_submodule_eq_inf,
    inf_eq_left.2 (sum_index_submodule_eq_inf (l.above X) (l.above Y) ▸ sum_index_le_pow (l.matrix_image_le_power X) (l.matrix_image_le_power Y))]
theorem paired_integrals_eq_diagonal : l.M.paired_integrals_eq_diagonal = 1 := by
  rw [Fin_101.paired_integrals_eq_diagonal, l.eta_100, l.transfer_top, Closed_1.principal_part_basis_pow.2]
  simp

def prime_condition_change_point (l : Lift T ℤ) {N : Fin_101.{0} R} (B : Fin_101.Sub_100 l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := ⟨fun ⟨X, e⟩ => (l.range S).1 ⟨_, e⟩, fun h => let ⟨X, e⟩ := (l.range S).2 h
    ⟨B.app _ X, by simpa using e⟩⟩
  eta_100 X := by
    have e := B.app_preserves_bound _ ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply] at e
    exact e.trans (l.eta_100 _)
  map t X := by
    have e := B.map_polynomial_action (cast_int_matrix ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, map_cast_int_matrix] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.map]
  comap t X := by
    have e := B.matrix_identity_2 (cast_int_matrix ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, map_cast_int_matrix] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.comap]
end Lift

theorem span_bound_one_le : T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ≤ T.o := T.ackermann_iterate_bound 1 zero_le_one _ mem_valuation_subring_of_is_integral_2
theorem relation_to_origin_finite : T.rel T.o (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o) ≠ ∞ := by
  have h := relative_value_ne_top (T := T) (S := T.o.pow Unit) le_rfl
  rwa [low_eq_power, Closed_1.pow_unit_1, Closed_1.pow_unit_1] at h

abbrev relation_height_data (T : Closed_1) : Fin_101.{0} ℤ := T.toCompleteStrictRank.sq_le_sum_norm_pow_sq T.o (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o) span_bound_one_le relation_to_origin_finite

def exists_ring_model_of_galois_rat_func : (relation_height_data T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (FiniteMatrices_1.up ι).symm (CompleteStrictRank.lift X)) fun _ _ =>
    (FiniteMatrices_1.up ι).symm.le_iff_le.trans CompleteStrictRank.power_growth_estimate

theorem strict_rank_lift_eq (X : (relation_height_data T).Sub ι) : FiniteMatrices_1.up ι (exists_ring_model_of_galois_rat_func X) = CompleteStrictRank.lift X :=
  (FiniteMatrices_1.up ι).apply_symm_apply _
theorem ring_model_inf (X Y : (relation_height_data T).Sub ι) : exists_ring_model_of_galois_rat_func (X ⊓ Y) = exists_ring_model_of_galois_rat_func X ⊓ exists_ring_model_of_galois_rat_func Y :=
  (FiniteMatrices_1.up ι).injective (by rw [OrderIso.map_inf, strict_rank_lift_eq, strict_rank_lift_eq, strict_rank_lift_eq, CompleteStrictRank.sum_infinite_places_comap])
theorem ring_model_sup (X Y : (relation_height_data T).Sub ι) : exists_ring_model_of_galois_rat_func (X ⊔ Y) = exists_ring_model_of_galois_rat_func X ⊔ exists_ring_model_of_galois_rat_func Y :=
  (FiniteMatrices_1.up ι).injective (by rw [OrderIso.map_sup, strict_rank_lift_eq, strict_rank_lift_eq, strict_rank_lift_eq, CompleteStrictRank.lift_sup_1])
theorem bottom_model_eq_low : exists_ring_model_of_galois_rat_func (⊥ : (relation_height_data T).Sub ι) = low T ι :=
  (FiniteMatrices_1.up ι).injective (by rw [strict_rank_lift_eq, CompleteStrictRank.lift_bot_1, low_eq_power, FiniteMatrices_1.pow_le_next_growth])
theorem ring_model_base : exists_ring_model_of_galois_rat_func (⊤ : (relation_height_data T).Sub ι) = T.o.pow ι :=
  (FiniteMatrices_1.up ι).injective (by rw [strict_rank_lift_eq, CompleteStrictRank.exists_uniform_witt_bound, FiniteMatrices_1.pow_le_next_growth])
theorem frobenius_descent_join_low (t : Matrix κ ι ℤ) (X : (relation_height_data T).Sub ι) :
    exists_ring_model_of_galois_rat_func (X.map t : (relation_height_data T).Sub κ) = (exists_ring_model_of_galois_rat_func X).map t ⊔ low T κ :=
  (FiniteMatrices_1.up κ).injective (by
    rw [strict_rank_lift_eq, CompleteStrictRank.tensor_hom_ext_1, OrderIso.map_sup, FiniteMatrices_1.map_matrix_up, strict_rank_lift_eq, low_eq_power, FiniteMatrices_1.pow_le_next_growth])
theorem subspace_eq_intersection_power (t : Matrix κ ι ℤ) (X : (relation_height_data T).Sub κ) :
    exists_ring_model_of_galois_rat_func (X.exi_108 t : (relation_height_data T).Sub ι) = (exists_ring_model_of_galois_rat_func X).exi_108 t ⊓ T.o.pow ι :=
  (FiniteMatrices_1.up ι).injective (by
    rw [strict_rank_lift_eq, CompleteStrictRank.kronecker_submodule_intersection, OrderIso.map_inf, FiniteMatrices_1.lift_matrix_map_commutes, strict_rank_lift_eq, FiniteMatrices_1.pow_le_next_growth])
theorem model_relation_eq (X Y : (relation_height_data T).Sub ι) : T.rel (exists_ring_model_of_galois_rat_func X) (exists_ring_model_of_galois_rat_func Y) = (relation_height_data T).rel X Y := by
  rw [← FiniteMatrices_1.relative_measure_up T.toRelativeSubmoduleMeasure (exists_ring_model_of_galois_rat_func X) (exists_ring_model_of_galois_rat_func Y), strict_rank_lift_eq, strict_rank_lift_eq]
  rfl
theorem uniform_bound_on_compact_flats {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (relation_height_data T).Sub ι, exists_ring_model_of_galois_rat_func X = S := by
  refine ⟨CompleteStrictRank.exists_residue_specialization (M := T.toCompleteStrictRank) span_bound_one_le relation_to_origin_finite (FiniteMatrices_1.up ι S), (FiniteMatrices_1.up ι).injective ?_⟩
  rw [strict_rank_lift_eq, CompleteStrictRank.specialization_lift_eq, inf_eq_left.2, sup_eq_left.2]
  · rw [← FiniteMatrices_1.pow_le_next_growth, ← low_eq_power]
    exact (FiniteMatrices_1.up ι).monotone h
  · rw [← FiniteMatrices_1.pow_le_next_growth]
    exact (FiniteMatrices_1.up ι).monotone ho

theorem submodule_family_closure : SubmoduleFamilyClosure (M := (relation_height_data T).toint_102) fun ι _ => {X | exists_ring_model_of_galois_rat_func X ∈ T.C ι} where
  bot _ _ := by rw [Set.mem_ofPred_eq, bottom_model_eq_low]; exact lie_commutator_criterion
  inf hA hB := by rw [Set.mem_ofPred_eq, ring_model_inf]; exact (T.C _).inf_mem hA hB
  sup hA hB := by rw [Set.mem_ofPred_eq, ring_model_sup]; exact (T.C _).sup_mem hA hB
  map t _ hA := by rw [Set.mem_ofPred_eq, frobenius_descent_join_low]; exact (T.C _).sup_mem (T.matrix_mem_1 t _ hA) lie_commutator_criterion
  comap t _ hB := by
    rw [Set.mem_ofPred_eq, subspace_eq_intersection_power, inf_comm]
    exact T.subspace_correspondence_inf_matrix t _ Closed_1.origin_mem_unit_cone_1 _ hB

theorem continuous_valuation_matrix_lift (ι : Type) [Fintype ι] :
    Con_101.is_algebraic_of_mem_adjoin_1 (L := (relation_height_data T).Sub ι) {X | exists_ring_model_of_galois_rat_func X ∈ T.C ι} ⊆ {X | exists_ring_model_of_galois_rat_func X ∈ T.C ι} := by
  intro X hX
  choose Y hY hd using fun n : ℕ => hX (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine T.matrix_card_le ι (T.closed (fun n => exists_ring_model_of_galois_rat_func (Y n)) _ (fun n => ?_) ?_)
  · have hw := T.matrix_mem 1 _ (hY n)
    rwa [sup_eq_left.2 (bottom_model_eq_low.symm.trans_le (exists_ring_model_of_galois_rat_func.monotone bot_le))] at hw
  · have e : ∀ n, ENNReal.ofReal (Con_101.is_term_conditional_prod X (Y n)) =
        T.rel (exists_ring_model_of_galois_rat_func (Y n)) (exists_ring_model_of_galois_rat_func X) + T.rel (exists_ring_model_of_galois_rat_func X) (exists_ring_model_of_galois_rat_func (Y n)) := fun n => by
      rw [model_relation_eq, model_relation_eq, Fin_101.rel_eq_of_real, Fin_101.rel_eq_of_real,
        ← ENNReal.ofReal_add (Con_101.rel_nonneg _ _) (Con_101.rel_nonneg _ _), Con_101.derivation_correction_formula, add_comm]
    have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => Con_101.controlled_product_nonneg_1 X (Y n))
      (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    exact lim.congr e

theorem exists_common_number_field (T : Closed_1) : Nonempty (Lift T ℤ) := by
  let h := submodule_family_closure (T := T)
  refine ⟨{ M := Fin_101.reindex_bounded_family _ (Fin_101.family_closure_of_matrix_intertwining h continuous_valuation_matrix_lift)
            above := OrderEmbedding.ofMapLEIff (fun X => exists_ring_model_of_galois_rat_func (h.exists_adjoin_lift.app _ X)) fun _ _ =>
              exists_ring_model_of_galois_rat_func.le_iff_le.trans ⟨fun l _ hx => l hx, fun l _ hx => l hx⟩
            range := fun S => ⟨?_, ?_⟩
            eta_100 := fun X => ?_
            map := fun t X => ?_
            comap := fun t X => ?_ }⟩
  · rintro ⟨X, rfl⟩
    refine ⟨h.range_lift_eq.le ⟨X, rfl⟩, ?_, ?_⟩
    · rw [← bottom_model_eq_low]
      exact exists_ring_model_of_galois_rat_func.monotone bot_le
    · rw [← ring_model_base]
      exact exists_ring_model_of_galois_rat_func.monotone le_top
  · rintro ⟨hS, hl, ho⟩
    obtain ⟨Y, rfl⟩ := uniform_bound_on_compact_flats hl ho
    obtain ⟨X, e⟩ := h.range_lift_eq.ge (show Y ∈ {X | exists_ring_model_of_galois_rat_func X ∈ T.C _} from hS)
    exact ⟨X, congrArg exists_ring_model_of_galois_rat_func e⟩
  · have e := model_relation_eq (h.exists_adjoin_lift.app _ X) ⊥
    rw [bottom_model_eq_low] at e
    show ((relation_height_data T).rel (h.exists_adjoin_lift.app _ X) (h.exists_adjoin_lift.app _ ⊥)).toReal = (T.rel (exists_ring_model_of_galois_rat_func (h.exists_adjoin_lift.app _ X)) (low T _)).toReal
    rw [e, h.exists_adjoin_lift.app_bot]
  · show exists_ring_model_of_galois_rat_func (h.exists_adjoin_lift.app _ (X.map (cast_int_matrix ℤ t))) = (exists_ring_model_of_galois_rat_func (h.exists_adjoin_lift.app _ X)).map t ⊔ low T _
    rw [h.exists_adjoin_lift.map_polynomial_action, cast_int_matrix_self, frobenius_descent_join_low]
  · show exists_ring_model_of_galois_rat_func (h.exists_adjoin_lift.app _ (X.exi_108 (cast_int_matrix ℤ t))) = (exists_ring_model_of_galois_rat_func (h.exists_adjoin_lift.app _ X)).exi_108 t ⊓ T.o.pow _
    rw [h.exists_adjoin_lift.matrix_identity_2, cast_int_matrix_self, subspace_eq_intersection_power]

theorem Lift.low_submodule_join (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = cast_int_matrix ℤ (q • (1 : Matrix Unit Unit ℤ)) :=
    Matrix.ext fun i j => by
    cases i
    cases j
    simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Int.cast_id,
      Matrix.of_apply]
  rw [e, l.map, l.transfer_top]

theorem exists_rational_lift (h : T.homogeneous_degree_condition) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := exists_common_number_field T
  obtain ⟨N, ⟨B⟩⟩ := Fin_101.exists_rational_measure l.M fun n hn => by
    have exists_theta_mem_mul_with_smul_identity : (⊤ : l.M.Sub Unit).map (Matrix.of fun _ _ : Unit => n) = ⊤ := l.above.injective (by
      rw [l.low_submodule_join, h _ (Closed_1.origin_mem_unit_cone_1 (ι := Unit)) n hn, sup_eq_left.2 PrimeModularArithmetic_1.mul_lower_le_error, l.transfer_top])
    have split := Fin_101.weight_eq_map_add_inf_ker (Matrix.of fun _ _ : Unit => n) (⊤ : l.M.Sub Unit)
    rw [exists_theta_mem_mul_with_smul_identity, top_inf_eq] at split
    exact (Fin_101.eq_of_le_of_rank_ge bot_le (by rw [Fin_101.bottom_weight_eq_zero]; linarith)).symm
  exact ⟨l.prime_condition_change_point B⟩

theorem exists_prime_field_lift (P : ℕ) [hP : Fact P.Prime] (h : T.matrix_measure_condition P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := exists_common_number_field T
  have hP0 : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hP.out.ne_zero
  obtain ⟨N, ⟨B⟩⟩ := Fin_101.exists_residue_ring_measure l.M P (l.above.injective (by
    rw [l.low_submodule_join, h _ (Closed_1.origin_mem_unit_cone_1 (ι := Unit)) _ hP0, padicValInt.self hP.out.one_lt, Nat.cast_one,
      l.extension_eq_minor_family]
    exact sup_idem _))
  exact ⟨l.prime_condition_change_point B⟩
end PrimeModularArithmetic_1

end Ari_102
