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
theorem mem_valuation_subring_of_is_integral_2 : T.o ∈ T.C Unit := pow_unit_1 T.o ▸ Closed_1.origin_mem_unit_cone_1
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
    S.sum_index_submodule B ≤ T.o.pow (ι ⊕ κ) := (sum_index_submodule_mono ho ho').trans (pow_sum_index _).ge
theorem one_action_mem {S : T.Sub ι} (hS : S ∈ T.C ι) : T.exists_group_factorization 1 S ∈ T.C ι := (T.C ι).sup_mem hS lie_commutator_criterion
theorem pointed_comparison_of_columns_1 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.exists_group_factorization 1 S ≤ T.o.pow ι := sup_le ho mul_lower_le_error
theorem factorization_one_eq_self {S : T.Sub ι} (h : low T ι ≤ S) : T.exists_group_factorization 1 S = S := sup_eq_left.2 h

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
  obtain ⟨X, hX⟩ := (l.range (T.o.pow ι)).2 ⟨Closed_1.origin_mem_unit_cone_1, PrimeModularArithmetic_1.mul_lower_le_error, le_rfl⟩
  exact le_antisymm (l.matrix_image_le_power ⊤) (hX ▸ l.above.monotone le_top)
theorem extension_eq_minor_family : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, hX⟩ := (l.range (low T ι)).2 ⟨lie_commutator_criterion, le_rfl, PrimeModularArithmetic_1.mul_lower_le_error⟩
  exact le_antisymm (hX ▸ l.above.monotone bot_le) (l.mul_lower_le_error ⊥)
theorem transfer_sup_1 (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, int_109⟩ := (l.range (l.above X ⊔ l.above Y)).2
    ⟨(T.C ι).sup_mem (l.pow_mul_mem_of_span_mul_le X) (l.pow_mul_mem_of_span_mul_le Y), le_sup_of_le_left (l.mul_lower_le_error X), sup_le (l.matrix_image_le_power X) (l.matrix_image_le_power Y)⟩
  refine le_antisymm (int_109 ▸ l.above.monotone (sup_le ?_ ?_))
    (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  exacts [l.above.le_iff_le.1 (int_109 ▸ le_sup_left), l.above.le_iff_le.1 (int_109 ▸ le_sup_right)]
theorem map_inf_of_injective (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, int_109⟩ := (l.range (l.above X ⊓ l.above Y)).2
    ⟨(T.C ι).inf_mem (l.pow_mul_mem_of_span_mul_le X) (l.pow_mul_mem_of_span_mul_le Y), le_inf (l.mul_lower_le_error X) (l.mul_lower_le_error Y), inf_le_of_left_le (l.matrix_image_le_power X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right))
    (int_109 ▸ l.above.monotone (le_inf ?_ ?_))
  exacts [l.above.le_iff_le.1 (int_109 ▸ inf_le_left), l.above.le_iff_le.1 (int_109 ▸ inf_le_right)]
theorem above_sum_submodule (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.sum_index_submodule Y : l.M.Sub (ι ⊕ κ)) = (l.above X).sum_index_submodule (l.above Y) := by
  have cast : ∀ {α β : Type} (f : α → β), complexity_select_option R f = cast_int_matrix R (complexity_select_option ℤ f) := fun f =>
    (modular_condition_map (Int.castRingHom R) f).symm
  rw [sum_index_submodule_eq_inf, map_inf_of_injective, cast, cast, l.comap, l.comap, ← inf_inf_distrib_right, ← sum_index_submodule_eq_inf,
    inf_eq_left.2 (sum_index_le_pow (l.matrix_image_le_power X) (l.matrix_image_le_power Y))]
theorem paired_integrals_eq_diagonal : l.M.paired_integrals_eq_diagonal = 1 := by
  rw [Fin_101.paired_integrals_eq_diagonal, l.eta_100, transfer_top, Closed_1.principal_part_basis_pow.2, Fintype.card_unit, Nat.cast_one]

def prime_condition_change_point (l : Lift T ℤ) {N : Fin_101.{0} R} (B : Fin_101.Sub_100 l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := (B.app _).symm.surjective.exists.symm.trans (l.range S)
  eta_100 X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    simpa [B.app_preserves_bound] using l.eta_100 A
  map t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.map (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).map t ⊔ _
    rw [← B.map_polynomial_action, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.map t A
  comap t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.exi_108 (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).exi_108 t ⊓ _
    rw [← B.matrix_identity_2, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.comap t A
end Lift

theorem span_bound_one_le : T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ≤ T.o := T.ackermann_iterate_bound 1 zero_le_one _ mem_valuation_subring_of_is_integral_2
theorem relation_to_origin_finite : T.rel T.o (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o) ≠ ∞ := by
  simpa only [low, pow_unit_1] using relative_value_ne_top (le_refl (T.o.pow Unit))

abbrev relation_height_data (T : Closed_1) : Fin_101.{0} ℤ := T.toCompleteStrictRank.sq_le_sum_norm_pow_sq T.o (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o) span_bound_one_le relation_to_origin_finite

def exists_ring_model_of_galois_rat_func : (relation_height_data T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (FiniteMatrices_1.up ι).symm (CompleteStrictRank.lift X)) fun _ _ =>
    (FiniteMatrices_1.up ι).symm.le_iff_le.trans CompleteStrictRank.power_growth_estimate

theorem strict_rank_lift_eq (X : (relation_height_data T).Sub ι) : FiniteMatrices_1.up ι (exists_ring_model_of_galois_rat_func X) = CompleteStrictRank.lift X := (FiniteMatrices_1.up ι).apply_symm_apply _
theorem ring_model_inf (X Y : (relation_height_data T).Sub ι) : exists_ring_model_of_galois_rat_func (X ⊓ Y) = exists_ring_model_of_galois_rat_func X ⊓ exists_ring_model_of_galois_rat_func Y :=
  (congrArg (FiniteMatrices_1.up ι).symm (CompleteStrictRank.sum_infinite_places_comap X Y)).trans ((FiniteMatrices_1.up ι).symm.map_inf _ _)
theorem ring_model_sup (X Y : (relation_height_data T).Sub ι) : exists_ring_model_of_galois_rat_func (X ⊔ Y) = exists_ring_model_of_galois_rat_func X ⊔ exists_ring_model_of_galois_rat_func Y :=
  (congrArg (FiniteMatrices_1.up ι).symm (CompleteStrictRank.lift_sup_1 X Y)).trans ((FiniteMatrices_1.up ι).symm.map_sup _ _)
theorem bottom_model_eq_low : exists_ring_model_of_galois_rat_func (⊥ : (relation_height_data T).Sub ι) = low T ι :=
  (FiniteMatrices_1.up ι).symm_apply_eq.2 <| CompleteStrictRank.lift_bot_1.trans <| by rw [low_eq_power, FiniteMatrices_1.pow_le_next_growth]
theorem ring_model_base : exists_ring_model_of_galois_rat_func (⊤ : (relation_height_data T).Sub ι) = T.o.pow ι :=
  (FiniteMatrices_1.up ι).symm_apply_eq.2 <| CompleteStrictRank.exists_uniform_witt_bound.trans <| by rw [FiniteMatrices_1.pow_le_next_growth]
theorem frobenius_descent_join_low (t : Matrix κ ι ℤ) (X : (relation_height_data T).Sub ι) :
    exists_ring_model_of_galois_rat_func (X.map t : (relation_height_data T).Sub κ) = (exists_ring_model_of_galois_rat_func X).map t ⊔ low T κ :=
  (FiniteMatrices_1.up κ).symm_apply_eq.2 <| (CompleteStrictRank.tensor_hom_ext_1 t X).trans <| by
    rw [OrderIso.map_sup, FiniteMatrices_1.map_matrix_up, low_eq_power, FiniteMatrices_1.pow_le_next_growth, strict_rank_lift_eq]
theorem subspace_eq_intersection_power (t : Matrix κ ι ℤ) (X : (relation_height_data T).Sub κ) :
    exists_ring_model_of_galois_rat_func (X.exi_108 t : (relation_height_data T).Sub ι) = (exists_ring_model_of_galois_rat_func X).exi_108 t ⊓ T.o.pow ι :=
  (FiniteMatrices_1.up ι).symm_apply_eq.2 <| (CompleteStrictRank.kronecker_submodule_intersection t X).trans <| by
    rw [OrderIso.map_inf, FiniteMatrices_1.lift_matrix_map_commutes, FiniteMatrices_1.pow_le_next_growth, strict_rank_lift_eq]
theorem model_relation_eq (X Y : (relation_height_data T).Sub ι) : T.rel (exists_ring_model_of_galois_rat_func X) (exists_ring_model_of_galois_rat_func Y) = (relation_height_data T).rel X Y := by
  rw [← FiniteMatrices_1.relative_measure_up T.toRelativeSubmoduleMeasure, strict_rank_lift_eq, strict_rank_lift_eq]
  rfl
theorem uniform_bound_on_compact_flats {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (relation_height_data T).Sub ι, exists_ring_model_of_galois_rat_func X = S :=
  ⟨CompleteStrictRank.exists_residue_specialization span_bound_one_le relation_to_origin_finite (FiniteMatrices_1.up ι S), (FiniteMatrices_1.up ι).symm_apply_eq.2 <| (FiniteMatrices_1.product_index_induced_up span_bound_one_le S).trans <|
    by rw [inf_eq_left.2 ho, ← low_eq_power, sup_eq_left.2 h]⟩

private theorem add_subgroup_mem_of_eq {S S' : T.Sub ι} (e : S = S') (h : S' ∈ T.C ι) : S ∈ T.C ι := e ▸ h

theorem submodule_family_closure : SubmoduleFamilyClosure (M := (relation_height_data T).toint_102) fun ι _ => {X | exists_ring_model_of_galois_rat_func X ∈ T.C ι} where
  bot _ _ := add_subgroup_mem_of_eq bottom_model_eq_low lie_commutator_criterion
  inf {ι} _ X Y hX hY := add_subgroup_mem_of_eq (ring_model_inf X Y) ((T.C ι).inf_mem hX hY)
  sup {ι} _ X Y hX hY := add_subgroup_mem_of_eq (ring_model_sup X Y) ((T.C ι).sup_mem hX hY)
  map {_ κ} _ _ t X hX := add_subgroup_mem_of_eq (frobenius_descent_join_low t X) ((T.C κ).sup_mem (T.matrix_mem_1 t _ hX) lie_commutator_criterion)
  comap t X hX :=
    add_subgroup_mem_of_eq ((subspace_eq_intersection_power t X).trans (inf_comm _ _)) (T.subspace_correspondence_inf_matrix t _ Closed_1.origin_mem_unit_cone_1 _ hX)

theorem continuous_valuation_matrix_lift (ι : Type) [Fintype ι] :
    Con_101.is_algebraic_of_mem_adjoin_1 (L := (relation_height_data T).Sub ι) {X | exists_ring_model_of_galois_rat_func X ∈ T.C ι} ⊆ {X | exists_ring_model_of_galois_rat_func X ∈ T.C ι} := by
  intro X hX
  choose Y hY d using fun n : ℕ => hX (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine T.matrix_card_le ι (T.closed (fun n => exists_ring_model_of_galois_rat_func (Y n)) _ (fun n => ?_) ?_)
  · have h := T.matrix_mem 1 _ (hY n)
    rwa [sup_eq_left.2 (bottom_model_eq_low.ge.trans (exists_ring_model_of_galois_rat_func.monotone bot_le))] at h
  · have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => Con_101.controlled_product_nonneg_1 X (Y n)) (fun n => (d n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    refine lim.congr fun n => ?_
    rw [model_relation_eq, model_relation_eq, Fin_101.rel_eq_of_real, Fin_101.rel_eq_of_real, Con_101.controlled_product_with_indicator_comm, Con_101.derivation_correction_formula,
      ENNReal.ofReal_add (Con_101.rel_nonneg ..) (Con_101.rel_nonneg ..)]

theorem exists_common_number_field (T : Closed_1) : Nonempty (Lift T ℤ) := by
  refine ⟨Fin_101.reindex_bounded_family _ (Fin_101.family_closure_of_matrix_intertwining submodule_family_closure continuous_valuation_matrix_lift), fun {ι} _ => OrderEmbedding.ofMapLEIff
    (fun X => exists_ring_model_of_galois_rat_func (submodule_family_closure.exists_adjoin_lift.app ι X)) fun _ _ => exists_ring_model_of_galois_rat_func.le_iff_le, fun {ι} _ S => ⟨?_, fun ⟨hS, h, ho⟩ => ?_⟩,
    fun X => ?_, fun t X => frobenius_descent_join_low t (submodule_family_closure.exists_adjoin_lift.app _ X), fun t X => subspace_eq_intersection_power t (submodule_family_closure.exists_adjoin_lift.app _ X)⟩
  · rintro ⟨X, rfl⟩
    exact ⟨submodule_family_closure.range_lift_eq.le ⟨X, rfl⟩, bottom_model_eq_low.ge.trans (exists_ring_model_of_galois_rat_func.monotone bot_le),
      (exists_ring_model_of_galois_rat_func.monotone le_top).trans ring_model_base.le⟩
  · obtain ⟨X, rfl⟩ := uniform_bound_on_compact_flats h ho
    obtain ⟨Y, rfl⟩ := submodule_family_closure.range_lift_eq.ge (show X ∈ {X | exists_ring_model_of_galois_rat_func X ∈ T.C ι} from hS)
    exact ⟨Y, rfl⟩
  · rw [Closed_1.exi_111, ← low, ← bottom_model_eq_low]
    exact congrArg ENNReal.toReal (model_relation_eq _ _).symm

theorem Lift.low_submodule_join (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = q • (1 : Matrix Unit Unit ℤ) := by ext; simp
  rw [e, ← l.transfer_top]
  exact l.map _ ⊤

theorem exists_rational_lift (h : T.homogeneous_degree_condition) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := exists_common_number_field T
  obtain ⟨N, ⟨B⟩⟩ := Fin_101.exists_rational_measure l.M fun q hq => by
    have exists_theta_mem_mul_with_smul_identity : Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit) = ⊤ := l.above.injective <| by
      rw [l.low_submodule_join, h _ Closed_1.origin_mem_unit_cone_1 q hq, l.transfer_top, sup_eq_left.2 mul_lower_le_error]
    have e := Fin_101.weight_eq_map_add_inf_ker (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit)
    rw [exists_theta_mem_mul_with_smul_identity, top_inf_eq, left_eq_add] at e
    exact (Fin_101.eq_of_le_of_rank_ge bot_le (e.trans Fin_101.bottom_weight_eq_zero.symm).le).symm
  exact ⟨l.prime_condition_change_point B⟩

theorem exists_prime_field_lift (P : ℕ) [hP : Fact P.Prime] (h : T.matrix_measure_condition P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := exists_common_number_field T
  obtain ⟨N, ⟨B⟩⟩ := Fin_101.exists_residue_ring_measure l.M P <| l.above.injective <| by
    rw [l.low_submodule_join, h _ Closed_1.origin_mem_unit_cone_1 P (Int.natCast_ne_zero.2 hP.out.ne_zero), padicValInt_self, Nat.cast_one,
      l.extension_eq_minor_family, sup_idem]
  exact ⟨l.prime_condition_change_point B⟩
end PrimeModularArithmetic_1

end Ari_102
