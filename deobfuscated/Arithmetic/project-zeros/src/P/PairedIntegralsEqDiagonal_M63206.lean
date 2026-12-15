module
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.PairedIntegralsEqDiagonal_M88680

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 com_125.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

structure PrimeIdealRankExtension (B : PrimeIdealModel 𝔽 O M P 𝔓) where
  N : Fin_101.{0} O
  above : ∀ {κ : Type} [Fintype κ], N.Sub κ ↪o B.T.Sub κ
  range : ∀ {κ : Type} [Fintype κ] (S : B.T.Sub κ),
    (∃ X, above X = S) ↔ S ∈ B.T.C κ ∧ PrimeModularArithmetic_1.low B.T κ ≤ S ∧ S ≤ B.T.o.pow κ
  eta_100 : ∀ {κ : Type} [Fintype κ] (X : N.Sub κ), Fin_101.eta_100 X = B.T.exi_111 (above X)
  map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ),
    above (X.map t) = B.frobenius_descent_of_stable t (above X) ⊔ PrimeModularArithmetic_1.low B.T κ'
  comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ'),
    above (X.exi_108 t) = B.eventually_distance_bound_of_rationality t (above X) ⊓ B.T.o.pow κ

namespace PrimeIdealMatrices

variable (B : PrimeIdealModel 𝔽 O M P 𝔓) {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem complexity_select_option_base_change {κ ι : Type} (f : κ → ι) : complexity_select_option O f = toPol_101 (complexity_select_option ℤ f) := by
  ext k i
  simp [complexity_select_option, toPol_101, Matrix.map_apply, apply_ite]

theorem iso_pow (U : B.relative_submodule_measure_3.toint_102.Sub Unit) : B.iso ι (U.pow ι) = (B.iso Unit U).pow ι := by
  rw [int_102.Sub.weighted_pow_eq_aeval, int_102.Sub.weighted_pow_eq_aeval, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, complexity_select_option_base_change, B.integer_matrix_compat]

@[reducible] def complete_strict_rank : CompleteStrictRank.{0} O where
  toRelativeSubmoduleMeasure := B.relative_submodule_measure_3
  strict := by
    intro κ _ A A' h
    rw [← B.rel_iso] at h
    exact (B.iso κ).le_iff_le.1 (B.T.strict h)
  complete :=
    { up := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.up (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.rel_iso] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.rel_iso, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.rel_iso, OrderIso.apply_symm_apply] using h1
      down := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.down (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.rel_iso] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.rel_iso, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.rel_iso, OrderIso.apply_symm_apply] using h1 }

abbrev distinguished_submodule : B.relative_submodule_measure_3.toint_102.Sub Unit := (B.iso Unit).symm B.T.o

abbrev unit_subspace : B.relative_submodule_measure_3.toint_102.Sub Unit := (B.iso Unit).symm (B.T.exists_uniform_valuation_bound_of_is_algebraic 1 B.T.o)

theorem unit_subspace_le_distinguished : unit_subspace B ≤ distinguished_submodule B := (B.iso Unit).symm.monotone PrimeModularArithmetic_1.span_bound_one_le

theorem distinguished_rel_unit_ne_top : (complete_strict_rank B).rel (distinguished_submodule B) (unit_subspace B) ≠ ∞ := by
  show B.relative_submodule_measure_3.rel _ _ ≠ ∞
  rw [← B.rel_iso, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  exact PrimeModularArithmetic_1.relation_to_origin_finite

abbrev arithmetic_measure : Fin_101.{0} O := (complete_strict_rank B).sq_le_sum_norm_pow_sq (distinguished_submodule B) (unit_subspace B) (unit_subspace_le_distinguished B) (distinguished_rel_unit_ne_top B)

def exists_ring_model_of_galois_rat_func : (arithmetic_measure B).Sub ι ↪o B.T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => B.iso ι ((FiniteMatrices_1.up ι).symm (CompleteStrictRank.lift X)))
    fun _ _ => (B.iso ι).le_iff_le.trans ((FiniteMatrices_1.up ι).symm.le_iff_le.trans CompleteStrictRank.power_growth_estimate)

theorem matrix_lift_eq_iso (X : (arithmetic_measure B).Sub ι) :
    exists_ring_model_of_galois_rat_func B X = B.iso ι ((FiniteMatrices_1.up ι).symm (CompleteStrictRank.lift X)) := rfl

theorem bottom_model_eq_low : exists_ring_model_of_galois_rat_func B (⊥ : (arithmetic_measure B).Sub ι) = PrimeModularArithmetic_1.low B.T ι := by
  rw [matrix_lift_eq_iso, CompleteStrictRank.lift_bot_1, ← FiniteMatrices_1.pow_le_next_growth, OrderIso.symm_apply_apply, iso_pow,
    OrderIso.apply_symm_apply]
  exact PrimeModularArithmetic_1.low_eq_power.symm

theorem ring_model_base : exists_ring_model_of_galois_rat_func B (⊤ : (arithmetic_measure B).Sub ι) = B.T.o.pow ι := by
  rw [matrix_lift_eq_iso, CompleteStrictRank.exists_uniform_witt_bound, ← FiniteMatrices_1.pow_le_next_growth, OrderIso.symm_apply_apply, iso_pow,
    OrderIso.apply_symm_apply]

theorem ring_model_inf (X Y : (arithmetic_measure B).Sub ι) : exists_ring_model_of_galois_rat_func B (X ⊓ Y) = exists_ring_model_of_galois_rat_func B X ⊓ exists_ring_model_of_galois_rat_func B Y := by
  rw [matrix_lift_eq_iso, matrix_lift_eq_iso, matrix_lift_eq_iso, CompleteStrictRank.sum_infinite_places_comap, OrderIso.map_inf, OrderIso.map_inf]

theorem ring_model_sup (X Y : (arithmetic_measure B).Sub ι) : exists_ring_model_of_galois_rat_func B (X ⊔ Y) = exists_ring_model_of_galois_rat_func B X ⊔ exists_ring_model_of_galois_rat_func B Y := by
  rw [matrix_lift_eq_iso, matrix_lift_eq_iso, matrix_lift_eq_iso, CompleteStrictRank.lift_sup_1, OrderIso.map_sup, OrderIso.map_sup]

theorem frobenius_descent_join_low (t : Matrix ι' ι O) (X : (arithmetic_measure B).Sub ι) :
    exists_ring_model_of_galois_rat_func B (X.map t) = B.frobenius_descent_of_stable t (exists_ring_model_of_galois_rat_func B X) ⊔ PrimeModularArithmetic_1.low B.T ι' := by
  obtain ⟨Y, hY⟩ := (FiniteMatrices_1.up ι).surjective (CompleteStrictRank.lift X)
  rw [matrix_lift_eq_iso, matrix_lift_eq_iso, CompleteStrictRank.tensor_hom_ext_1, ← hY, ← FiniteMatrices_1.map_matrix_up, ← FiniteMatrices_1.pow_le_next_growth,
    ← OrderIso.map_sup, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_sup, iso_pow,
    OrderIso.apply_symm_apply, ← PrimeModularArithmetic_1.low_eq_power]
  simp only [PrimeIdealModel.frobenius_descent_of_stable, OrderIso.symm_apply_apply]

theorem subspace_eq_intersection_power (t : Matrix ι' ι O) (X : (arithmetic_measure B).Sub ι') :
    exists_ring_model_of_galois_rat_func B (X.exi_108 t) = B.eventually_distance_bound_of_rationality t (exists_ring_model_of_galois_rat_func B X) ⊓ B.T.o.pow ι := by
  obtain ⟨Y, hY⟩ := (FiniteMatrices_1.up ι').surjective (CompleteStrictRank.lift X)
  rw [matrix_lift_eq_iso, matrix_lift_eq_iso, CompleteStrictRank.kronecker_submodule_intersection, ← hY, ← FiniteMatrices_1.lift_matrix_map_commutes, ← FiniteMatrices_1.pow_le_next_growth,
    ← OrderIso.map_inf, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_inf, iso_pow,
    OrderIso.apply_symm_apply]
  simp only [PrimeIdealModel.eventually_distance_bound_of_rationality, OrderIso.symm_apply_apply]

theorem model_relation_eq (X Y : (arithmetic_measure B).Sub ι) : B.T.rel (exists_ring_model_of_galois_rat_func B X) (exists_ring_model_of_galois_rat_func B Y) = (arithmetic_measure B).rel X Y := by
  rw [matrix_lift_eq_iso, matrix_lift_eq_iso, B.rel_iso, CompleteStrictRank.quotient_relation_eq_lift_relation, ← FiniteMatrices_1.relative_measure_up B.relative_submodule_measure_3, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply]

theorem uniform_bound_on_compact_flats {S : B.T.Sub ι} (hei_109 : PrimeModularArithmetic_1.low B.T ι ≤ S) (ho : S ≤ B.T.o.pow ι) :
    ∃ X : (arithmetic_measure B).Sub ι, exists_ring_model_of_galois_rat_func B X = S := by
  have h1 : (unit_subspace B).pow ι ≤ (B.iso ι).symm S := by
    rw [← (B.iso ι).le_iff_le, iso_pow, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
      ← PrimeModularArithmetic_1.low_eq_power]
    exact hei_109
  have h2 : (B.iso ι).symm S ≤ (distinguished_submodule B).pow ι := by
    rw [← (B.iso ι).le_iff_le, iso_pow, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact ho
  refine ⟨CompleteStrictRank.exists_residue_specialization (unit_subspace_le_distinguished B) (distinguished_rel_unit_ne_top B) (FiniteMatrices_1.up ι ((B.iso ι).symm S)), ?_⟩
  rw [matrix_lift_eq_iso, CompleteStrictRank.specialization_lift_eq, ← FiniteMatrices_1.pow_le_next_growth, ← FiniteMatrices_1.pow_le_next_growth,
    inf_eq_left.2 ((FiniteMatrices_1.up ι).monotone h2), sup_eq_left.2 ((FiniteMatrices_1.up ι).monotone h1),
    OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]

theorem origin_pow_mem : B.T.o.pow ι ∈ B.T.C ι := B.T.matrix_card_le ι (B.T.mem_valuation_subring_of_is_integral_2 ι)

def exists_multiple_of_eigenvalue_mem (ι : Type) [Fintype ι] : Set ((arithmetic_measure B).Sub ι) := {X | exists_ring_model_of_galois_rat_func B X ∈ B.T.C ι}

theorem submodule_family_closure : int_102.SubmoduleFamilyClosure (M := (arithmetic_measure B).toint_102) (exists_multiple_of_eigenvalue_mem B) where
  bot := by
    intro κ _
    show exists_ring_model_of_galois_rat_func B (⊥ : (arithmetic_measure B).Sub κ) ∈ B.T.C κ
    rw [bottom_model_eq_low]
    exact PrimeModularArithmetic_1.lie_commutator_criterion
  inf := by
    intro κ _ X Y hX hY
    show exists_ring_model_of_galois_rat_func B (X ⊓ Y) ∈ B.T.C κ
    rw [ring_model_inf]
    exact (B.T.C κ).inf_mem hX hY
  sup := by
    intro κ _ X Y hX hY
    show exists_ring_model_of_galois_rat_func B (X ⊔ Y) ∈ B.T.C κ
    rw [ring_model_sup]
    exact (B.T.C κ).sup_mem hX hY
  map := by
    intro κ κ' _ _ t X hX
    show exists_ring_model_of_galois_rat_func B (X.map t) ∈ B.T.C κ'
    rw [frobenius_descent_join_low]
    exact (B.T.C κ').sup_mem (B.matrix_class_compat t _ hX) PrimeModularArithmetic_1.lie_commutator_criterion
  comap := by
    intro κ κ' _ _ t X hX
    show exists_ring_model_of_galois_rat_func B (X.exi_108 t) ∈ B.T.C κ
    rw [subspace_eq_intersection_power, inf_comm]
    exact B.matrix_compatibility_2 t _ (origin_pow_mem B) _ hX

theorem finite_matrix_intertwining_lift (ι : Type) [Fintype ι] : Con_101.is_algebraic_of_mem_adjoin_1 (L := (arithmetic_measure B).Sub ι) (exists_multiple_of_eigenvalue_mem B ι) ⊆ exists_multiple_of_eigenvalue_mem B ι := by
  intro X hX
  have hε : ∀ n : ℕ, ∃ Y ∈ exists_multiple_of_eigenvalue_mem B ι, Con_101.is_term_conditional_prod X Y < 1 / ((n : ℝ) + 1) := fun n =>
    hX _ Nat.one_div_pos_of_nat
  choose Y hY hd using hε
  have hL : ∀ n, exists_ring_model_of_galois_rat_func B (Y n) ∈ B.T.L ι := by
    intro n
    have h1 : PrimeModularArithmetic_1.low B.T ι ≤ exists_ring_model_of_galois_rat_func B (Y n) :=
      (bottom_model_eq_low B).symm.trans_le ((exists_ring_model_of_galois_rat_func B).monotone bot_le)
    have h2 := B.T.matrix_mem 1 (exists_ring_model_of_galois_rat_func B (Y n)) (hY n)
    rwa [sup_eq_left.2 h1] at h2
  refine B.T.matrix_card_le ι (B.T.closed (fun n => exists_ring_model_of_galois_rat_func B (Y n)) (exists_ring_model_of_galois_rat_func B X) hL ?_)
  simp only [model_relation_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) ?_ (fun _ => zero_le) (fun n => ?_)
  · simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [Fin_101.rel_eq_of_real, Fin_101.rel_eq_of_real,
      ← ENNReal.ofReal_add (Con_101.rel_nonneg _ _) (Con_101.rel_nonneg _ _), ← Con_101.derivation_correction_formula, Con_101.controlled_product_with_indicator_comm]
    exact ENNReal.ofReal_le_ofReal (hd n).le

def integral_rank_measure : Fin_101.{0} O :=
  Fin_101.reindex_bounded_family (RelativeSubmoduleMeasure.reindex_bounded_family _ _ (Fin_101.lift_relation_eq_zero_of_le (submodule_family_closure B))) (Fin_101.family_closure_of_matrix_intertwining (submodule_family_closure B) (finite_matrix_intertwining_lift B))

def subspace_order_embedding {κ : Type} [Fintype κ] : (integral_rank_measure B).Sub κ ↪o B.T.Sub κ :=
  OrderEmbedding.ofMapLEIff (fun X => exists_ring_model_of_galois_rat_func B ((submodule_family_closure B).exists_adjoin_lift.app κ X)) fun _ _ =>
    (exists_ring_model_of_galois_rat_func B).le_iff_le.trans Iff.rfl

theorem ring_model_lift_eq {κ : Type} [Fintype κ] (X : (integral_rank_measure B).Sub κ) :
    subspace_order_embedding B X = exists_ring_model_of_galois_rat_func B ((submodule_family_closure B).exists_adjoin_lift.app κ X) := rfl

end PrimeIdealMatrices

open PrimeIdealMatrices in
theorem nonempty_prime_ideal_rank_extension (B : PrimeIdealModel 𝔽 O M P 𝔓) : Nonempty (PrimeIdealRankExtension B) := by
  refine ⟨{ N := integral_rank_measure B, above := subspace_order_embedding B, range := ?_, eta_100 := ?_, map := ?_, comap := ?_ }⟩
  · intro κ _ S
    constructor
    · rintro ⟨X, rfl⟩
      have hX : (submodule_family_closure B).exists_adjoin_lift.app κ X ∈ exists_multiple_of_eigenvalue_mem B κ := by
        rw [← (submodule_family_closure B).range_lift_eq]
        exact ⟨X, rfl⟩
      refine ⟨hX, ?_, ?_⟩
      · exact (bottom_model_eq_low B).symm.trans_le ((exists_ring_model_of_galois_rat_func B).monotone bot_le)
      · exact ((exists_ring_model_of_galois_rat_func B).monotone le_top).trans_eq (ring_model_base B)
    · rintro ⟨hS, hei_109, ho⟩
      obtain ⟨X', hX'⟩ := uniform_bound_on_compact_flats B hei_109 ho
      have hmem : X' ∈ exists_multiple_of_eigenvalue_mem B κ := by
        show exists_ring_model_of_galois_rat_func B X' ∈ B.T.C κ
        rw [hX']
        exact hS
      rw [← (submodule_family_closure B).range_lift_eq] at hmem
      obtain ⟨X, rfl⟩ := hmem
      exact ⟨X, hX'⟩
  · intro κ _ X
    show ((arithmetic_measure B).rel ((submodule_family_closure B).exists_adjoin_lift.app κ X) ⊥).toReal =
      B.T.exi_111 (exists_ring_model_of_galois_rat_func B ((submodule_family_closure B).exists_adjoin_lift.app κ X))
    rw [← model_relation_eq, bottom_model_eq_low]
    rfl
  · intro κ κ' _ _ t X
    rw [ring_model_lift_eq, ring_model_lift_eq, ← frobenius_descent_join_low]
    rfl
  · intro κ κ' _ _ t X
    rw [ring_model_lift_eq, ring_model_lift_eq, ← subspace_eq_intersection_power]
    rfl

theorem PrimeIdealRankExtension.paired_integrals_eq_diagonal {B : PrimeIdealModel 𝔽 O M P 𝔓} (l : PrimeIdealRankExtension B) : l.N.paired_integrals_eq_diagonal = 1 := by
  have htop : l.above (⊤ : l.N.Sub Unit) = B.T.o.pow Unit := by
    refine le_antisymm ((l.range _).1 ⟨⊤, rfl⟩).2.2 ?_
    obtain ⟨X, hX⟩ := (l.range (B.T.o.pow Unit)).2
      ⟨PrimeIdealMatrices.origin_pow_mem B, PrimeModularArithmetic_1.mul_lower_le_error, le_rfl⟩
    rw [← hX]
    exact l.above.monotone le_top
  rw [Fin_101.paired_integrals_eq_diagonal, l.eta_100, htop, (Closed_1.principal_part_basis_pow (T := B.T) (ι := Unit)).2]
  simp

end ExtendedRiemannHypothesis_1.Sub_100
