module
public import P.BasePreservingActionOnLattice_M68326

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 com_125.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]


namespace PrimeIdealTheory

variable {B : PrimeIdealModel 𝔽 O M P 𝔓}

def prime_ideal_rank_lift (l : PrimeIdealRankExtension B) : PrimeModularArithmetic_1.Lift B.T O where
  M := l.N
  above := l.above
  range := l.range
  eta_100 := l.eta_100
  map t X := by
    have h := l.map (toPol_101 t) X
    have h2 : B.frobenius_descent_of_stable (toPol_101 t) (l.above X) = (l.above X).map t := by
      unfold PrimeIdealModel.frobenius_descent_of_stable; rw [B.iso_map, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h
  comap t X := by
    have h := l.comap (toPol_101 t) X
    have h2 : B.eventually_distance_bound_of_rationality (toPol_101 t) (l.above X) = (l.above X).exi_108 t := by
      unfold PrimeIdealModel.eventually_distance_bound_of_rationality; rw [B.integer_matrix_compat, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h

theorem above_eq_factorization (l : PrimeIdealRankExtension B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    ∃ X : l.N.Sub κ, l.above X = B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S) := by
  have hp := (B.prime_congruence_1 S).1
  exact (l.range _).2 ⟨PrimeModularArithmetic_1.one_action_mem hp.1, le_sup_right, PrimeModularArithmetic_1.pointed_comparison_of_columns_1 hp.2.1⟩

def exists_real_separating_element (l : PrimeIdealRankExtension B) {κ : Type} [Fintype κ] (S : M.Sub κ) : l.N.Sub κ :=
  Classical.choose (above_eq_factorization l S)

theorem complement_factorization_eq (l : PrimeIdealRankExtension B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    l.above (exists_real_separating_element l S) = B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S) :=
  Classical.choose_spec (above_eq_factorization l S)

theorem separating_element_eq_of_bounds (l : PrimeIdealRankExtension B) {κ : Type} [Fintype κ] {S : M.Sub κ} {X : l.N.Sub κ}
    (h : l.above X = B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S)) : exists_real_separating_element l S = X :=
  l.above.injective ((complement_factorization_eq l S).trans h.symm)

theorem monotone_rank_extension (l : PrimeIdealRankExtension B) {κ : Type} [Fintype κ] : Monotone (exists_real_separating_element l (κ := κ)) := by
  intro S S' h
  rw [← l.above.le_iff_le, complement_factorization_eq, complement_factorization_eq]
  exact sup_le_sup_right (B.disjoint_average_norm_dist_bounds.monotone h) _

theorem factorization_height_eq_minor {κ : Type} [Fintype κ] (A : B.T.Sub κ) : B.T.exi_111 (B.T.exists_group_factorization 1 A) = B.T.exi_111 A := by
  unfold Closed_1.exi_111 Closed_1.exists_group_factorization
  rw [RelativeSubmoduleMeasure.rel_sup_right_1]

theorem relative_rank_eq_sup_sub {R' : Type} [CommRing R'] {N : Fin_101.{0} R'} {κ : Type} [Fintype κ] (X Y : N.Sub κ) :
    N.rel X Y = ENNReal.ofReal (Fin_101.eta_100 (X ⊔ Y) - Fin_101.eta_100 Y) := by
  rw [Fin_101.rel_eq_of_real, Con_101.rel_eq_val_sup_sub, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier]

theorem rel_above (l : PrimeIdealRankExtension B) {κ : Type} [Fintype κ] (X Y : l.N.Sub κ) :
    l.N.rel X Y = B.T.rel (l.above X) (l.above Y) := by
  have hs : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := (prime_ideal_rank_lift l).transfer_sup_1 X Y
  have hY : PrimeModularArithmetic_1.low B.T κ ≤ l.above Y := (prime_ideal_rank_lift l).mul_lower_le_error Y
  have h_loc_9544 : l.above X ≤ B.T.o.pow κ := (prime_ideal_rank_lift l).matrix_image_le_power X
  have h_loc_23669 : l.above Y ≤ B.T.o.pow κ := (prime_ideal_rank_lift l).matrix_image_le_power Y
  have hXY : l.above Y ≤ l.above X ⊔ l.above Y := le_sup_right
  have log_height_add_le_of_finrank_le := B.T.rel_add hY hXY
  have hne1 : B.T.rel (l.above X ⊔ l.above Y) (l.above Y) ≠ ⊤ :=
    ne_top_of_le_ne_top (PrimeModularArithmetic_1.relative_value_ne_top (sup_le h_loc_9544 h_loc_23669))
      (RelativeSubmoduleMeasure.rel_antitone_right_1 _ _ hY)
  have hne2 : B.T.rel (l.above Y) (PrimeModularArithmetic_1.low B.T κ) ≠ ⊤ :=
    PrimeModularArithmetic_1.relative_value_ne_top h_loc_23669
  rw [relative_rank_eq_sup_sub, l.eta_100, l.eta_100, hs]
  unfold Closed_1.exi_111
  change ENNReal.ofReal ((B.T.rel (l.above X ⊔ l.above Y) (PrimeModularArithmetic_1.low B.T κ)).toReal -
    (B.T.rel (l.above Y) (PrimeModularArithmetic_1.low B.T κ)).toReal) = _
  rw [log_height_add_le_of_finrank_le, ENNReal.toReal_add hne1 hne2, add_sub_cancel_right, ENNReal.ofReal_toReal hne1, RelativeSubmoduleMeasure.rel_sup_right_1]

theorem rank_preserving_join_map {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {N₁ : Fin_101.{0} R₁} {N₂ : Fin_101.{0} R₂}
    {κ : Type} [Fintype κ] (f : N₁.Sub κ → N₂.Sub κ) (hs : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y)
    (hl : ∀ X, Fin_101.eta_100 (f X) = Fin_101.eta_100 X) (X Y : N₁.Sub κ) : N₂.rel (f X) (f Y) = N₁.rel X Y := by
  rw [relative_rank_eq_sup_sub, relative_rank_eq_sup_sub, ← hs, hl, hl]

theorem algebraic_over_residue_field (hP : ((P : ℕ) : O) ∈ 𝔓) [𝔓.IsMaximal] (ι' : O ⧸ 𝔓 →+* prime_field_alg_closure P) :
    @Algebra.IsAlgebraic (O ⧸ 𝔓) (prime_field_alg_closure P) _ _ ι'.toAlgebra := by
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  letI : Algebra (O ⧸ 𝔓) (prime_field_alg_closure P) := ι'.toAlgebra
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : CharP (O ⧸ 𝔓) P := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]; exact hP)
  letI := ZMod.algebra (O ⧸ 𝔓) P
  haveI : IsScalarTower (ZMod P) (O ⧸ 𝔓) (prime_field_alg_closure P) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ZMod P) (L := O ⧸ 𝔓) (A := prime_field_alg_closure P)

theorem order_equiv_product {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂] {N₁ : Fin_101.{0} R₁}
    {N₂ : Fin_101.{0} R₂} (e : Fin_101.Sub_100 N₁ N₂) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : N₁.Sub κ)
    (Y : N₁.Sub κ') : e.app _ (X.sum_index_submodule Y) = (e.app κ X).sum_index_submodule (e.app κ' Y) := by
  rw [int_102.Sub.sum_index_submodule_eq_inf, int_102.Sub.sum_index_submodule_eq_inf, OrderIso.map_inf, e.matrix_identity_2, e.matrix_identity_2]
  congr 2 <;> ext i j <;> simp [complexity_select_option]

end PrimeIdealTheory

theorem valuation_specialization_of_injective (B : PrimeIdealModel 𝔽 O M P 𝔓) (ι : O →+* prime_field_alg_closure P) (exists_det_difference_representation : RingHom.ker ι = 𝔓) [𝔓.IsMaximal]
    (a : B.T.AdmissibleSubobjectAction Γ) (scaled_different_family : Fin_101.AdmissibleSubobjectAction Γ M)
    (h_loc_16210 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), a.app g (B.disjoint_average_norm_dist_bounds S) = B.disjoint_average_norm_dist_bounds ((scaled_different_family.hom g).app κ S))
    (pri_108 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.frobenius_descent_of_stable t S) = B.frobenius_descent_of_stable t (a.app g S)) :
    ∃ (R : Fin_101.{0} (prime_field_alg_closure P)) (Z : GradedCoefficientSystem B ι R) (degree_factor : Fin_101.AdmissibleSubobjectAction Γ R),
      ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), Z.red ((scaled_different_family.hom g).app κ S) = (degree_factor.hom g).app κ (Z.red S) := by
  classical
  obtain ⟨l⟩ := nonempty_prime_ideal_rank_extension B
  obtain ⟨N', ⟨e⟩⟩ := exists_quotient_order_equiv (𝔓 := 𝔓) l.N l.map_coefficients_of_algebra_compatibility
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have hmem : ∀ a ∈ 𝔓, ι a = 0 := fun a ha => by rw [← RingHom.mem_ker, exists_det_difference_representation]; exact ha
  let ι' : O ⧸ 𝔓 →+* prime_field_alg_closure P := Ideal.Quotient.lift 𝔓 ι hmem
  letI : Algebra (O ⧸ 𝔓) (prime_field_alg_closure P) := ι'.toAlgebra
  have hP : ((P : ℕ) : O) ∈ 𝔓 := exists_det_difference_representation ▸ com_125.Field.prime_mem_ker ι
  haveI : Algebra.IsAlgebraic (O ⧸ 𝔓) (prime_field_alg_closure P) := PrimeIdealTheory.algebraic_over_residue_field hP ι'
  obtain ⟨R, ⟨eval_eq_zero_of_aeval_eq_zero_of_indep⟩⟩ := Fin_101.exists_finite_rank_base_change (K := O ⧸ 𝔓) (K' := prime_field_alg_closure P) N'
  obtain ⟨theta_conjugation_inverse_matrix, haN⟩ := l.base_preserving_action_on_lattice a pri_108
  obtain ⟨h_arg_629, h_loc_21566⟩ := exists_equivariant_subspace_map_1 e theta_conjugation_inverse_matrix
  obtain ⟨degree_factor, h_mem_925⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep.base_preserving_action_on_lattice h_arg_629
  have hcomp : ∀ {κ κ' : Type} (t : Matrix κ' κ O),
      (t.map (algebraMap O (O ⧸ 𝔓))).map (algebraMap (O ⧸ 𝔓) (prime_field_alg_closure P)) = t.map ι := by
    intro κ κ' t
    rw [Matrix.map_map]
    congr 1
  have h_loc_23730 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A C : B.T.Sub κ),
      B.frobenius_descent_of_stable t (A ⊔ C) = B.frobenius_descent_of_stable t A ⊔ B.frobenius_descent_of_stable t C := by
    intro κ κ' _ _ t A C
    unfold PrimeIdealModel.frobenius_descent_of_stable
    rw [OrderIso.map_sup, int_102.Sub.subspace_correspondence_map_sup, OrderIso.map_sup]
  have h_loc_15997 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      B.frobenius_descent_of_stable t (PrimeModularArithmetic_1.low B.T κ) ≤ PrimeModularArithmetic_1.low B.T κ' := by
    intro κ κ' _ _ t
    have h := l.map t ⊥
    have hb : ∀ {μ : Type} [Fintype μ], l.above (⊥ : l.N.Sub μ) = PrimeModularArithmetic_1.low B.T μ :=
      fun {μ} _ => (PrimeIdealTheory.prime_ideal_rank_lift l).extension_eq_minor_family
    rw [int_102.Sub.map_bot_1, hb, hb] at h
    exact h ▸ le_sup_left
  have h_loc_23238 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      l.above ((PrimeIdealTheory.exists_real_separating_element l S).map t) = B.frobenius_descent_of_stable t (B.disjoint_average_norm_dist_bounds S) ⊔ PrimeModularArithmetic_1.low B.T κ' := by
    intro κ κ' _ _ t S
    rw [l.map, PrimeIdealTheory.complement_factorization_eq]
    change B.frobenius_descent_of_stable t (B.disjoint_average_norm_dist_bounds S ⊔ PrimeModularArithmetic_1.low B.T κ) ⊔ _ = _
    rw [h_loc_23730, sup_assoc, sup_eq_right.2 (h_loc_15997 t)]
  have h_loc_8549 : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), Fin_101.eta_100 (eval_eq_zero_of_aeval_eq_zero_of_indep.app κ (e.app κ X)) = Fin_101.eta_100 X :=
    fun X => by rw [eval_eq_zero_of_aeval_eq_zero_of_indep.app_preserves_bound, e.app_preserves_bound]
  have hR : R.paired_integrals_eq_diagonal = 1 := by
    have h1 : eval_eq_zero_of_aeval_eq_zero_of_indep.app Unit (e.app Unit (⊤ : l.N.Sub Unit)) = ⊤ := by
      rw [OrderIso.map_top]; exact (eval_eq_zero_of_aeval_eq_zero_of_indep.app Unit).map_top'
    have h2 := h_loc_8549 (⊤ : l.N.Sub Unit)
    rw [h1] at h2
    unfold Fin_101.paired_integrals_eq_diagonal
    rw [h2]
    exact l.paired_integrals_eq_diagonal
  let red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toint_102.Sub κ := fun {κ} _ =>
    ⟨fun S => eval_eq_zero_of_aeval_eq_zero_of_indep.app κ (e.app κ (PrimeIdealTheory.exists_real_separating_element l S)),
      fun S S' h => OrderHomClass.mono (eval_eq_zero_of_aeval_eq_zero_of_indep.app κ) ((e.app κ).monotone (PrimeIdealTheory.monotone_rank_extension l h))⟩
  have h_loc_10644 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), red S = eval_eq_zero_of_aeval_eq_zero_of_indep.app κ (e.app κ (PrimeIdealTheory.exists_real_separating_element l S)) :=
    fun _ => rfl
  have h_loc_12152 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      (red S).map (t.map ι) = eval_eq_zero_of_aeval_eq_zero_of_indep.app κ' (e.app κ' ((PrimeIdealTheory.exists_real_separating_element l S).map t)) := by
    intro κ κ' _ _ t S
    rw [e.map_polynomial_action, eval_eq_zero_of_aeval_eq_zero_of_indep.map_polynomial_action, hcomp, h_loc_10644]
  have h_loc_13706 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), Fin_101.eta_100 (M := R) (red S) = Fin_101.eta_100 S := by
    intro κ _ S
    rw [h_loc_10644, h_loc_8549, l.eta_100, PrimeIdealTheory.complement_factorization_eq, PrimeIdealTheory.factorization_height_eq_minor, (B.prime_congruence_1 S).2]
  refine ⟨R,
    { ker := exists_det_difference_representation
      diagonal_eq_one_1 := hR
      red := red
      eventually_exists_bounded_ratio_multiplier_1 := h_loc_13706
      red_top := ?_
      scalar_extension_subspace_comparison := ?_
      relation_bound_map_int_matrix := ?_
      integral_matrix_action := ?_
      matrix_submodule_compatibility_3 := ?_ }, degree_factor, ?_⟩
  · by_contra h
    have hlt := Fin_101.subspace_measure_strict_mono (M := R) (lt_of_le_of_ne le_top h)
    rw [h_loc_13706] at hlt
    have h1 : Fin_101.eta_100 (⊤ : M.Sub Unit) = 1 := B.pairing_singleton_eq_integral
    have h2 : Fin_101.eta_100 (⊤ : R.Sub Unit) = 1 := hR
    linarith
  · intro κ κ' _ _ S S'
    rw [h_loc_10644, h_loc_10644, h_loc_10644, ← eval_eq_zero_of_aeval_eq_zero_of_indep.map_sum_index_submodule, ← PrimeIdealTheory.order_equiv_product]
    congr 2
    apply PrimeIdealTheory.separating_element_eq_of_bounds
    have ho : l.above (int_102.Sub.sum_index_submodule (PrimeIdealTheory.exists_real_separating_element l S) (PrimeIdealTheory.exists_real_separating_element l S')) =
        (l.above (PrimeIdealTheory.exists_real_separating_element l S)).sum_index_submodule (l.above (PrimeIdealTheory.exists_real_separating_element l S')) :=
      (PrimeIdealTheory.prime_ideal_rank_lift l).above_sum_submodule _ _
    have hw : B.T.exists_group_factorization 1 ((B.disjoint_average_norm_dist_bounds S).sum_index_submodule (B.disjoint_average_norm_dist_bounds S')) =
        (B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S)).sum_index_submodule (B.T.exists_group_factorization 1 (B.disjoint_average_norm_dist_bounds S')) := by
      show _ ⊔ PrimeModularArithmetic_1.low B.T (κ ⊕ κ') = (_ ⊔ PrimeModularArithmetic_1.low B.T κ).sum_index_submodule (_ ⊔ PrimeModularArithmetic_1.low B.T κ')
      rw [PrimeModularArithmetic_1.exists_phase_of_lattice_shift, int_102.Sub.sum_index_submodule_sup]
    rw [ho, PrimeIdealTheory.complement_factorization_eq, PrimeIdealTheory.complement_factorization_eq,
      ← hw, B.prime_comparison_eq]
  · intro κ κ' _ _ t S
    rw [h_loc_12152, h_loc_10644]
    refine OrderHomClass.mono (eval_eq_zero_of_aeval_eq_zero_of_indep.app κ') ((e.app κ').monotone ?_)
    rw [← l.above.le_iff_le, h_loc_23238, PrimeIdealTheory.complement_factorization_eq]
    exact sup_le_sup_right (B.local_subspace_map t S) _
  · intro κ κ' _ _ t S
    rw [h_loc_12152, h_loc_10644]
    rw [PrimeIdealTheory.rank_preserving_join_map (fun X => eval_eq_zero_of_aeval_eq_zero_of_indep.app κ' (e.app κ' X))
      (fun X Y => by rw [OrderIso.map_sup]; exact (eval_eq_zero_of_aeval_eq_zero_of_indep.app κ').map_sup' _ _) h_loc_8549, PrimeIdealTheory.rel_above, h_loc_23238, PrimeIdealTheory.complement_factorization_eq]
    exact RelativeSubmoduleMeasure.rel_finset_sup_le_integral _ _ _ _
  · intro κ κ' _ _ t S
    rw [h_loc_12152, h_loc_8549, l.eta_100, h_loc_23238]
    exact PrimeIdealTheory.factorization_height_eq_minor _
  · intro g κ _ S
    change eval_eq_zero_of_aeval_eq_zero_of_indep.app κ (e.app κ (PrimeIdealTheory.exists_real_separating_element l ((scaled_different_family.hom g).app κ S))) =
      (degree_factor.hom g).app κ (eval_eq_zero_of_aeval_eq_zero_of_indep.app κ (e.app κ (PrimeIdealTheory.exists_real_separating_element l S)))
    have hx : PrimeIdealTheory.exists_real_separating_element l ((scaled_different_family.hom g).app κ S) = (theta_conjugation_inverse_matrix.hom g).app κ (PrimeIdealTheory.exists_real_separating_element l S) := by
      apply PrimeIdealTheory.separating_element_eq_of_bounds
      rw [haN, PrimeIdealTheory.complement_factorization_eq]
      change a.app g (B.disjoint_average_norm_dist_bounds S ⊔ PrimeModularArithmetic_1.low B.T κ) = B.disjoint_average_norm_dist_bounds _ ⊔ PrimeModularArithmetic_1.low B.T κ
      rw [a.sup g _ (B.prime_congruence_1 S).1.1 _ PrimeModularArithmetic_1.lie_commutator_criterion, h_loc_16210, a.scaled_power_eq_sup]
    rw [hx, h_loc_21566, h_mem_925]

end ExtendedRiemannHypothesis_1.Sub_100
