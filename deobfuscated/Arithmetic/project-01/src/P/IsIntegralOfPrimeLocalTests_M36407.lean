import P.InvariantSiegelFamily_M72022
import P.EtaleSolution_M90835
import P.FgAdjoinAndIsTranscendenceBasis_M33594
set_option autoImplicit false

namespace ValuedFieldExtensions_3.ValuationPullbackBounds
open MvPolynomial Filter ValuedFieldExtensions_6 E291425 Matrix
noncomputable section
variable {σ : RationalUltrascale} {T ι : Type}

def exists_congruent_lift_of_small_coordinates (x : σ.I → T → base_field) (t : T) : σ.Q := ((fun i => x i t : σ.I → base_field) : σ.Q)
def function_family_condition (S : (T → σ.Q) → Prop) : Prop := ∃ c : σ.I → (T → base_field) → Prop, ∀ x, S (exists_congruent_lift_of_small_coordinates x) ↔ ∀ᶠ i in σ.U, c i (x i)
def polynomial_function_algebra (σ : RationalUltrascale) (T : Type) : Subalgebra σ.Q ((T → σ.Q) → σ.Q) where
  carrier := {f | ∃ g : σ.I → (T → base_field) → base_field, ∀ x, f (exists_congruent_lift_of_small_coordinates x) = ((fun i => g i (x i) : σ.I → base_field) : σ.Q)}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g * g', fun x => (congrArg₂ (· * ·) (a x) (b x)).trans (Germ.coe_mul _ _).symm⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun x => (congrArg₂ (· + ·) (a x) (b x)).trans (Germ.coe_add _ _).symm⟩
  algebraMap_mem' c := ⟨fun i _ => σ.rep c i, fun _ => (σ.coe_rep c).symm⟩
theorem coordinate_mem_polynomial_algebra_1 (t : T) : (fun x => x t) ∈ polynomial_function_algebra σ T := ⟨fun _ u => u t, fun _ => rfl⟩
variable {y : (T → σ.Q) → ι → σ.Q} {S S' : (T → σ.Q) → Prop}
theorem aeval_mem_polynomial_function_algebra (h : ∀ j, (fun x => y x j) ∈ polynomial_function_algebra σ T) (G : MvPolynomial ι σ.Q) : (fun x => aeval (y x) G) ∈ polynomial_function_algebra σ T :=
  (congrArg (· ∈ polynomial_function_algebra σ T) (funext fun x => map_aeval_eq (Pi.evalAlgHom σ.Q (fun _ => σ.Q) x) (fun j x => y x j) G)).mp
    (eval₂_mem (fun _ _ => (polynomial_function_algebra σ T).algebraMap_mem _) h)
theorem det_mem_polynomial_algebra [Fintype ι] [DecidableEq ι] {A : (T → σ.Q) → Matrix ι ι σ.Q} (h : ∀ l k, (fun x => A x l k) ∈ polynomial_function_algebra σ T) :
    (fun x => (A x).det) ∈ polynomial_function_algebra σ T :=
  (congrArg (· ∈ polynomial_function_algebra σ T) (funext fun x => ((Pi.evalAlgHom σ.Q (fun _ => σ.Q) x).comp (polynomial_function_algebra σ T).val).map_det _)).mp
    (of fun l k => (⟨_, h l k⟩ : polynomial_function_algebra σ T)).det.2
theorem ultrafilter_relation_transfer [Finite ι] (h : ∀ j, (fun x => y x j) ∈ polynomial_function_algebra σ T) (R : σ.I → (ι → base_field) → Prop) :
    function_family_condition fun x => ∀ᶠ i in σ.U, R i fun j => σ.rep (y x j) i := by
  choose g e using h
  exact ⟨fun i u => R i fun j => g j i u, fun x => eventually_congr ((eventually_all.2 fun j => σ.eventually_rep_eq (e j x)).mono fun i q =>
    by rw [funext q])⟩
theorem polynomial_zero_set_condition {f : (T → σ.Q) → σ.Q} (h : f ∈ polynomial_function_algebra σ T) : function_family_condition fun x => f x = 0 :=
  h.elim fun g e => ⟨fun i u => g i u = 0, fun x => (e x).congr_left.trans Germ.coe_eq⟩
theorem function_family_condition.prime_power_window_not (h : function_family_condition S) : function_family_condition fun x => ¬ S x := h.elim fun c e => ⟨fun i u => ¬ c i u, fun x =>
  (not_congr (e x)).trans Ultrafilter.eventually_not.symm⟩
theorem function_family_condition.eve_100 (h : function_family_condition S) (h' : function_family_condition S') : function_family_condition fun x => S x ∧ S' x := h.elim fun c e => h'.elim fun c' e' =>
  ⟨fun i u => c i u ∧ c' i u, fun x => (and_congr (e x) (e' x)).trans eventually_and.symm⟩
theorem function_family_condition.all [Finite ι] {S : ι → (T → σ.Q) → Prop} (h : ∀ j, function_family_condition (S j)) : function_family_condition fun x => ∀ j, S j x := by
  choose c e using h
  exact ⟨fun i u => ∀ j, c j i u, fun x => (forall_congr' fun j => e j x).trans eventually_all.symm⟩
theorem closed_condition_of_polynomial_map (D : FermionicVacuumRelations σ) {y : (T → σ.Q) → Fin (D.M + 1) → σ.Q} (h : ∀ j, (fun x => y x j) ∈ polynomial_function_algebra σ T) : function_family_condition fun x => y x ∈ D.P := by
  obtain ⟨s, e⟩ := IsNoetherian.noetherian D.I
  refine (congrArg function_family_condition (funext fun x => propext (and_congr funext_iff.not (and_congr_left' ?_)))).mpr
    ((function_family_condition.all fun j => polynomial_zero_set_condition (h j)).prime_power_window_not.eve_100 ((function_family_condition.all fun g : s => polynomial_zero_set_condition (aeval_mem_polynomial_function_algebra h g.1)).eve_100
      ((function_family_condition.all fun j => ultrafilter_relation_transfer h fun _ u => ∃ q : ℚ, u j = q).eve_100 (ultrafilter_relation_transfer h fun i u => ∃ (m n : ℕ) (c : base_field), m < n ∧
        (cont_diff_at_complex_linear_apply (D.f i))^[n] u = c • (cont_diff_at_complex_linear_apply (D.f i))^[m] u))))
  rw [← e, Submodule.span_le, Subtype.forall]
  rfl
theorem exists_common_solution_of_finite_satisfiability (sat : paired_representation_bounds_empty) {N : Type} [Countable N] [Nonempty N] {S : N → (T → σ.Q) → Prop} (h : ∀ n, function_family_condition (S n))
    (f : ∀ s : Finset N, ∃ x, ∀ n ∈ s, S n x) : ∃ x, ∀ n, S n x := by
  classical
  obtain ⟨ε, u⟩ := exists_surjective_nat N
  choose c e using h
  obtain ⟨t, q⟩ := sat σ _ (fun n => c (ε n)) fun n => by
    obtain ⟨x, q⟩ := f ((Finset.Iic n).image ε)
    rw [show x = exists_congruent_lift_of_small_coordinates fun i t => σ.rep (x t) i from funext fun t => (σ.coe_rep _).symm] at q
    exact ((eventually_all_finset _).2 fun m l => (e _ _).1 (q _ (Finset.mem_image_of_mem ε l))).mono fun i a =>
      ⟨_, fun m l => a m (Finset.mem_Iic.2 l)⟩
  exact ⟨exists_congruent_lift_of_small_coordinates t, u.forall.2 fun n => (e _ _).2 (q n)⟩
theorem adjoint_residue_eq_zero [Fintype ι] {v : ι → σ.Q} (z : ∀ i, v i ≠ 0) (h : ∀ i j, σ.recursive_weight_bound ![v i, v j] = 0) : σ.recursive_weight_bound v = 0 := by
  classical
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty ι
  · exact (congrArg _ (Subsingleton.elim _ _)).trans (σ.recursive_weight_const_eq_zero 0)
  have : ∀ s : Finset ι, ∃ (κ : Type) (_ : Fintype κ) (b : κ → σ.Q), σ.recursive_weight_bound b = 0 ∧ (∃ k, v o = b k) ∧ ∀ i ∈ s, ∃ k, v i = b k := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨Unit, inferInstance, fun _ => v o, σ.recursive_weight_const_eq_zero _, ⟨(), rfl⟩, by simp⟩
    | insert a s _ ih =>
      obtain ⟨κ, _, b, exi_122, ⟨k, e⟩, q⟩ := ih
      refine ⟨κ × Fin 2, inferInstance, (v o)⁻¹ • fun p => b p.1 * ![v a, v o] p.2, ?_, ⟨(k, 1), by simp [← e, z]⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨⟨(k, 0), by simp [← e, z]⟩, fun i m => (q i m).elim fun l u => ⟨(l, 1), ?_⟩⟩⟩
      · rw [σ.torsion_update_identity _ (inv_ne_zero (z o)), σ.product_weight_eq_add (fun c => z o (e.trans (congrFun c k))) (fun c => z a (congrFun c 0)), exi_122, h, add_zero]
      · simp [← u, mul_comm (v i), z]
  obtain ⟨κ, _, b, exi_122, -, q⟩ := this Finset.univ
  exact le_zero_iff.1 ((σ.weight_le_of_coordinate_inclusion (fun c => z o (congrFun c o)) fun i => q i (Finset.mem_univ i)).trans_eq exi_122)
theorem lie_102 {E Q : Type} [Field E] [Field Q] [Algebra E Q] [Countable E] {s : Set Q} (h : s.Countable) :
    Countable (IntermediateField.adjoin E s) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le E s).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 h.le_aleph0) le_rfl))
variable (iterated_ratio_analytic_criterion : stabilizer_index_and_conjugate_bounds) {D : PairedRepresentationBounds σ} {K : IntermediateField D.E σ.Q} {x : Fin (D.M + 1) → σ.Q}
theorem first_variable_not_mem_ideal : X 0 ∉ D.I := fun h => X_ne_zero _ (D.tendsto_of_completion_fixed.1 _ h (isHomogeneous_X _ _))
theorem GeneralPosition_1.eval_ne_zero_iff_eventually (g : GeneralPosition_1 D.I K x) : x 0 ≠ 0 := fun e => first_variable_not_mem_ideal (g _ ⟨X 0, map_X _ _⟩ 1 (isHomogeneous_X _ _) ((aeval_X _ _).trans e))
theorem GeneralPosition_1.smul (g : GeneralPosition_1 D.I K x) {c : σ.Q} (z : c ≠ 0) : GeneralPosition_1 D.I K (c • x) := fun G a e b q =>
  g G a e b ((mul_eq_zero.1 ((eval2_smul_of_is_homogeneous b c x).symm.trans q)).resolve_left (pow_ne_zero _ z))
include iterated_ratio_analytic_criterion
theorem isi_100 (m : x ∈ D.P) (z : x 0 ≠ 0) : (x 0)⁻¹ • x ∈ D.P := (iterated_ratio_analytic_criterion σ D.toFermionicVacuumRelations).1 x m _ (inv_ne_zero z)
  (((m.2.2.1 0).and (σ.submodule_limit_model_inv_1 (x 0))).mono fun _ ⟨⟨q, a⟩, b⟩ => ⟨q⁻¹, by rw [b, a, Rat.cast_inv]⟩)
theorem exists_normalized_general_position_point (sat : paired_representation_bounds_empty) (K : IntermediateField D.E σ.Q) [Countable K] : ∃ z ∈ D.P, GeneralPosition_1 D.I K z ∧ z 0 = 1 := by
  have := D.prime
  have : Countable (OrthogonalTripotentDecomposition D.M K) := Cardinal.mk_le_aleph0_iff.1
    (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let N := {p : OrthogonalTripotentDecomposition D.M K × ℕ // (map (algebraMap K σ.Q) p.1).IsHomogeneous p.2 ∧ map (algebraMap K σ.Q) p.1 ∉ D.I}
  have o : N := ⟨(X 0, 1), (isHomogeneous_X _ _).map _, by rw [map_X]; exact first_variable_not_mem_ideal⟩
  have := Nonempty.intro o
  obtain ⟨x, q⟩ := exists_common_solution_of_finite_satisfiability sat (S := fun (p : N) x => x ∈ D.P ∧ ¬ aeval x (map (algebraMap K σ.Q) p.1.1) = 0)
    (fun p => (closed_condition_of_polynomial_map D.toFermionicVacuumRelations coordinate_mem_polynomial_algebra_1).eve_100 (polynomial_zero_set_condition (aeval_mem_polynomial_function_algebra coordinate_mem_polynomial_algebra_1 _)).prime_power_window_not) fun s => by
      obtain ⟨x, a, b⟩ := D.dense _ _ (IsHomogeneous.prod s _ _ fun p _ => p.2.1) fun c =>
        (Ideal.IsPrime.prod_mem_iff.1 c).elim fun p u => p.2.2 u.2
      rw [map_prod] at b
      exact ⟨x, fun p m => ⟨a, Finset.prod_ne_zero_iff.1 b p m⟩⟩
  have g : GeneralPosition_1 D.I K x := by
    rintro _ ⟨G, rfl⟩ e a b
    exact by_contra fun c => (q ⟨(G, e), a, c⟩).2 b
  exact ⟨_, isi_100 iterated_ratio_analytic_criterion (q o).1 g.eval_ne_zero_iff_eventually, g.smul (inv_ne_zero g.eval_ne_zero_iff_eventually), inv_mul_cancel₀ g.eval_ne_zero_iff_eventually⟩
theorem value_direct_sum_ge_log_card (sat : paired_representation_bounds_empty) {W : Set σ.Q} (h : W.Countable) : ∃ (K : ℕ → IntermediateField D.E σ.Q) (z : ℕ → Fin (D.M + 1) → σ.Q),
    Monotone K ∧ W ⊆ K 0 ∧ ∀ n, EtaleSolution D.I K 0 n (z n) ∧ z n ∈ D.P := by
  have : Countable D.E := lie_102 (Set.countable_range _)
  choose g g1 g2 lift_compatibility_of_intertwining using fun s : {s : Set σ.Q // s.Countable} => @exists_normalized_general_position_point σ iterated_ratio_analytic_criterion D sat (IntermediateField.adjoin D.E s.1) (lie_102 s.2)
  let V : ℕ → {s : Set σ.Q // s.Countable} := Nat.rec ⟨W, h⟩ fun _ s => ⟨s.1 ∪ Set.range (g s), s.2.union (Set.countable_range _)⟩
  exact ⟨fun n => IntermediateField.adjoin D.E (V n).1, fun n => g (V n), monotone_nat_of_le_succ fun n =>
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left, IntermediateField.subset_adjoin _ _, fun n =>
      ⟨⟨g2 _, (g1 _).2.1, lift_compatibility_of_intertwining _, fun j => IntermediateField.subset_adjoin _ _ (.inr ⟨j, rfl⟩)⟩, g1 _⟩⟩
theorem rational_functions_take_values_comp_spec {K : ℕ → IntermediateField D.E σ.Q} {n : ℕ} (h : EtaleSolution D.I K 0 n x) (m : x ∈ D.P) :
    ∃ c : σ.Q, c ≠ 0 ∧ EtaleSolution D.I K 0 n (c • cont_diff_at_complex_linear_apply D.F x) ∧ c • cont_diff_at_complex_linear_apply D.F x ∈ D.P := by
  have := D.prime
  obtain ⟨-, a, b⟩ := iterated_ratio_analytic_criterion σ D.toFermionicVacuumRelations
  obtain ⟨t, G, b⟩ := b D.E D.transfer_definable_iff_from_distinguished_model
  have f : ∀ K : IntermediateField D.E σ.Q, ∀ j, D.F j ∈ ChainMatrixConditions _ K := fun K j => mem_chain_matrix_iff_coeff.2 fun α => K.algebraMap_mem ⟨_, D.transfer_definable_iff_from_distinguished_model.1 j α⟩
  have g : GeneralPosition_1 D.I (K n) (cont_diff_at_complex_linear_apply D.F x) := fun H u e v w => prime_quotient_substitution_relations D.dim (two_pos.trans_le D.two) D.maps
    (fun i => ⟨(b i).1, fun j => ((b i).2 j).1⟩) (h.1 _ (chain_polynomials_closed_under_bind u (f _)) _ (v.aeval _ a) ((aeval_bind₁ _ _ _).trans w))
  obtain ⟨c, p⟩ := D.trace_span_of_paired_scalars x m
  have c0 : c ≠ 0 := fun e => p.1 (by rw [e, zero_smul])
  have q := isi_100 iterated_ratio_analytic_criterion p (g.smul c0).eval_ne_zero_iff_eventually
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ c0, one_mul] at q
  exact ⟨_, inv_ne_zero g.eval_ne_zero_iff_eventually, ⟨g.smul (inv_ne_zero g.eval_ne_zero_iff_eventually), q.2.1, inv_mul_cancel₀ g.eval_ne_zero_iff_eventually, fun j =>
    mul_mem (inv_mem (aeval_mem_of_coeff_mem_1 (f _ 0) h.2.2.2)) (aeval_mem_of_coeff_mem_1 (f _ j) h.2.2.2)⟩, q⟩
end
end ValuedFieldExtensions_3.ValuationPullbackBounds
