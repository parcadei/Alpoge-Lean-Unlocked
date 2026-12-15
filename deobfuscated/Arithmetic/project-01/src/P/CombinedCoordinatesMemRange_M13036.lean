import P.LieComparisonVanishingBound_M20653
import P.ExistsPrimeLeOfDerivativeDetNotMem_M31542
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial hiding funext
open Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
noncomputable section

theorem eventually_imp_of_eventually_imp {p q : ℕ → Prop} (h : (∀ᶠ n in root_coroot_span, p n) → ∀ᶠ n in root_coroot_span, q n) : ∀ᶠ n in root_coroot_span, p n → q n :=
  Ultrafilter.eventually_imp.2 h
namespace UltrafilterSpecialization
variable {δ : ℕ} (S : UltrafilterSpecialization δ) {τ τ' : Type}
theorem local_reduction_comparison {R : Finset (MvPolynomial polynomial_jacobian_condition_1 S.extended_coordinate_values)} {y : Fin 3 → Q} {s : Fin 2 → Q} :
    IsSymplecticLatticeComparison R y s ↔ ∀ᶠ n in root_coroot_span, satisfies_polynomial_system_1 R (S.smooth_mollifier_commutator_deriv_bound n) (exi_110 n y) (exi_110 n s) := by
  unfold satisfies_polynomial_system_1
  rw [eventually_all_finset]
  refine forall₂_congr fun P _ => S.polynomial_window_estimate.trans (eventually_congr (.of_forall fun n => ?_))
  rw [show exi_110 n (Sum.elim y s) = Sum.elim (exi_110 n y) (exi_110 n s) from funext fun i => by cases i <;> rfl]
theorem mollifier_commutator_bound [Finite τ'] (y : τ → Q) (A : τ' → MvPolynomial τ S.extended_coordinate_values) :
    ∀ᶠ n in root_coroot_span, exi_110 n (fun i => aeval y (A i)) = fun i => eval (exi_110 n y) (S.smooth_mollifier_commutator_deriv_bound n (A i)) :=
  (eventually_all.2 fun i => S.eval_sequence_specialization y (A i)).mono fun _ => funext
theorem coeff_mem_intermediate_field {G : MvPolynomial τ S.extended_coordinate_values} {n : ℕ} {F : IntermediateField ℚ base_field}
    (h : ∀ a ∈ G.coeffs, exists_finite_level_representatives (a : Q) n ∈ F) (α : τ →₀ ℕ) : (S.smooth_mollifier_commutator_deriv_bound n G).coeff α ∈ F := by
  rw [smooth_mollifier_commutator_deriv_bound, coeff_finite_level_lift]
  split_ifs with q
  · rw [coeff_map]
    exact h _ (coeff_mem_coeffs α fun z => mem_support_iff.1 q (by rw [coeff_map, z, map_zero]))
  · exact zero_mem _
theorem bidegree_condition_of_deriv_transform {P : MvPolynomial polynomial_jacobian_condition_1 S.extended_coordinate_values} {e : ℕ × ℕ} (h : bidegree_condition_3 P e) (n : ℕ) : bidegree_condition_3 (S.smooth_mollifier_commutator_deriv_bound n P) e :=
  fun _ a => h.map (algebraMap S.extended_coordinate_values Q) (scalar_ne_zero_of_valued_family a)
theorem combined_coordinates_mem_range (n : ℕ) (j : ℤ) (t : Fin 2 → (S.d n).K) (i : polynomial_jacobian_condition_1) :
    Sum.elim (field_range_le_of_ratios_generate (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t) i ∈ (S.d n).σ.range := by
  cases i
  exacts [⟨_, (eval_map_algebra_map_eq_aeval _ _ _).symm⟩, ⟨_, rfl⟩]
end UltrafilterSpecialization

theorem number_field_polynomial_theorem_2 : number_field_polynomial_condition_214 := fun pp δ S f hf j l ψ R A e homogeneous_triple_comparison hA hY => by
  classical
  obtain ⟨B, k, pre⟩ := exists_uniform_binary_form_bound pp homogeneous_triple_comparison.pos.2
  choose! component_mul_projection_apply hP using homogeneous_triple_comparison.exists_polynomial_witness_2
  obtain ⟨c, E, ext, mem⟩ := S.fin (Finset.univ.biUnion fun i : Fin 2 => (ψ.F i).coeffs ∪ (A i).coeffs)
  obtain ⟨n₀, num⟩ := eventually_degree_growth_le (R.sup fun P => (component_mul_projection_apply P).1) B c k e.1 e.2
  have h0 : ∀ y : Fin 3 → Q, ∀ᶠ n in root_coroot_span, exi_110 n ((f.pow l).cont_diff_at_complex_linear_apply y) = ((S.d n).f.up (S.d n).σ)^[l] (exi_110 n y) := fun y =>
    ((S.mollifier_commutator_bound y (f.pow l).F).and (hf.pow l)).mono fun _ a => a.1.trans (a.2 _)
  have h1 : ∀ᶠ n in root_coroot_span, ∀ z : polynomial_jacobian_condition_1 → base_field, satisfies_polynomial_system_1 R (S.smooth_mollifier_commutator_deriv_bound n) (z ∘ .inl) (z ∘ .inr) →
      satisfies_polynomial_system_1 R (S.smooth_mollifier_commutator_deriv_bound n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) fun i => eval (z ∘ .inr) (S.smooth_mollifier_commutator_deriv_bound n (ψ.F i)) :=
    eventually_forall_of_all_sequences fun z : polynomial_jacobian_condition_1 → Q => eventually_imp_of_eventually_imp fun q => by
      filter_upwards [S.local_reduction_comparison.1 (homogeneous_triple_comparison.pow_deriv_comparison (z ∘ .inl) (z ∘ .inr) (S.local_reduction_comparison.2 q)), h0 (z ∘ .inl),
        S.mollifier_commutator_bound (z ∘ .inr) ψ.F] with n a b c
      exact (congrArg₂ (satisfies_polynomial_system_1 R (S.smooth_mollifier_commutator_deriv_bound n)) b c).mp a
  have h2 : ∀ᶠ n in root_coroot_span, ∀ z : polynomial_jacobian_condition_1 → base_field, (∀ s, satisfies_polynomial_system_1 R (S.smooth_mollifier_commutator_deriv_bound n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) s) →
      satisfies_polynomial_system_1 R (S.smooth_mollifier_commutator_deriv_bound n) (z ∘ .inl) (z ∘ .inr) := eventually_forall_of_all_sequences fun z : polynomial_jacobian_condition_1 → Q => eventually_imp_of_eventually_imp fun q =>
    S.local_reduction_comparison.1 (homogeneous_triple_comparison.base' (z ∘ .inl) (z ∘ .inr) fun s => S.local_reduction_comparison.2 ((q.and (h0 (z ∘ .inl))).mono fun n a =>
      (congrArg (satisfies_polynomial_system_1 R (S.smooth_mollifier_commutator_deriv_bound n) · _) a.2).mpr (a.1 _)))
  have h3 : ∀ᶠ n in root_coroot_span, ∀ s : Fin 2 → base_field, (∀ i, eval s (S.smooth_mollifier_commutator_deriv_bound n (ψ.F i)) = 0) → s = 0 :=
    eventually_forall_of_all_sequences fun s : Fin 2 → Q => eventually_imp_of_eventually_imp fun q => by
      obtain rfl : s = 0 := by_contra fun s0 => ψ.linear_apply_ne_zero s0 (funext fun i =>
        S.polynomial_window_estimate.2 (q.mono fun _ a => a i))
      exact representation_of_zero_constraints.mono fun _ a => funext fun _ => a
  have h4 : ∀ᶠ n in root_coroot_span, ∀ z : polynomial_jacobian_condition_1 → base_field, (∃ t ∈ (S.d n).C.X (S.norm_kronecker_eq_mul n j),
      z = Sum.elim (field_range_le_of_ratios_generate (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) →
      satisfies_polynomial_system_1 R (S.smooth_mollifier_commutator_deriv_bound n) (z ∘ .inl) fun i => eval z (S.smooth_mollifier_commutator_deriv_bound n (A i)) := eventually_forall_of_all_sequences fun z : polynomial_jacobian_condition_1 → Q => eventually_imp_of_eventually_imp fun q => by
    let z' : polynomial_jacobian_condition_1 → S.extended_coordinate_values := fun i => ⟨z i, S.mem_algebraic_closure_of_eventually_mem_range (q.mono fun n ⟨t, _, a⟩ => by
      have := S.combined_coordinates_mem_range n j t i
      rwa [← a] at this)⟩
    have w := (lattice_comparison_map_iff (L := Q)).2 (hY z' q)
    rw [show (fun i => algebraMap S.extended_coordinate_values Q (eval z' (A i))) = fun i => aeval z (A i) from
      funext fun i => S.coe_eval_eq_eval_map z' (A i)] at w
    exact ((S.local_reduction_comparison.1 w).and (S.mollifier_commutator_bound z A)).mono fun n a => (congrArg (satisfies_polynomial_system_1 R (S.smooth_mollifier_commutator_deriv_bound n) _) a.2).mp a.1
  have key : ∀ᶠ n in root_coroot_span, (∀ t s, satisfies_polynomial_system_1 R (S.smooth_mollifier_commutator_deriv_bound n) (field_range_le_of_ratios_generate (S.ι n j) t) s) ∨ ∃ c : Fin 2 → base_field, c ≠ 0 ∧
      ∀ t : Fin 2 → base_field, ∑ i, c i * eval (Sum.elim (field_range_le_of_ratios_generate (S.ι n j) t) t) (S.smooth_mollifier_commutator_deriv_bound n (A i)) = 0 := by
    filter_upwards [h1, h2, h3, h4, ext, mem, S.index_add_and_le_double j 0, uniform_threshold_of_eventually n₀] with n h1 h2 h3 h4 ext mem norm_kronecker_eq_mul ge
    obtain ⟨T, card, adjoint_relation_of_local_coordinates, hT⟩ := pre (E n).F (algebraMap _ base_field) (fun i => S.smooth_mollifier_commutator_deriv_bound n (ψ.F i))
      (fun i => S.homogeneous_of_iterated_operator (ψ.hom i) n) h3 fun i α => ⟨⟨_, S.coeff_mem_intermediate_field (fun a q => mem a (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_union_left _ q⟩)) α⟩, rfl⟩
    have le : S.norm_kronecker_eq_mul n j ≤ 3 * (S.d n).J := by omega
    rw [show (S.d n).f.up (S.d n).σ = ((S.d n).f.derivation_compatibility_of_realizations.map (S.d n).σ).arithmeticAction_1 from
      funext fun y => funext fun i => (eval_map _ _ _).symm] at h1 h2
    refine lie_comparison_vanishing_bound ((S.d n).f.derivation_compatibility_of_realizations.map (S.d n).σ) (S.thi_100 n j).hom.1 ((map_gen (S.d n).σ).2 ((S.d n).C.gen _ le).1) homogeneous_triple_comparison.pos.1 ?_
      (fun P r => ⟨component_mul_projection_apply P, Finset.le_sup (f := fun P => (component_mul_projection_apply P).1) r, S.bidegree_condition_of_deriv_transform (hP P r) n⟩)
      (ψ := fun s i => eval s (S.smooth_mollifier_commutator_deriv_bound n (ψ.F i))) (fun y s => h1 (Sum.elim y s)) (fun y s => h2 (Sum.elim y s))
      (fun i => S.bidegree_condition_of_deriv_transform (hA i) n) adjoint_relation_of_local_coordinates ?_
      (num n ge _ _ _ _ _ finrank_pos (S.d n).one_le_log_norm_discr_sum ((S.d n).C.le _ le) ext.2 card)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨t0, a, b, c, lt, q⟩ := ((S.d n).C.gen _ le).2 t ht
      refine ⟨fun z => t0 (funext fun i => (map_eq_zero (S.d n).σ).1 (congrFun ((S.thi_100 n j).nz _ (congrFun z)) i)),
        a, b - a, (S.d n).σ c, by omega, ?_⟩
      have valuation_bound_polynomial_eval : field_range_le_of_ratios_generate (S.ι n j) ((S.d n).σ ∘ t) = (S.d n).σ ∘ fun i => eval t (((S.d n).C.C (S.norm_kronecker_eq_mul n j)).ι i) :=
        funext fun i => eval_map_algebra_map_eq_aeval _ _ _
      have it := fun a => (congrArg _ valuation_bound_polynomial_eval).trans (iterate_action_map (S.d n).f.derivation_compatibility_of_realizations (S.d n).σ a _)
      rw [Nat.add_sub_cancel' lt.le]
      exact (it b).trans ((congrArg ((S.d n).σ ∘ ·) q).trans ((map_comp_smul_1 _ c _).trans
        (congrArg ((S.d n).σ c • ·) (it a).symm)))
    · rintro _ ⟨t, ht, rfl⟩
      have a1 := h4 _ ⟨t, ht, rfl⟩
      rw [Sum.elim_comp_inl] at a1
      have a2 : ∀ i, eval (Sum.elim (field_range_le_of_ratios_generate (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) (S.smooth_mollifier_commutator_deriv_bound n (A i)) ∈ (E n).F :=
        fun i => eval_mem (fun α _ => S.coeff_mem_intermediate_field (fun a q => mem a
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ q⟩)) α)
            fun i => (S.combined_coordinates_mem_range n j t i).elim fun x e => by rw [← e]; exact ext.1 x
      exact ⟨a1, hT _ fun i => ⟨⟨_, a2 i⟩, rfl⟩⟩
  rcases Ultrafilter.eventually_or.1 key with q | q
  · refine .inl fun z hz s => (lattice_comparison_map_iff (L := Q)).1 (S.local_reduction_comparison.2 ((q.and hz).mono fun n ⟨a, t, _, b⟩ => ?_))
    exact (congrArg (satisfies_polynomial_system_1 R (S.smooth_mollifier_commutator_deriv_bound n) · _) (funext fun i => congrFun b (.inl i))).mpr (a _ _)
  obtain ⟨c, hc⟩ := q.choice
  obtain ⟨c' : Fin 2 → Q, e'⟩ := exists_germ_representatives c
  refine .inr (exists_linear_relation_of_embedding (algebraMap S.extended_coordinate_values Q) (fun z i => eval z (A i)) (c := c') (fun z => ?_) fun z hz => ?_)
  · subst z
    obtain ⟨n, ⟨a, b⟩, d⟩ := ((hc.and e').and (representation_of_zero_constraints (K := base_field))).exists
    exact a.1 (b.symm.trans (funext fun _ => d))
  rw [Fin.sum_univ_two, show algebraMap S.extended_coordinate_values Q (eval z (A 0)) = _ from S.coe_eval_eq_eval_map z _,
    show algebraMap S.extended_coordinate_values Q (eval z (A 1)) = _ from S.coe_eval_eq_eval_map z _]
  generalize hw : (fun i => (z i : Q)) = w
  refine eq_zero_iff_eventually_representative_zero.2 ?_
  filter_upwards [hc, e', hz, representative_add (c' 0 * aeval w (A 0)) (c' 1 * aeval w (A 1)), level_representative_mul (c' 0) (aeval w (A 0)),
    level_representative_mul (c' 1) (aeval w (A 1)), S.eval_sequence_specialization w (A 0), S.eval_sequence_specialization w (A 1)] with n a b ⟨t, _, d⟩ r1 r2 add_le_mul_add_div mul_pow_add_sq_le polynomial_comparison
  have := a.2 ((S.d n).σ ∘ t)
  rw [Fin.sum_univ_two, ← b, ← d, hw] at this
  exact r1.trans ((congrArg₂ (· + ·) (r2.trans (congrArg _ mul_pow_add_sq_le)) (add_le_mul_add_div.trans (congrArg _ polynomial_comparison))).trans this)

end
end AlgebraicCoordinates_1.admissible_local_sections
