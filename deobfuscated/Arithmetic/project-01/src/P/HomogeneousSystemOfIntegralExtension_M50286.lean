import P.AffineRelationSystem_M41489
import P.HomogeneousVanishingBound_M88479
import P.ProjectiveGeneratorsTrdegBound_M25469
import P.ChainMatrixConditionsIffDescends_M90707
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.M.P
end ValuedPolynomialAlgebra.M.P
namespace AlgebraicCoordinates.M.P
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.M.P
variable [lie_coordinate_transform]
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1 ArithmeticPolynomials_5.B.Z AlgebraicCoordinates.M.K
open ArithmeticPolynomials_5.C (exists_homogeneous_of_bounded_polynomial)
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

theorem homogeneous_system_of_integral_extension : etale_solution_specialization_lift := fun M κ δ σ Ω _ _ β norm_bound_operator_action I hI q S j m l pro_100 => by
  classical
  obtain ⟨L, _, _, _, y, tb⟩ := transcendence_under_algebraic_extension Ω (Fin m × Fin κ)
  have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  have inj : ∀ i : Fin m, Function.Injective fun p : Fin κ => (i, p) := fun i => Prod.mk_right_injective i
  have o : β (σ.h σ.μ) = 1 := (algebraMap Ω L).injective ((norm_bound_operator_action L).one.trans (map_one _).symm)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ j := l
  have km : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding σ.e
  have c := pro_100.2.1
  simp only [Fintype.card_fin] at c
  have t1 : 4 * j + 4 ≤ T 11 j := flat_local_transfer_1 2 0 (.add (.mul (j := 0) .exists_exponential_counting_parameters (.measure_singleton_eq_zero (le_iterate 0 j))) .exists_exponential_counting_parameters)
  have t2 : T 5 j ≤ T 11 j := transform_mono (by omega) le_rfl
  have matrix_submodule_bound_combined : T 8 (T 11 j) ≤ T 25 j := flat_local_transfer_1 9 11 (Le.T 8 (j := 0) (.measure_singleton_eq_zero le_rfl))
  let β' := algebraMap Ω L ∘ β
  obtain ⟨w, wei_121, hw⟩ : ∃ w : Fin m → Fin (κ + 1) → L, (∀ i (p : Fin κ), w i p.succ = y (i, p)) ∧ ∀ i, eval (w i) (det_rename_update_eq_update_row (β' ∘ σ.h)) = 0 := by
    choose θ hθ using fun i => coordinate_derivative_of_simple_root (tb.1.comp _ (inj i)) (β ∘ σ.h) σ.deg σ.pos o
    exact ⟨fun i => Fin.cons (θ i) _, fun _ _ => rfl, fun i => (aeval_det_update _ _).symm.trans (hθ i)⟩
  let Y := fun i => Sum.elim (β' ∘ S) fun p : Fin κ => w i p.succ
  have iY : ∀ i, AlgebraicIndependent ℚ (Y i) := fun i => by
    convert (pro_100.1.sumElim_comp (tb.1.comp _ (inj i))).comp _ Sum.swap_leftInverse.injective using 1
    funext t; rcases t with t | p
    exacts [rfl, wei_121 i p]
  have witt_linear_map : ∀ i, B.Inv_100 (T 11 j) (Y i) (Sum.elim β' (w i)) := fun i => ⟨iY i, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, by
    rintro (t | p)
    · obtain ⟨H, a, b, c⟩ := map_aeval_matrix (algebraMap Ω L) (pro_100.2.2 t)
      exact eventually_common_zero_condition (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
        ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ (by omega)
    · exact p.cases (hom_100 (β := β') (S := S) ⟨algebraic_independent_comp_ring_hom _ pro_100.1, pro_100.2.1, fun l => map_aeval_matrix _ (pro_100.2.2 l)⟩ σ.h σ.deg (norm_bound_operator_action L).one (hw i) (by omega) (by omega))
        fun p => exceptional_mono_genus (alg_of_size_generator (Y i) (.inr p)) (by omega)⟩
  have al : ∀ (E : IntermediateField Ω L) i a g, (∀ p, y (i, p) ∈ E) → Alg_102 g (Y i) a → IsAlgebraic E a := fun E i a g u h =>
    is_algebraic_of_integral_generators (iY i) h (by
      rintro (t | p)
      exacts [⟨algebraMap Ω E (β (S t)), rfl⟩, ⟨⟨_, u p⟩, (wei_121 i p).symm⟩])
  let E := fun i => algebraicClosure (adjoin Ω (y '' {p | p.1 ≠ i})) L
  have cl : ∀ i, IsAlgClosed (E i) := fun i => (algebraicClosure.isAlgClosure _ L).isAlgClosed
  have G : ∀ i (P : OrthogonalTripotentDecomposition κ (E i)), aeval (w i) P = 0 → det_rename_update_eq_update_row ((algebraMap Ω (E i) ∘ β) ∘ σ.h) ∣ P := fun i =>
    gen (E i) L κ _ (w i) (homogeneous_det_eq_row_update (K := E i) _ ▸ (norm_bound_operator_action (E i)).minimal_relation_of_independent_eval) (funext (wei_121 i) ▸ independent_over_closure_of_disjoint tb.1 {p | p.1 ≠ i} (inj i) fun _ h => h rfl)
      ((aeval_det_update _ _).trans (hw i))
  let a := fun i l => eval (w i) (det_rename_update_eq_update_row (β' ∘ σ.a l))
  have a0 : ∀ i, a i (σ.e 0) ≠ 0 := fun i z => (norm_bound_operator_action (E i)).del (by
    rw [HomogeneousMonomialCircuit.point_lies_in_open, bind₁_X_right, homogeneous_det_eq_row_update, homogeneous_det_eq_row_update]
    exact G i _ ((aeval_det_update _ _).trans z))
  let x := fun i l => a i l / a i (σ.e 0)
  have commute_ad : ∀ i (p : Fin κ), x i (σ.e p.succ) = w i p.succ := fun i p => by
    obtain ⟨Q, e⟩ := (norm_bound_operator_action L).scalar_tower_polynomial_comparison p
    have := congrArg (eval (w i)) e
    rw [map_sub, map_mul, map_mul, eval_X, homogeneous_det_eq_row_update, homogeneous_det_eq_row_update, homogeneous_det_eq_row_update, hw, zero_mul, sub_eq_zero] at this
    exact (div_eq_iff (a0 i)).2 (this.trans (mul_comm _ _))
  have variable_degree_and_coeff_le : ∀ i l, Alg_102 (T 25 j) (Y i) (x i l) := fun i l => exceptional_mono_genus (B.hypersurface_bound_of_jacobian L _ _ _ _ _ _ (witt_linear_map i) ⟨up (.inl ∘ σ.a l) .inr, up (.inl ∘ σ.a (σ.e 0)) .inr,
    bounded_mv_polynomial_mono (padic_conjugate_estimate _ _ (by omega) (by omega)) t2, bounded_mv_polynomial_mono (padic_conjugate_estimate _ _ (by omega) (by omega)) t2, (aeval_up_1 _ _ _).trans_ne (a0 i), by
      rw [aeval_up_1, aeval_up_1]; exact mul_div_cancel₀ _ (a0 i)⟩) matrix_submodule_bound_combined
  refine ⟨L, _, ‹_›, ‹_›, _, x, ⟨fun i => ⟨?_, _, div_self (a0 i)⟩, fun s => ?_⟩, fun i => div_self (a0 i), by simpa only [commute_ad, wei_121] using tb,
    by simp only [commute_ad]; exact variable_degree_and_coeff_le, fun b z sp h => ?_⟩
  · rw [show x i = (a i (σ.e 0))⁻¹ • a i from funext fun l => div_eq_inv_mul _ _]
    refine Moc_101.power_series_evaluation_condition.smul hI.1 (fun P p => Moc_101.mem_of_homogeneous_components_mem fun n => ?_) _
    obtain ⟨Q, e⟩ := (hI.2 _ n (homogeneousComponent_isHomogeneous n P)).1 (hI.1 P p n)
    have := congrArg (aeval (w i)) e
    simp only [aeval_bind₁, map_mul, homogeneous_det_eq_row_update, aeval_det_update] at this
    exact this.trans (mul_eq_zero_of_left (hw i) _)
  · have := polynomial_identity_property_1.range_rank_of_algebraic_independent (tb.1.comp (fun p : s × Fin κ => (p.1.1, p.2)) (Subtype.val_injective.prodMap Function.injective_id))
    refine Eq.trans (le_antisymm (polynomial_identity_property_1.valuation_comparison_of_local_agreement ?_) (polynomial_identity_property_1.valuation_comparison_of_local_agreement ?_)) (this.trans (by simp))
    · rintro _ ⟨i, u, l, rfl⟩
      exact al _ i _ _ (fun p => subset_adjoin _ _ ⟨(⟨i, u⟩, p), rfl⟩) (variable_degree_and_coeff_le i l)
    · rintro _ ⟨p, rfl⟩
      exact polynomial_identity_property_1.is_algebraic_of_mem_2 (subset_adjoin _ _ ⟨_, p.1.2, _, ((commute_ad _ _).trans (wei_121 _ _)).symm⟩)
  choose w' h1 h2 h3 using h
  simp only [homogeneous_det_eq_row_update] at h1 h2 h3
  have k : ∀ s : Finset (Fin m), Specialises_1 (Sum.elim β' fun p : Fin m × Fin (κ + 1) => if p.1 ∈ s then w p.1 p.2 else 0)
      (Sum.elim b fun p => if p.1 ∈ s then w' p.1 p.2 else 0) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine valuation_eval_degree_bound (v := β') (fun f e => sp f ((map_eq_zero (algebraMap Ω L)).1 ((polynomial_intertwine_of_linear _ _ _).trans e))) ?_
      rintro (t | p)
      exacts [⟨X t, 1, by simp, by simp, by simp⟩, ⟨0, 1, by simp, by simp, by simp⟩]
    | insert i s n ih =>
      obtain ⟨v, e⟩ : ∃ v : Fin m × Fin (κ + 1) → E i, ∀ p, (v p : L) = if p.1 ∈ s then w p.1 p.2 else 0 := ⟨fun p => ⟨if p.1 ∈ s then w p.1 p.2 else 0, by
        split_ifs with u
        exacts [mem_algebraicClosure_iff.2 (al _ p.1 _ _ (fun r => subset_adjoin _ _ ⟨(p.1, r), fun o : p.1 = i => n (o ▸ u), rfl⟩)
          ((witt_linear_map p.1).2.2 (.inr p.2))), zero_mem _]⟩, fun _ => rfl⟩
      have e' : algebraMap (E i) L ∘ Sum.elim (algebraMap Ω (E i) ∘ β) v = Sum.elim β' fun p => if p.1 ∈ s then w p.1 p.2 else 0 :=
        funext (Sum.rec (fun _ => rfl) e)
      have := specializes_of_normalized_monomials (v := Sum.elim (algebraMap Ω (E i) ∘ β) v) (fun f z => ih f (by rw [← e', ← polynomial_intertwine_of_linear, z, map_zero])) (.inl ∘ σ.h) σ.deg
        (norm_bound_operator_action (E i)).one (G i) (h1 i)
      rw [e'] at this
      refine valuation_eval_degree_bound this ?_
      rintro (t | ⟨l, p⟩)
      · exact ⟨X (.inr (.inl t)), 1, by simp, by simp, by simp⟩
      rcases eq_or_ne l i with rfl | u
      exacts [⟨X (.inl p), 1, by simp, by simp, by simp⟩, ⟨X (.inr (.inr (l, p))), 1, by simp, by simp [u], by simp [u]⟩]
  have k := k Finset.univ
  simp only [Finset.mem_univ, if_true] at k
  refine valuation_eval_degree_bound k ?_
  rintro (t | ⟨i, l⟩)
  · exact ⟨X (.inl t), 1, by simp, by simp [β'], by simp⟩
  · refine ⟨up (.inl ∘ σ.a l) fun p => .inr (i, p), up (.inl ∘ σ.a (σ.e 0)) fun p => .inr (i, p), ?_⟩
    simp only [aeval_up_1]
    exact ⟨h2 i, mul_div_cancel₀ _ (a0 i), (h3 i l).symm⟩

end AlgebraicCoordinates.M.P
