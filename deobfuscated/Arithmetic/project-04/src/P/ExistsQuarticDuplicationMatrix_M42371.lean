import P.Core_M92971
import P.ValuationTupleEquivalent_M89610
import P.EvalEqZeroOfMappedThetaVanishing_M51349
import P.NormPairingLeOfOrthogonal_M05099
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMethods.K.is_lie_invariant.PolynomialModel
open MvPolynomial Matrix Set Function
open scoped Classical
abbrev bounded_automorphy_condition (F : Type) [Field F] {α : Type} [WeightedAutomorphyFactor F α] (R : ℕ) (S : α → Prop) : Prop := expression_bound_condition (IntegralPolynomialRelations_3.automorphic_norm_identity_1 F) R fun _ => S
variable {F : Type} [Field F] {α β σ ι : Type} [WeightedAutomorphyFactor F α] [WeightedAutomorphyFactor F β] {R R' d : ℕ} {S S' : α → Prop}
theorem is_dependent_over_set_mono_1 {z : F} (l : R ≤ R') (h : is_dependent_over_set R z) : is_dependent_over_set R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem dependent_nat_cast {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : is_dependent_over_set R (n : F) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem monomial_sum_bound {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    ZeroFreePolydisc R (∑ μ, monomial (m μ) (1 : F)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact dependent_nat_cast ((Finset.card_filter_le _ _).trans c) p⟩
theorem zero_free_polydisc_variable (p : 1 ≤ R) (i : ι) : ZeroFreePolydisc R (X i : MvPolynomial ι F) := by
  simpa [X] using monomial_sum_bound (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem zero_free_polydisc_zero (p : 1 ≤ R) : ZeroFreePolydisc R (0 : MvPolynomial ι F) := by simpa using monomial_sum_bound (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem zero_free_polydisc_one (p : 1 ≤ R) : ZeroFreePolydisc R (1 : MvPolynomial ι F) := by simpa using monomial_sum_bound (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem bounded_automorphy_mono_1 (l : R ≤ R') (h : bounded_automorphy_condition F R S) : bounded_automorphy_condition F R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => is_dependent_over_set_mono_1 l (p.2 m)⟩ ⟨q.1.trans l, fun m => is_dependent_over_set_mono_1 l (q.2 m)⟩
theorem bounded_automorphy_imp (h : bounded_automorphy_condition F R S) (h' : bounded_automorphy_condition F R S') : bounded_automorphy_condition F R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem bounded_automorphy_and (h : bounded_automorphy_condition F R S) (h' : bounded_automorphy_condition F R S') : bounded_automorphy_condition F R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem bounded_automorphy_or (h : bounded_automorphy_condition F R S) (h' : bounded_automorphy_condition F R S') : bounded_automorphy_condition F R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem bounded_automorphy_forall {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, bounded_automorphy_condition F R (S i)) : bounded_automorphy_condition F R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem bounded_automorphy_polynomial_eq {P Q} (p : ZeroFreePolydisc R P) (q : ZeroFreePolydisc R Q) {f g : α → F} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : bounded_automorphy_condition F R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem bounded_automorphy_reindex (p : 1 ≤ R) (h : bounded_automorphy_condition F R S) (f : β → α) {j : WeightedAutomorphyFactor.ι F α → WeightedAutomorphyFactor.ι F β} (i : Injective j) (c : ∀ b, WeightedAutomorphyFactor.e b ∘ j = WeightedAutomorphyFactor.e (f b)) :
    bounded_automorphy_condition F R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, ZeroFreePolydisc R P → ZeroFreePolydisc R (rename j P : MvPolynomial _ F) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (zero_free_polydisc_zero p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem bounded_automorphy_exists (finite_closure_of_mul_sub_mul : automorphic_norm_condition (IntegralPolynomialRelations_3.automorphic_norm_identity_1 F)) (b : ContainsSpecialLinear_1 R) (p : smooth_transition_chain_rule F α ≤ R) (q : smooth_transition_chain_rule F β ≤ R) {S : α × β → Prop} (h : bounded_automorphy_condition F R S) :
    bounded_automorphy_condition F (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (finite_closure_of_mul_sub_mul α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem bounded_automorphy_forall_1 (finite_closure_of_mul_sub_mul : automorphic_norm_condition (IntegralPolynomialRelations_3.automorphic_norm_identity_1 F)) (b : ContainsSpecialLinear_1 R) (p : smooth_transition_chain_rule F α ≤ R) (q : smooth_transition_chain_rule F β ≤ R) {S : α × β → Prop} (h : bounded_automorphy_condition F R S) :
    bounded_automorphy_condition F (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (finite_closure_of_mul_sub_mul α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem transition_rank_prod : smooth_transition_chain_rule F (α × β) = smooth_transition_chain_rule F α + smooth_transition_chain_rule F β := Fintype.card_sum
theorem dimension_fun_eq_card [Fintype σ] : smooth_transition_chain_rule F (σ → F) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
variable [Fintype σ]
theorem bounded_automorphy_eval_eq (p : 1 ≤ R) (j : σ) {Q} (q : ZeroFreePolydisc R Q) {g : α × (σ → F) → F} (b : ∀ x, ev x Q = g x) : bounded_automorphy_condition F R fun t => t.2 j = g t :=
  bounded_automorphy_polynomial_eq (α := α × (σ → F)) (P := (X (Sum.inr (j, ())) : MvPolynomial (WeightedAutomorphyFactor.ι F α ⊕ σ × Unit) F)) (zero_free_polydisc_variable p _) q (fun _ => by exact eval_X _) b
theorem bounded_automorphy_coordinate_eq (p : 1 ≤ R) (j : σ) : bounded_automorphy_condition F R fun t : (α × (σ → F)) × (σ → F) => t.2 j = t.1.2 j :=
  bounded_automorphy_eval_eq (α := α × (σ → F)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((WeightedAutomorphyFactor.ι F α ⊕ σ × Unit) ⊕ σ × Unit) F)) (zero_free_polydisc_variable p _)
    fun _ => by exact eval_X _
theorem bounded_automorphy_polynomial_zero (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    bounded_automorphy_condition F R fun u : ((σ → Fin (d + 1)) → F) × (σ → F) => aeval u.2 (cont_diff_and_polynomial_of_linear_generators d u.1) = 0 :=
  bounded_automorphy_polynomial_eq (monomial_sum_bound (ι := ((σ → Fin (d + 1)) × Unit) ⊕ σ × Unit) (fun μ => .single (.inl (μ, ())) 1 + (ex μ).mapDomain fun i => .inr (i, ())) c
    (le_of_add_le_left t) fun μ => by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
      exact (add_le_add le_rfl (ex_le_exp_mul μ)).trans t) (zero_free_polydisc_zero (le_of_add_le_left t)) (fun x => (map_sum _ _ _).trans ((Finset.sum_congr rfl
        fun μ _ => by
          rw [eval_monomial, map_smul, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _,
            map_one, one_mul, one_mul]
          exact congrArg₂ (· * ·) ((Finsupp.prod_single_index (by exact pow_zero _)).trans (pow_one _))
            (Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _)).trans (map_sum (aeval x.2) _ _).symm)) fun _ => map_zero _
theorem small [IsAlgClosed F] (finite_closure_of_mul_sub_mul : automorphic_norm_condition (IntegralPolynomialRelations_3.automorphic_norm_identity_1 F)) (wt : automorphic_norm_condition_1 (IntegralPolynomialRelations_3.automorphic_norm_identity_1 F)) (b : ContainsSpecialLinear_1 R) {S : α × (σ → F) → Prop} (h : bounded_automorphy_condition F R S) (s : Fintype.card σ ≤ R)
    (c : smooth_transition_chain_rule F α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (g : (σ → Fin (d + 1)) → F) {i Z v} {U : Set ((σ → Fin (d + 1)) → F)}
    (e : ∀ v, cont_diff_and_polynomial_of_linear_generators d g * cont_diff_and_polynomial_of_linear_generators d v ∈ vanishingIdeal F {x | S (a, x)} ↔ v ∈ U) (u : HasComplexityBound U i Z v ∧ ∀ c', HasComplexityBound U i Z c' → c' = v) :
    ArithmeticProjectorData F (A 5 R) a v := by
  have p := le_of_add_le_left t
  have z := bounded_automorphy_polynomial_zero (F := F) (le_of_add_le_right c) t
  have c1 : smooth_transition_chain_rule F ((σ → Fin (d + 1)) → F) ≤ R := dimension_fun_eq_card.trans_le (le_of_add_le_right c)
  have c2 : smooth_transition_chain_rule F (α × ((σ → Fin (d + 1)) → F)) ≤ R := by rw [transition_rank_prod, dimension_fun_eq_card]; exact le_of_add_le_left c
  have curve_point_vanishing_of_fiber_hypotheses : smooth_transition_chain_rule F ((α × ((σ → Fin (d + 1)) → F)) × ((σ → Fin (d + 1)) → F)) ≤ R := by rwa [transition_rank_prod, transition_rank_prod, dimension_fun_eq_card]
  have l := fun j {x} (h : x ≤ R) => h.trans (le_expanded_bound_of_level_le j R)
  have h1 : bounded_automorphy_condition F (A 1 R) fun t : (α × _) × _ => HasComplexityBound {v | cont_diff_and_polynomial_of_linear_generators d t.1.2 * cont_diff_and_polynomial_of_linear_generators d v ∈ vanishingIdeal F {x | S (t.1.1, x)}} i Z t.2 := by
    simp only [HasComplexityBound, mem_setOf, mem_vanishingIdeal_iff, map_mul, mul_eq_zero]
    exact bounded_automorphy_and (bounded_automorphy_forall_1 finite_closure_of_mul_sub_mul b curve_point_vanishing_of_fiber_hypotheses (dimension_fun_eq_card.trans_le s) (bounded_automorphy_imp (bounded_automorphy_reindex p h (fun t => (t.1.1.1, t.2)) ((Sum.inl_injective.comp
      Sum.inl_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (bounded_automorphy_or (bounded_automorphy_reindex p z (fun t => (t.1.1.2, t.2))
        ((Sum.inl_injective.comp Sum.inr_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (bounded_automorphy_reindex p z
          (fun t => (t.1.2, t.2)) (Sum.inr_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)))))
      (bounded_automorphy_and (bounded_automorphy_eval_eq (l 1 p) i (zero_free_polydisc_one (l 1 p)) fun _ => map_one _) (bounded_automorphy_forall fun j => bounded_automorphy_forall fun _ =>
        bounded_automorphy_eval_eq (l 1 p) j (zero_free_polydisc_zero (l 1 p)) fun _ => map_zero _))
  have h2 := bounded_automorphy_and (bounded_automorphy_mono_1 (le_expanded_bound_of_level_le 1 _) h1) (bounded_automorphy_forall_1 finite_closure_of_mul_sub_mul (l 1 b) (l 1 curve_point_vanishing_of_fiber_hypotheses) (l 1 c1) (bounded_automorphy_imp (bounded_automorphy_reindex (l 1 p) h1 (fun t : (_ × _) × _ => (t.1.1, t.2))
    (Sum.inl_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (bounded_automorphy_forall (bounded_automorphy_coordinate_eq (l 1 p)))))
  rw [iterate_add_2] at h2
  have h3 := bounded_automorphy_exists finite_closure_of_mul_sub_mul (l 2 b) (l 2 c2) (l 2 c1) (bounded_automorphy_reindex (l 2 p) h2 (fun t : (_ × _) × _ => ((t.1.1, t.2), t.1.2)) sum_shuffle_injective fun _ =>
    funext (by rintro ((_ | _) | _) <;> rfl))
  rw [iterate_add_2] at h3
  have c0 : smooth_transition_chain_rule F α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | cont_diff_and_polynomial_of_linear_generators d g * cont_diff_and_polynomial_of_linear_generators d v ∈ vanishingIdeal F {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal F {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | HasComplexityBound {v | cont_diff_and_polynomial_of_linear_generators d v ∈ sInf 𝒮} i Z v ∧ ∀ c', HasComplexityBound {v | cont_diff_and_polynomial_of_linear_generators d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (cont_diff_and_polynomial_of_linear_generators d g ∉ ·)) (by
          simp only [homogeneous_gradient_estimate] at w; exact w))).1
  rw [iterate_add_2] at r
  exact r
def HermitianLieRepresentation (R : ℕ) (x : F) : Prop := ∃ P : MvPolynomial (WeightedAutomorphyFactor.ι F (Unit × F)) F, ZeroFreePolydisc R P ∧ ev ((), x) P = 0 ∧ ∃ t : F, ev ((), t) P ≠ 0
theorem exists_quartic_duplication_matrix [IsAlgClosed F] [CharZero F] (b : ContainsSpecialLinear_1 R) (s : Fintype.card σ ≤ R) {S : Set (σ → F)} {𝓕 : Finset (MvPolynomial σ F)}
    (p1 : ∀ x ∈ S, ∀ x', (∀ f ∈ 𝓕, aeval x f = 0 ↔ aeval x' f = 0) → x' ∈ S) (p2 : ∀ f ∈ 𝓕, f.totalDegree ≤ R) (projection_eq_of_bracket_eq_zero : 𝓕.card ≤ R) :
    (vanishingIdeal F S).minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert (vanishingIdeal F S) (vanishingIdeal F S).minimalPrimes, q = Moc_103 q (A 4 R) ∧
      (automorphic_norm_condition (IntegralPolynomialRelations_3.automorphic_norm_identity_1 F) → automorphic_norm_condition_1 (IntegralPolynomialRelations_3.automorphic_norm_identity_1 F) → bounded_automorphy_condition F R (fun t : Unit × (σ → F) => t.2 ∈ S) →
        q ≤ Ideal.span {f ∈ q | f.totalDegree ≤ A 8 R ∧ ∀ m, f.coeff m = 0 ∨ HermitianLieRepresentation (A 8 R) (f.coeff m)}) := by
  have K : ∀ x, R ≤ x → AutomorphyMetricCompatibility F x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (PolynomialMethods.lattice_hermite_polynomial.norm_pairing_le_of_orthogonal F σ μ ν x M (b.trans l) p q r).1
  have c : smooth_transition_chain_rule F Unit ≤ R := (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  unfold ContainsSpecialLinear_1 at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have frame_residual : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have mixed_anticommutator_eq_scaled_delta : R ≤ Y := (analytic_at_of_local_condition le_rfl).trans frame_residual
  have exi_122 : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have evr_100 : R ≤ B := mixed_anticommutator_eq_scaled_delta.trans ((analytic_at_of_local_condition le_rfl).trans exi_122)
  have e1 : E 2 R ≤ Y := (le_of_index_add le_rfl 3).trans frame_residual
  have d1 : Y + E 2 R ≤ E 1 Y := residue_basis_lifts_add_1 (j := 0) le_rfl e1
  obtain ⟨n, q⟩ := hypersurface_bound_of_jacobian (S := S) (𝓕 := 𝓕) (d := R) (e := E 2 R) (N := E 6 Y) p1 p2 (by omega) (hY ▸ K (E 5 R) (analytic_at_of_local_condition le_rfl)) (hB ▸ K (E 8 Y) (analytic_at_of_local_condition mixed_anticommutator_eq_scaled_delta))
    (normalized_inverse_data_pow (analytic_at_of_local_condition le_rfl) (normalized_inverse_data_pow (j := 0) (analytic_at_of_local_condition (by omega)) s)) (left_mul_directional_deriv (normalized_inverse_data_pow (analytic_at_of_local_condition (by omega)) (analytic_at_of_local_condition (projection_eq_of_bracket_eq_zero.trans mixed_anticommutator_eq_scaled_delta))) (analytic_at_of_local_condition e1)) (analytic_at_of_local_condition s) (left_mul_directional_deriv (le_of_index_add le_rfl 2) (residue_basis_lifts_add_1 (residue_basis_lifts_add_1 le_rfl le_rfl) (le_of_index_add le_rfl 1)))
    (analytic_at_of_local_condition (s.trans mixed_anticommutator_eq_scaled_delta)) (le_of_index_add (left_mul_directional_deriv (analytic_at_of_local_condition (s.trans mixed_anticommutator_eq_scaled_delta)) d1) 6) (residue_basis_lifts_add_1 (left_mul_directional_deriv le_rfl (le_of_index_add (normalized_inverse_data_pow (residue_basis_lifts_add_1 d1 (analytic_at_of_local_condition (by omega))) (analytic_at_of_local_condition (s.trans mixed_anticommutator_eq_scaled_delta))) 3))
      (analytic_at_of_local_condition (by omega))) ((le_of_index_add d1 7).trans exi_122) ((le_of_index_add (left_mul_directional_deriv le_rfl (le_of_index_add d1 5)) 1).trans exi_122)
  have t : E 4 B ≤ A 3 R := hB ▸ (iteration_le_ack_five 4 _).trans (ack_mono_right 6 ((residue_basis_lifts_add_1 le_rfl (analytic_at_of_local_condition (by omega))).trans (hY ▸ (iteration_le_ack_five 9 _).trans
    (ack_mono_right 6 ((residue_basis_lifts_add_1 le_rfl (analytic_at_of_local_condition (by omega))).trans (error_le_of_box_approximation (by omega)))))))
  have integral_base_of_positive_level : B ≤ A 4 R := ((analytic_at_of_local_condition le_rfl).trans t).trans (iterate_add_2 1 3 R ▸ le_expanded_bound_of_level_le 1 _)
  refine ⟨n.trans (((le_of_index_add le_rfl 2).trans exi_122).trans integral_base_of_positive_level), fun p u => ⟨((q p u).1.trans_le (local_subgroup_bounds_mono le_rfl integral_base_of_positive_level)).antisymm le_mul_of_difference_bound, fun finite_closure_of_mul_sub_mul wt h =>
    (polynomial_span_of_coefficient_span (q p u).1 (le_span_unique_bounded_vectors _)).trans (Ideal.span_mono ?_)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact normalized_inverse_data_pow (residue_basis_lifts_add_1 (j := 0) le_rfl (analytic_at_of_local_condition (by omega))) (analytic_at_of_local_condition (s.trans evr_100))
  have m := (le_of_index_add (residue_basis_lifts_add_1 (analytic_at_of_local_condition (show 1 ≤ B by omega)) (left_mul_directional_deriv (j := 0) (s.trans evr_100) le_rfl)) 2).trans t
  have := small finite_closure_of_mul_sub_mul wt (b.trans (le_expanded_bound_of_level_le 3 R)) (bounded_automorphy_mono_1 (le_expanded_bound_of_level_le 3 R) h) (s.trans (le_expanded_bound_of_level_le 3 R)) ((residue_basis_lifts_add_1 (residue_basis_lifts_add_1 (analytic_at_of_local_condition (c.trans evr_100)) k) (le_of_index_add k 1)).trans t) m
    (a := ()) _ (fun v => by rw [polynomial_of_coeffs_eq g1]; exact g2 _) w
  rw [iterate_add_2] at this
  replace m := m.trans (iterate_add_2 5 3 R ▸ le_expanded_bound_of_level_le 5 _)
  exact ⟨w.1.1, (grid_polynomial_total_degree_le v).trans (le_of_add_le_right m), fun n => (grid_polynomial_coeff_support v n).elim (fun ⟨μ, e⟩ => .inr (e ▸ (grid_polynomial_coeff v μ).symm ▸ this (μ, ())))
    fun z => .inl z.2⟩

end PolynomialMethods.K.is_lie_invariant.PolynomialModel
