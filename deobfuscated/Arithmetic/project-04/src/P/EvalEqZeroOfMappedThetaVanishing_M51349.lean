import P.PowerSeriesEvaluationCondition_M24435
import P.AnalyticAtOfLocalCondition_M60531

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMethods.K.is_lie_invariant
open MvPolynomial Matrix Set Function
open scoped Classical
variable {α β σ ι : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] {R R' d : ℕ} {S S' : α → Prop}

theorem is_dependent_over_set_mono_1 {z : ℂ} (l : R ≤ R') (h : is_dependent_over_set R z) : is_dependent_over_set R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem dependent_nat_cast {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : is_dependent_over_set R (n : ℂ) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem monomial_sum_bound {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    ZeroFreePolydisc R (∑ μ, monomial (m μ) (1 : ℂ)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact dependent_nat_cast ((Finset.card_filter_le _ _).trans c) p⟩
theorem zero_free_polydisc_variable (p : 1 ≤ R) (i : ι) : ZeroFreePolydisc R (X i : MvPolynomial ι ℂ) := by
  simpa [X] using monomial_sum_bound (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem zero_free_polydisc_zero (p : 1 ≤ R) : ZeroFreePolydisc R (0 : MvPolynomial ι ℂ) := by simpa using monomial_sum_bound (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem zero_free_polydisc_one (p : 1 ≤ R) : ZeroFreePolydisc R (1 : MvPolynomial ι ℂ) := by simpa using monomial_sum_bound (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem bounded_automorphy_mono_1 (l : R ≤ R') (h : bounded_automorphy_condition R S) : bounded_automorphy_condition R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => is_dependent_over_set_mono_1 l (p.2 m)⟩ ⟨q.1.trans l, fun m => is_dependent_over_set_mono_1 l (q.2 m)⟩
theorem bounded_automorphy_imp (h : bounded_automorphy_condition R S) (h' : bounded_automorphy_condition R S') : bounded_automorphy_condition R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem bounded_automorphy_and (h : bounded_automorphy_condition R S) (h' : bounded_automorphy_condition R S') : bounded_automorphy_condition R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem bounded_automorphy_or (h : bounded_automorphy_condition R S) (h' : bounded_automorphy_condition R S') : bounded_automorphy_condition R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem bounded_automorphy_forall {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, bounded_automorphy_condition R (S i)) : bounded_automorphy_condition R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem bounded_automorphy_polynomial_eq {P Q} (p : ZeroFreePolydisc R P) (q : ZeroFreePolydisc R Q) {f g : α → ℂ} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : bounded_automorphy_condition R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem bounded_automorphy_reindex (p : 1 ≤ R) (h : bounded_automorphy_condition R S) (f : β → α) {j : WeightedAutomorphyFactor.ι ℂ α → WeightedAutomorphyFactor.ι ℂ β} (i : Injective j) (c : ∀ b, WeightedAutomorphyFactor.e b ∘ j = WeightedAutomorphyFactor.e (f b)) :
    bounded_automorphy_condition R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, ZeroFreePolydisc R P → ZeroFreePolydisc R (rename j P : MvPolynomial _ ℂ) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (zero_free_polydisc_zero p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem bounded_automorphy_exists (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (b : ContainsSpecialLinear_1 R) (p : smooth_transition_chain_rule ℂ α ≤ R) (q : smooth_transition_chain_rule ℂ β ≤ R) {S : α × β → Prop} (h : bounded_automorphy_condition R S) :
    bounded_automorphy_condition (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (finite_closure_of_mul_sub_mul α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem bounded_automorphy_forall_1 (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (b : ContainsSpecialLinear_1 R) (p : smooth_transition_chain_rule ℂ α ≤ R) (q : smooth_transition_chain_rule ℂ β ≤ R) {S : α × β → Prop} (h : bounded_automorphy_condition R S) :
    bounded_automorphy_condition (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (finite_closure_of_mul_sub_mul α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem transition_rank_prod : smooth_transition_chain_rule ℂ (α × β) = smooth_transition_chain_rule ℂ α + smooth_transition_chain_rule ℂ β := Fintype.card_sum
theorem dimension_fun_eq_card [Fintype σ] : smooth_transition_chain_rule ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
theorem le_expanded_bound_of_level_le (j R : ℕ) : R ≤ A j R := id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem iterate_add_2 (i j R : ℕ) : A i (A j R) = A (i + j) R := (iterate_add_apply _ i j R).symm
theorem sum_shuffle_injective {a b c : Type} : Injective (Sum.elim (Sum.map .inl id) (.inl ∘ .inr) : (a ⊕ b) ⊕ c → (a ⊕ c) ⊕ b) := by
  rintro ((_ | _) | _) ((_ | _) | _) <;> simp
variable [Fintype σ]
theorem bounded_automorphy_eval_eq (p : 1 ≤ R) (j : σ) {Q} (q : ZeroFreePolydisc R Q) {g : α × (σ → ℂ) → ℂ} (b : ∀ x, ev x Q = g x) : bounded_automorphy_condition R fun t => t.2 j = g t :=
  bounded_automorphy_polynomial_eq (α := α × (σ → ℂ)) (P := (X (Sum.inr (j, ())) : MvPolynomial (WeightedAutomorphyFactor.ι ℂ α ⊕ σ × Unit) ℂ)) (zero_free_polydisc_variable p _) q (fun _ => by exact eval_X _) b
theorem bounded_automorphy_coordinate_eq (p : 1 ≤ R) (j : σ) : bounded_automorphy_condition R fun t : (α × (σ → ℂ)) × (σ → ℂ) => t.2 j = t.1.2 j :=
  bounded_automorphy_eval_eq (α := α × (σ → ℂ)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((WeightedAutomorphyFactor.ι ℂ α ⊕ σ × Unit) ⊕ σ × Unit) ℂ)) (zero_free_polydisc_variable p _)
    fun _ => by exact eval_X _
theorem bounded_automorphy_polynomial_zero (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    bounded_automorphy_condition R fun u : ((σ → Fin (d + 1)) → ℂ) × (σ → ℂ) => aeval u.2 (cont_diff_and_polynomial_of_linear_generators d u.1) = 0 :=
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
theorem small (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (wt : power_series_valuation_extension_principle) (definable_coordinate_bounds : local_valuation_condition_9) (b : ContainsSpecialLinear_1 R) {S : α × (σ → ℂ) → Prop} (h : bounded_automorphy_condition R S) (s : Fintype.card σ ≤ R)
    (c : smooth_transition_chain_rule ℂ α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (al : dependent_automorphy_entries ℂ R a) (g : (σ → Fin (d + 1)) → ℂ) {i Z v} {U : Set ((σ → Fin (d + 1)) → ℂ)}
    (e : ∀ v, cont_diff_and_polynomial_of_linear_generators d g * cont_diff_and_polynomial_of_linear_generators d v ∈ vanishingIdeal ℂ {x | S (a, x)} ↔ v ∈ U) (u : HasComplexityBound U i Z v ∧ ∀ c', HasComplexityBound U i Z c' → c' = v) (μ) :
    is_dependent_over_set (A 6 R) (v μ) := by
  have p := le_of_add_le_left t
  have z := bounded_automorphy_polynomial_zero (le_of_add_le_right c) t
  have c1 : smooth_transition_chain_rule ℂ ((σ → Fin (d + 1)) → ℂ) ≤ R := dimension_fun_eq_card.trans_le (le_of_add_le_right c)
  have c2 : smooth_transition_chain_rule ℂ (α × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rw [transition_rank_prod, dimension_fun_eq_card]; exact le_of_add_le_left c
  have curve_point_vanishing_of_fiber_hypotheses : smooth_transition_chain_rule ℂ ((α × ((σ → Fin (d + 1)) → ℂ)) × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rwa [transition_rank_prod, transition_rank_prod, dimension_fun_eq_card]
  have l := fun j {x} (h : x ≤ R) => h.trans (le_expanded_bound_of_level_le j R)
  have h1 : bounded_automorphy_condition (A 1 R) fun t : (α × _) × _ => HasComplexityBound {v | cont_diff_and_polynomial_of_linear_generators d t.1.2 * cont_diff_and_polynomial_of_linear_generators d v ∈ vanishingIdeal ℂ {x | S (t.1.1, x)}} i Z t.2 := by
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
  have c0 : smooth_transition_chain_rule ℂ α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | cont_diff_and_polynomial_of_linear_generators d g * cont_diff_and_polynomial_of_linear_generators d v ∈ vanishingIdeal ℂ {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal ℂ {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | HasComplexityBound {v | cont_diff_and_polynomial_of_linear_generators d v ∈ sInf 𝒮} i Z v ∧ ∀ c', HasComplexityBound {v | cont_diff_and_polynomial_of_linear_generators d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (cont_diff_and_polynomial_of_linear_generators d g ∉ ·)) (by
          simp only [homogeneous_gradient_estimate] at w; exact w))).1
  rw [iterate_add_2] at r
  exact iterate_add_2 1 5 R ▸ definable_coordinate_bounds.1 _ _ _ (l 5 b) (l 5 c0) (l 5 c1) a v (fun j => is_dependent_over_set_mono_1 (le_expanded_bound_of_level_le 5 R) (al j)) r (μ, ())
theorem eval_eq_zero_of_mapped_theta_vanishing (he : polynomial_matrix_kernel_and_preimage_bounds) (fl : power_series_valuation_hypothesis) (definable_coordinate_bounds : local_valuation_condition_9) (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (wt : power_series_valuation_extension_principle) : minimal_prime_count_and_generator_bounds := fun α σ _ _ R S a b c s h => by
  have K : ∀ x, R ≤ x → AutomorphyMetricCompatibility ℂ x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (he ℂ σ μ ν x M (b.trans l) p q r).1
  obtain ⟨f1, f2, -⟩ := fl R {z | is_dependent_over_set R z} b fun _ => id
  obtain ⟨𝒯, p1, p2, projection_eq_of_bracket_eq_zero⟩ : ∃ 𝒯 : Finset (MvPolynomial (WeightedAutomorphyFactor.ι ℂ (α × (σ → ℂ))) ℂ), (∀ P, ZeroFreePolydisc R P → P ∈ 𝒯) ∧ (∀ P ∈ 𝒯, P.totalDegree ≤ R) ∧
      𝒯.card ≤ ack 6 R ^ (R + 1) ^ (smooth_transition_chain_rule ℂ α + Fintype.card σ) := ⟨((Fintype.piFinset fun _ => f1.toFinset).image
      (cont_diff_and_polynomial_of_linear_generators (σ := WeightedAutomorphyFactor.ι ℂ (α × (σ → ℂ))) R)).filter (·.totalDegree ≤ R),
    fun P u => Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun _ => f1.mem_toFinset.2 (u.2 _), polynomial_of_coeffs_eq u.1⟩, u.1⟩,
      fun P u => (Finset.mem_filter.1 u).2, (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← ncard_eq_toFinset_card _ f1,
          ← dimension_fun_eq_card (σ := σ), ← transition_rank_prod]
        exact Nat.pow_le_pow_left f2 _))⟩
  obtain ⟨φ, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ φ : MvPolynomial (WeightedAutomorphyFactor.ι ℂ (α × (σ → ℂ))) ℂ → MvPolynomial σ ℂ, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ x P, aeval x (φ P) = ev (a, x) P := ⟨aeval (Sum.elim (fun i => C (WeightedAutomorphyFactor.e a i)) fun t : σ × Unit => X t.1), total_degree_aeval_weighted_le (by
    rintro (_ | _)
    exacts [(totalDegree_C _).trans_le zero_le_one, (totalDegree_X _).le]), fun x P => (comp_aeval_apply _ (aeval x) P).trans
      (congrArg (eval · P) (funext (by
        rintro (_ | _)
        exacts [aeval_C _ _, aeval_X _ _])))⟩
  unfold ContainsSpecialLinear_1 at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have frame_residual : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have mixed_anticommutator_eq_scaled_delta : R ≤ Y := (analytic_at_of_local_condition le_rfl).trans frame_residual
  have exi_122 : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have evr_100 : R ≤ B := mixed_anticommutator_eq_scaled_delta.trans ((analytic_at_of_local_condition le_rfl).trans exi_122)
  have e1 : E 2 R ≤ Y := (le_of_index_add le_rfl 3).trans frame_residual
  have d1 : Y + E 2 R ≤ E 1 Y := residue_basis_lifts_add_1 (j := 0) le_rfl e1
  replace projection_eq_of_bracket_eq_zero : 𝒯.card ≤ E 3 Y := projection_eq_of_bracket_eq_zero.trans (normalized_inverse_data_pow (analytic_at_of_local_condition (hY ▸ ack_mono_right 6 (analytic_at_of_local_condition le_rfl))) (normalized_inverse_data_pow (residue_basis_lifts_add_1 (j := 0) mixed_anticommutator_eq_scaled_delta (analytic_at_of_local_condition (by omega)))
    (residue_basis_lifts_add_1 (j := 0) (c.trans mixed_anticommutator_eq_scaled_delta) (s.trans mixed_anticommutator_eq_scaled_delta))))
  obtain ⟨n, q⟩ := hypersurface_bound_of_jacobian (S := {x | S (a, x)}) (𝓕 := (𝒯 ×ˢ 𝒯).image fun t => φ t.1 - φ t.2) (d := R) (e := E 2 R) (N := E 6 Y) (fun x u x' v =>
    h () _ () _ (fun P Q p q => by simpa only [map_sub, definable_formula_exists_arrays, sub_eq_zero, period_point_functional] using v _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product
      (p1 P p) (p1 Q q)))) u) (Finset.forall_mem_image.2 fun t u => total_degree_sub_le_2 ((bracket_quadratic_form_le _).trans (p2 _ (Finset.mem_product.1 u).1))
        ((bracket_quadratic_form_le _).trans (p2 _ (Finset.mem_product.1 u).2))) (by omega) (hY ▸ K (E 5 R) (analytic_at_of_local_condition le_rfl)) (hB ▸ K (E 8 Y) (analytic_at_of_local_condition mixed_anticommutator_eq_scaled_delta))
    (normalized_inverse_data_pow (analytic_at_of_local_condition le_rfl) (normalized_inverse_data_pow (j := 0) (analytic_at_of_local_condition (by omega)) s)) (left_mul_directional_deriv (normalized_inverse_data_pow (analytic_at_of_local_condition (by omega)) (Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (left_mul_directional_deriv projection_eq_of_bracket_eq_zero projection_eq_of_bracket_eq_zero)))) (analytic_at_of_local_condition e1)) (analytic_at_of_local_condition s) (left_mul_directional_deriv (le_of_index_add le_rfl 2) (residue_basis_lifts_add_1 (residue_basis_lifts_add_1 le_rfl le_rfl) (le_of_index_add le_rfl 1)))
    (analytic_at_of_local_condition (s.trans mixed_anticommutator_eq_scaled_delta)) (le_of_index_add (left_mul_directional_deriv (analytic_at_of_local_condition (s.trans mixed_anticommutator_eq_scaled_delta)) d1) 6) (residue_basis_lifts_add_1 (left_mul_directional_deriv le_rfl (le_of_index_add (normalized_inverse_data_pow (residue_basis_lifts_add_1 d1 (analytic_at_of_local_condition (by omega))) (analytic_at_of_local_condition (s.trans mixed_anticommutator_eq_scaled_delta))) 3))
      (analytic_at_of_local_condition (by omega))) ((le_of_index_add d1 7).trans exi_122) ((le_of_index_add (left_mul_directional_deriv le_rfl (le_of_index_add d1 5)) 1).trans exi_122)
  have t : E 4 B ≤ A 3 R := hB ▸ (iteration_le_ack_five 4 _).trans (ack_mono_right 6 ((residue_basis_lifts_add_1 le_rfl (analytic_at_of_local_condition (by omega))).trans (hY ▸ (iteration_le_ack_five 9 _).trans
    (ack_mono_right 6 ((residue_basis_lifts_add_1 le_rfl (analytic_at_of_local_condition (by omega))).trans (error_le_of_box_approximation (by omega)))))))
  have integral_base_of_positive_level : B ≤ A 4 R := ((analytic_at_of_local_condition le_rfl).trans t).trans (iterate_add_2 1 3 R ▸ le_expanded_bound_of_level_le 1 _)
  refine ⟨n.trans (((le_of_index_add le_rfl 2).trans exi_122).trans integral_base_of_positive_level), fun p u => ⟨((q p u).1.trans_le (local_subgroup_bounds_mono le_rfl integral_base_of_positive_level)).antisymm le_mul_of_difference_bound, fun al =>
    ((polynomial_span_of_coefficient_span (q p u).1 (le_span_unique_bounded_vectors _)).trans (Ideal.span_mono ?_)).antisymm (Ideal.span_le.2 fun _ => And.left)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact normalized_inverse_data_pow (residue_basis_lifts_add_1 (j := 0) le_rfl (analytic_at_of_local_condition (by omega))) (analytic_at_of_local_condition (s.trans evr_100))
  have m := (le_of_index_add (residue_basis_lifts_add_1 (analytic_at_of_local_condition (show 1 ≤ B by omega)) (left_mul_directional_deriv (j := 0) (s.trans evr_100) le_rfl)) 2).trans t
  have := small finite_closure_of_mul_sub_mul wt definable_coordinate_bounds (b.trans (le_expanded_bound_of_level_le 3 R)) (bounded_automorphy_mono_1 (le_expanded_bound_of_level_le 3 R) h) (s.trans (le_expanded_bound_of_level_le 3 R)) ((residue_basis_lifts_add_1 (residue_basis_lifts_add_1 (analytic_at_of_local_condition (c.trans evr_100)) k) (le_of_index_add k 1)).trans t) m
    (fun j => is_dependent_over_set_mono_1 (le_expanded_bound_of_level_le 3 R) (al j)) _ (fun v => by rw [polynomial_of_coeffs_eq g1]; exact g2 _) w
  rw [iterate_add_2] at this
  replace m := m.trans (iterate_add_2 6 3 R ▸ le_expanded_bound_of_level_le 6 _)
  exact ⟨w.1.1, (grid_polynomial_total_degree_le v).trans (le_of_add_le_right m), fun n => (grid_polynomial_coeff_support v n).elim (fun ⟨μ, e⟩ => e ▸ (grid_polynomial_coeff v μ).symm ▸ this μ)
    fun z => z.2.symm ▸ (zero_free_polydisc_zero (le_of_add_le_left m)).2 n⟩

end PolynomialMethods.K.is_lie_invariant
