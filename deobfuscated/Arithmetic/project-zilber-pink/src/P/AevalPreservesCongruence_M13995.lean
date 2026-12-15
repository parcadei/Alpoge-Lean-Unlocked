import P.SquareCornerBounds_M00159
import P.PolynomialExpressionBoundMapOfMonomial_M36673

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.rational_matrix_point_condition
open Matrix finite_scale_index Sym_100.B Sym_100.MatrixDifferential
open finite_scale_index.RationalBoxApproximation (algebraic_adjoin_of_dimension_gap matrix_action_mem_of_maps_le matrix_mul_action_eq_comp_apply inverse_action_action)
open Sym_100.AnalyticCoordinates_1 (analytic_on_complex_ball)
variable {D : IsHypersurfacePresentation} {Γ Γ' : Subgroup (matrix_transformation_group D.n)} {k k' : ℕ} {f f' : DifferentialGeneratingSystem D.L D.y₀ → ℂ} {γ : matrix_transformation_group D.n}

def aeval_preserves_congruence (γ : matrix_transformation_group D.n) (F : DifferentialGeneratingSystem D.L D.y₀) : DifferentialGeneratingSystem D.L D.y₀ := (exists_congruent_lift_of_small_coordinates ℂ γ * of F :)
theorem paired_matrix_action_mul (γ δ : matrix_transformation_group D.n) (F : DifferentialGeneratingSystem D.L D.y₀) : aeval_preserves_congruence (γ * δ) F = aeval_preserves_congruence γ (aeval_preserves_congruence δ F) := by
  rw [aeval_preserves_congruence, lift_mul_eq_lift_add, Matrix.mul_assoc]; rfl
theorem one_action_eq (F : DifferentialGeneratingSystem D.L D.y₀) : aeval_preserves_congruence 1 F = F := by rw [aeval_preserves_congruence, matrix_lift_one, Matrix.one_mul]; rfl
theorem mul_selected_image_eq_one : IsForm_1 D.L D.y₀ Γ 0 1 := ⟨analyticOn_const, fun _ _ _ _ _ => (one_mul _).trans (pow_zero _), fun _ _ _ _ _ => rfl, 1, fun _ _ _ => by simp⟩
theorem eq_zero_of_ne_nonzero : IsForm_1 D.L D.y₀ Γ k 0 := ⟨analyticOn_const, fun _ _ _ _ _ => zero_mul _, fun _ _ _ _ _ => rfl, 0, fun _ _ _ => by simp⟩
theorem is_form_mul (a : IsForm_1 D.L D.y₀ Γ k f) (b : IsForm_1 D.L D.y₀ Γ k' f') : IsForm_1 D.L D.y₀ Γ (k + k') (f * f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.mul b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· * ·) (a.inv γ v J B u) (b.inv γ v J B u),
    |C| * C', fun J B u => ?_⟩
  · rw [pow_add]
    exact (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·) (a.wt J B u g d) (b.wt J B u g d))
  · rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
    exact mul_le_mul ((c J B u).trans (le_abs_self C)) (c' J B u) (by positivity) (abs_nonneg C)
theorem is_form_add (a : IsForm_1 D.L D.y₀ Γ k f) (b : IsForm_1 D.L D.y₀ Γ k f') : IsForm_1 D.L D.y₀ Γ k (f + f') := by
  obtain ⟨C, c⟩ := a.bdd
  obtain ⟨C', c'⟩ := b.bdd
  refine ⟨a.holo.add b.holo, fun J B u g d => ?_, fun γ v J B u => congrArg₂ (· + ·) (a.inv γ v J B u) (b.inv γ v J B u),
    2 * C + 2 * C', fun J B u => ?_⟩
  · exact (add_mul _ _ _).trans (congrArg₂ (· + ·) (a.wt J B u g d) (b.wt J B u g d))
  · refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f B) (f' B)) 2).trans add_sq_le)
      (by positivity)).trans ?_
    linarith [c J B u, c' J B u]
theorem is_form_pow (a : IsForm_1 D.L D.y₀ Γ k f) (j : ℕ) : IsForm_1 D.L D.y₀ Γ (k * j) (f ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact mul_selected_image_eq_one
  | succ j h => rw [pow_succ]; exact is_form_mul h a
theorem is_form_prod {ι : Type} (s : Finset ι) {k : ι → ℕ} {f : ι → DifferentialGeneratingSystem D.L D.y₀ → ℂ} (a : ∀ i, IsForm_1 D.L D.y₀ Γ (k i) (f i)) :
    IsForm_1 D.L D.y₀ Γ (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact mul_selected_image_eq_one
  | cons i s n h => rw [Finset.sum_cons, Finset.prod_cons]; exact is_form_mul (a i) h
theorem is_form_comp_of_conjugate_mem (h : real_matrix_condition D.L D.y₀ γ) (a : IsForm_1 D.L D.y₀ Γ k f) (n : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) : IsForm_1 D.L D.y₀ Γ' k (f ∘ aeval_preserves_congruence γ) :=
  ⟨a.holo.comp (fun F _ => ((analytic_on_complex_ball.const (exists_congruent_lift_of_small_coordinates ℂ γ)).mul (analytic_on_complex_ball.analytic_at_matrix_of F)).wei_100.analyticWithinAt) fun _ ⟨_, u⟩ => ⟨_, exists_transformed_coordinate_family h u⟩,
    fun _ B u g d => (congrArg (fun F => f F * g.det ^ k) (Matrix.mul_assoc (exists_congruent_lift_of_small_coordinates ℂ γ) (of B) g).symm).trans (a.wt _ _ (exists_transformed_coordinate_family h u) g d),
    fun β v _ B u => (congrArg f (show aeval_preserves_congruence γ (aeval_preserves_congruence β B) = aeval_preserves_congruence (γ * β * γ⁻¹) (aeval_preserves_congruence γ B) by
      rw [← paired_matrix_action_mul, ← paired_matrix_action_mul, inv_mul_cancel_right])).trans (a.inv _ (n β v) _ _ (exists_transformed_coordinate_family h u)),
    a.bdd.imp fun _ c _ B u => (congrArg (fun A => ‖f (aeval_preserves_congruence γ B)‖ ^ 2 * ‖det A‖ ^ k) (preserves_hermitian_gram h (of B)).symm).trans_le
      (c _ _ (exists_transformed_coordinate_family h u))⟩
theorem vanishing_iff_vanishing_on_translate (lv : F.CanonicalHeights_1) (h : γ ∈ D.norm_kronecker_eq_mul 1) {x} : (∀ B, IntegralDifferentialBasis D.L D.y₀ x B → f (aeval_preserves_congruence γ B) = 0) ↔
    ∀ B, IntegralDifferentialBasis D.L D.y₀ (arithmeticAction_1 γ x) B → f B = 0 :=
  ⟨fun z B u => by
    have := z (aeval_preserves_congruence γ⁻¹ B) ((congrArg (IntegralDifferentialBasis D.L D.y₀ · _) (inverse_action_action γ x)).mp (exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv (inv_mem h)) u))
    rwa [← paired_matrix_action_mul, mul_inv_cancel, one_action_eq] at this, fun z _ u => z _ (exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv h) u)⟩
theorem tor (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) {x} (u : x ∈ D.X) : ∃ B₀, IntegralDifferentialBasis D.L D.y₀ x B₀ ∧ ∀ Γ k f, IsForm_1 D.L D.y₀ Γ k f → f B₀ = 0 →
    ∀ B, IntegralDifferentialBasis D.L D.y₀ x B → f B = 0 := by
  obtain ⟨B, T, d, _, -, -, -, h⟩ := fr D
  refine ⟨_, (h x u).1, fun Γ k f a z F b => ?_⟩
  obtain ⟨w, wei_121, tez_100, -⟩ := ((h x u).2.2.2.2.2 F b).2
  exact (congrArg f tez_100).trans ((mul_eq_zero_iff_right (pow_ne_zero k wei_121)).1 ((a.wt _ _ (h x u).1 w wei_121).trans z))

open Polynomial in
theorem dot_product_pos_of_intertwining {Q : Type} [Fintype Q] (x : Q → ℂ) (h : ∀ j < Fintype.card Q, ∑ q, x q ^ (j + 1) = 0) (q₀ : Q) : x q₀ = 0 := by
  classical
  obtain ⟨P, d, p⟩ : ∃ P : Polynomial ℂ, P.natDegree < Fintype.card Q ∧ ∀ q, P.eval (x q) = 0 ↔ x q ≠ x q₀ :=
    ⟨∏ q ∈ Finset.univ.filter fun q => x q ≠ x q₀, (X - C (x q)), (natDegree_prod_le _ _).trans_lt (by
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_lt_card ⟨Finset.subset_univ _, fun s => by simpa using s (Finset.mem_univ q₀)⟩), fun q => by
      simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
      exact ⟨fun ⟨_, a, b⟩ => b.trans_ne a, fun a => ⟨q, a, rfl⟩⟩⟩
  have e : ∑ q, P.eval (x q) * x q = 0 := by
    simp only [eval_eq_sum_range' d, Finset.sum_mul, mul_assoc, ← pow_succ]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j u => by rw [← Finset.mul_sum, h j (Finset.mem_range.1 u), mul_zero]
  rw [Finset.sum_congr rfl (g := fun q => if x q = x q₀ then P.eval (x q₀) * x q₀ else 0) fun q _ => by
    split_ifs with c
    exacts [by rw [c], by rw [(p q).2 c, zero_mul]], ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at e
  exact (e.resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨q₀, by simp⟩))).resolve_left fun z => (p q₀).1 z rfl
theorem exists_theta_addition_numerator {G : Type} [Group G] {Γ₀ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ₀) :
    ∃ (Q : Type) (_ : Fintype Q) (o : Q → G), Fintype.card Q ≤ T.card ∧ (∀ q, o q ∈ Λ) ∧ ∀ μ ∈ Λ, (∃ q, o q * μ ∈ Γ₀) ∧
      ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ₀ := by
  choose t t1 t2 using fun q : Λ ⧸ Γ₀.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rwa [← show t q = t q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)).trans
      (QuotientGroup.out_eq' q'))
  let _ := Fintype.ofInjective _ i
  exact ⟨_, inferInstance, fun q : Λ ⧸ Γ₀.subgroupOf Λ => (q.out.1)⁻¹, (Fintype.card_le_of_injective _ i).trans_eq (Fintype.card_coe T),
    fun q => inv_mem q.out.2, fun μ u => ⟨⟨QuotientGroup.mk ⟨μ, u⟩, (QuotientGroup.eq.1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨μ, u⟩ : Λ ⧸ Γ₀.subgroupOf Λ)) :)⟩, MulAction.toPerm (⟨μ, u⟩ : Λ), fun q => by
        rw [inv_inv, mul_assoc]
        exact (QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out _ (⟨μ, u⟩ : Λ) q).symm) :)⟩⟩

theorem polynomial_condition_of_prime_field (lv : F.CanonicalHeights_1) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) : cut_out_in_weight_translate_and_iterate := by
  rintro D Γ₀ Λ i δ V ⟨-, S, s1, s2⟩ - l1 n ⟨T, hT, hV⟩
  have weighted_projectors_mul_inverse := fun γ (u : γ ∈ Λ) => algebraic_adjoin_of_dimension_gap lv (l1 u)
  refine ⟨fun γ u => ⟨(· ∘ aeval_preserves_congruence γ⁻¹) '' T, Set.forall_mem_image.2 fun f v => (hT f v).imp fun k a =>
    ⟨a.1, is_form_comp_of_conjugate_mem (weighted_projectors_mul_inverse _ (inv_mem u)) a.2 (n _ (inv_mem u))⟩, Set.ext fun x => ⟨?_, fun v => ⟨arithmeticAction_1 γ⁻¹ x, hV.ge ⟨matrix_action_mem_of_maps_le lv (l1 (inv_mem u)) v.1,
      fun f w => (vanishing_iff_vanishing_on_translate lv (l1 (inv_mem u))).1 (v.2 _ ⟨f, w, rfl⟩)⟩, by simpa only [inv_inv] using inverse_action_action γ⁻¹ x⟩⟩⟩,
    {p | (∃ k ≤ i ^ 2 * δ, IsForm_1 D.L D.y₀ Λ k p) ∧ ∀ x ∈ mem_of_iterate_smul_relation Λ V, ∀ B, IntegralDifferentialBasis D.L D.y₀ x B → p B = 0}, fun _ => And.left,
    Set.ext fun y => ⟨fun u => ⟨u.elim fun γ ⟨a, x, b, e⟩ => e.symm ▸ matrix_action_mem_of_maps_le lv (l1 a) (hV.le b).1, fun p v => v.2 y u⟩,
      fun u => by_contra fun ny => ?_⟩⟩
  · rintro ⟨x, v, rfl⟩
    exact ⟨matrix_action_mem_of_maps_le lv (l1 u) (hV.le v).1, Set.forall_mem_image.2 fun f w => (vanishing_iff_vanishing_on_translate lv (l1 (inv_mem u))).2
      (by rw [inverse_action_action]; exact (hV.le v).2 f w)⟩
  obtain ⟨Q, _, o, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := exists_theta_addition_numerator fun γ u => s2 γ (weighted_projectors_mul_inverse γ u)
  replace def_101 := def_101.trans s1
  obtain ⟨B₀, evr_100, blm_100⟩ := tor fr u.1
  have : ∀ q, ∃ f ∈ T, f (aeval_preserves_congruence (o q) B₀) ≠ 0 := fun q => by_contra fun z => ny ⟨_, inv_mem (ist_100 q), _, hV.ge
    ⟨matrix_action_mem_of_maps_le lv (l1 (ist_100 q)) u.1, fun f w => (hT f w).elim fun k a => (vanishing_iff_vanishing_on_translate lv (l1 (ist_100 q))).1 (blm_100 _ _ _ (is_form_comp_of_conjugate_mem (weighted_projectors_mul_inverse _ (ist_100 q)) a.2 (n _ (ist_100 q)))
      (by_contra fun e => z ⟨f, w, e⟩))⟩, (inverse_action_action _ y).symm⟩
  choose f f1 f2 using this
  choose k shifted_commutator_sandwich_eq_zero mul_106 using fun q => hT _ (f1 q)
  obtain ⟨K, h, K1, h1, h2, h3⟩ : ∃ K h, K ≤ i * δ ∧ IsForm_1 D.L D.y₀ Γ₀ K h ∧ h B₀ ≠ 0 ∧
      ∀ x ∈ mem_of_iterate_smul_relation Λ V, ∀ B, IntegralDifferentialBasis D.L D.y₀ x B → h B = 0 := by
    refine ⟨_, _, (Finset.sum_le_card_nsmul _ _ δ fun q _ => shifted_commutator_sandwich_eq_zero q).trans (Nat.mul_le_mul_right δ def_101),
      is_form_prod Finset.univ fun q => is_form_comp_of_conjugate_mem (weighted_projectors_mul_inverse _ (ist_100 q)) (mul_106 q) (n _ (ist_100 q)), (Finset.prod_apply _ _ _).trans_ne
        (Finset.prod_ne_zero_iff.2 fun q _ => f2 q), ?_⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    obtain ⟨q, c⟩ := (matrix_criterion_of_valuation_reduction γ a).1
    exact (vanishing_iff_vanishing_on_translate lv (l1 a)).1 fun B v => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      ((congrArg (f q) (paired_matrix_action_mul _ _ B).symm).trans (((mul_106 q).inv _ c x B v).trans ((hV.le b).2 _ (f1 q) B v))))
  obtain ⟨q₀, c⟩ := (matrix_criterion_of_valuation_reduction 1 (one_mem _)).1
  rw [mul_one] at c
  refine h2 ((h1.inv _ c y B₀ evr_100).symm.trans (dot_product_pos_of_intertwining (fun q => h (aeval_preserves_congruence (o q) B₀)) (fun j hj => ?_) q₀))
  have a := Finset.sum_induction (s := Finset.univ) (fun q => (h ∘ aeval_preserves_congruence (o q)) ^ (j + 1)) (IsForm_1 D.L D.y₀ Γ₀ (K * (j + 1)))
    (fun _ _ => is_form_add) eq_zero_of_ne_nonzero fun q _ => is_form_pow (is_form_comp_of_conjugate_mem (weighted_projectors_mul_inverse _ (ist_100 q)) h1 (n _ (ist_100 q))) _
  refine (Finset.sum_apply B₀ _ fun q => (h ∘ aeval_preserves_congruence (o q)) ^ (j + 1)).symm.trans (u.2 _ ⟨⟨_, (Nat.mul_le_mul K1 (hj.trans_le def_101)).trans_eq
    (by ring), a.holo, a.wt, fun μ v x B w => ?_, a.bdd⟩, fun x ⟨γ, v, z, b, e⟩ B w => ?_⟩ B₀ evr_100)
  · obtain ⟨π, p⟩ := (matrix_criterion_of_valuation_reduction μ v).2
    have e : ∀ q, h (aeval_preserves_congruence (o (π q)) (aeval_preserves_congruence μ B)) = h (aeval_preserves_congruence (o q) B) := fun q => (congrArg h (show _ = aeval_preserves_congruence (o (π q) * μ * (o q)⁻¹) (aeval_preserves_congruence (o q) B) by
      rw [← paired_matrix_action_mul, ← paired_matrix_action_mul, inv_mul_cancel_right])).trans (h1.inv _ (p q) _ _ (exists_transformed_coordinate_family (weighted_projectors_mul_inverse _ (ist_100 q)) w))
    exact (Finset.sum_apply (aeval_preserves_congruence μ B) _ _).trans (((π.sum_comp fun q => h (aeval_preserves_congruence (o q) (aeval_preserves_congruence μ B)) ^ (j + 1)).symm.trans
      (Finset.sum_congr rfl fun q _ => congrArg (· ^ (j + 1)) (e q))).trans (Finset.sum_apply B _ fun q => (h ∘ aeval_preserves_congruence (o q)) ^ (j + 1)).symm)
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ ⟨_, mul_mem (ist_100 q) v, z, b, (congrArg (arithmeticAction_1 (o q)) e).trans
      (matrix_mul_action_eq_comp_apply _ _ z).symm⟩ _ (exists_transformed_coordinate_family (weighted_projectors_mul_inverse _ (ist_100 q)) w))).trans (zero_pow j.succ_ne_zero)
end PolynomialMethods.B.rational_matrix_point_condition
