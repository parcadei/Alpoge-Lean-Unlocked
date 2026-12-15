import Mathlib
import P.TransposeMulFormEqFormMul_M35258

set_option autoImplicit false

namespace PolynomialMatrix_4.analytic_function_continuity_condition

open ContinuousDifferentiability_1.K ContinuousDifferentiability_1.K.ContinuousDerivative_3 ContinuousDifferentiability_1.K.ContinuousDifferential_2 ContinuousDifferentiability_1.K.DifferentialContinuity_1 ContinuousDifferentiability_1.K.DifferentiableMaps_1 ContinuousDifferentiability_1.K.ContinuousDifferentials Set Module Function Filter Topology
open LinearApproximation (Mie_100 W pull WeightedIrreducibilityBounds)

section
variable {X V Λ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Λ]

theorem local_inverse_near_fiber (hd : finrank ℝ X = finrank ℝ V) {Φ : X → V} (h : ContDiff ℝ 1 Φ) {D : Set X} (h_loc_16357 : IsOpen D)
    (cartan_type_d_apply : Dense D) (Z : Finset X) {y : V} (int_109 : ∀ x ∈ Z, x ∈ EquivariantDomainMap univ Φ ∧ Φ x = y) {O : Set X} (h_loc_24446 : IsOpen O)
    (hO : ∀ x ∈ Z, x ∈ O) : ∃ᶠ v in 𝓝 y, v ∈ residue_polynomial_condition (O ∩ D) Φ Z.card := by
  classical
  induction Z using Finset.induction_on generalizing O with
  | empty => exact Frequently.of_forall fun v => ⟨∅, le_rfl, by simp⟩
  | insert x Z hx ih =>
    obtain ⟨A, B, h_loc_16640, h_loc_11509, hA, hB, analytic_comparison_of_trace⟩ := SeparatedNhds.of_singleton_finset hx
    have m := int_109 x (Finset.mem_insert_self x Z)
    have e : residue_polynomial_condition (O ∩ A) Φ 1 ∈ 𝓝 y := (is_open_regular_locus hd (h_loc_24446.inter h_loc_16640) h.contDiffOn).mem_nhds ⟨{x}, le_rfl, fun z hz =>
      Finset.mem_singleton.1 hz ▸ ⟨⟨⟨hO x (Finset.mem_insert_self x Z), hA rfl⟩, m.1.2⟩, m.2⟩⟩
    refine frequently_iff.2 fun {T} hT => ?_
    obtain ⟨v, ⟨v1, Y, mixed_anticommutator_eq_scaled_delta, y2⟩, v2⟩ := frequently_iff.1 (ih (fun z hz => int_109 z (Finset.mem_insert_of_mem hz)) (h_loc_24446.inter h_loc_11509)
      fun z hz => ⟨hO z (Finset.mem_insert_of_mem hz), hB hz⟩) (inter_mem (interior_mem_nhds.2 hT) e)
    obtain ⟨z, hz⟩ := Finset.card_pos.1 mixed_anticommutator_eq_scaled_delta
    obtain ⟨w, ⟨tez_100, twm_100, Y', analytic_tensor_entry, invariant_period_coefficient⟩, h_le_6298⟩ := cartan_type_d_apply.inter_open_nonempty _ ((domain_map_condition_of_cont_diff hd (h_loc_24446.inter h_loc_16640) h.contDiffOn).1.inter
      (((isOpen_interior (s := T)).inter (is_open_regular_locus (N := Z.card) hd ((h_loc_24446.inter h_loc_11509).inter h_loc_16357) h.contDiffOn)).preimage h.continuous))
      ⟨z, (y2 z hz).1, by rw [mem_preimage, (y2 z hz).2]; exact ⟨v1, v2⟩⟩
    refine ⟨Φ w, interior_subset twm_100, insert w Y', ?_, Finset.forall_mem_insert _ _ _ |>.2
      ⟨⟨⟨⟨tez_100.1.1, h_le_6298⟩, tez_100.2⟩, rfl⟩, fun u hu => ⟨⟨⟨(invariant_period_coefficient u hu).1.1.1.1, (invariant_period_coefficient u hu).1.1.2⟩, (invariant_period_coefficient u hu).1.2⟩, (invariant_period_coefficient u hu).2⟩⟩⟩
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem fun hw =>
      disjoint_left.1 analytic_comparison_of_trace tez_100.1.2 (invariant_period_coefficient w hw).1.1.1.2]
    exact Nat.succ_le_succ analytic_tensor_entry

theorem smooth_family_differential_estimate {C : ScaledLaurentMonomialData X} {d B N : ℕ} (hC : Smooth_1 C) (hU : C.U = univ) (hB : prime_transform_condition (C.ext Λ) d B)
    (hd : finrank ℝ X = finrank ℝ V) {r : X → Λ} (hr : Differentiable ℝ r) {p : X × Λ → Λ} (pp : differential_order_condition_1 (C.ext Λ) d p)
    (p0 : ∀ x, p (x, r x) = 0) {F : X × Λ → V} (graded_generator_bound : differential_order_condition_1 (C.ext Λ) d F) {D : Set X} {y : V}
    (hD : ∀ x ∈ D, ∀ τ, HasDerivAt (fun t : ℝ => p (x, r x + t • τ)) 0 0 → τ = 0)
    (hy : y ∈ residue_polynomial_condition D (fun x => F (x, r x)) N) : N ≤ B := by
  classical
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hy
  have m : ∀ q, q ∈ (C.ext Λ).U := fun q => ⟨hU ▸ trivial, trivial⟩
  refine (map_zeta_ratio_inv_action.trans (Finset.card_image_of_injective Z (f := fun x => (x, r x)) fun _ _ e => congrArg Prod.fst e).ge).trans
    (hB _ (fun q => (F q - y, p q)) (differential_order_closure (fun l => .congr (fun q _ => (map_sub l _ _).trans (sub_eq_add_neg _ _))
      (.add (graded_generator_bound l) (.mono d.zero_le (.const (-l y))))) pp) _ fun q hq => ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  have pri_104 := (differentiable_at_of_order coordinate_field_property (smooth_ext hC) graded_generator_bound (m (x, r x))).hasFDerivAt
  have dp := (differentiable_at_of_order coordinate_field_property (smooth_ext hC) pp (m (x, r x))).hasFDerivAt
  have bounded_complexity_of_uniform_implication := (hasFDerivAt_id x).prodMk (hr x).hasFDerivAt
  refine ⟨m _, Prod.ext (sub_eq_zero.2 (determinant_product_equations_of_fintype x hx).2) (p0 x), bijective_of_injective_of_finrank_eq (by simp [hd]) ?_⟩
  rw [((pri_104.sub_const y).prodMk dp).fderiv, injective_iff_map_eq_zero]
  intro ζ e
  have e1 : fderiv ℝ p (x, r x) (ζ.1, fderiv ℝ r x ζ.1) = 0 := DFunLike.congr_fun ((dp.comp x bounded_complexity_of_uniform_implication).unique
    ((hasFDerivAt_const 0 x).congr_of_eventuallyEq (Eventually.of_forall p0))) ζ.1
  have e2 := sub_eq_zero.1 (hD x (determinant_product_equations_of_fintype x hx).1.1 (ζ.2 - fderiv ℝ r x ζ.1) ((dp.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 x).prodMk (((hasDerivAt_id 0).smul_const _).const_add (r x))) (by simp)).congr_deriv (by
      rw [show ((0 : X), (1 : ℝ) • (ζ.2 - fderiv ℝ r x ζ.1)) = ζ - (ζ.1, fderiv ℝ r x ζ.1) from Prod.ext (by simp) (by simp),
        map_sub, e1, sub_zero]
      exact congrArg Prod.snd e)))
  have spe_100 : ζ.1 = 0 := (injective_iff_map_eq_zero _).1 (determinant_product_equations_of_fintype x hx).1.2 _ (by
    rw [HasFDerivAt.fderiv (f := fun x => F (x, r x)) (pri_104.comp x bounded_complexity_of_uniform_implication)]
    exact (congrArg (fderiv ℝ F (x, r x)) (show (ζ.1, fderiv ℝ r x ζ.1) = ζ from Prod.ext rfl e2.symm)).trans
      (congrArg Prod.fst e))
  exact Prod.ext spe_100 (e2.trans (by rw [spe_100, map_zero]; rfl))

omit [FiniteDimensional ℝ Λ] in
theorem embedded_polynomial_family_bound {I κ ν : Type} [Fintype I] [Fintype κ] {n S : ℕ} {L L' : List (Mie_100 I)} {φ : ν → polynomial_index_type_3 I} (hE : Ext L φ L')
    (hL : ∀ f ∈ L, WeightedIrreducibilityBounds f) (hφ : ∀ a, admissible_polynomial_index (φ a)) (e : Fin n × I ↪ κ) (r : (κ → ℝ) → Λ)
    (hr : ∀ i a, ∃ l : Λ →L[ℝ] ℂ, ∀ x, φ a (x ∘ fun j => e (i, j)) = l (r x)) {H : κ → Mie_100 κ} {P : Finset (κ → ℝ)}
    (hH : ∀ i, H i ∈ W (eventually_distance_bound_of_rationality e L') ^ S) (hP : ∀ p ∈ P, (∀ i, H i p = 0) ∧ LinearApproximation.EquivariantDomainMap H p) :
    ∃ F : (κ → ℝ) × Λ → κ → ℝ, differential_order_condition_1 ((lie_word_valuation_family (eventually_distance_bound_of_rationality e L)).ext Λ) S F ∧ ContDiff ℝ 1 (fun x => F (x, r x)) ∧
      ∀ x ∈ P, x ∈ EquivariantDomainMap univ (fun x => F (x, r x)) ∧ F (x, r x) = 0 := by
  have cont_diff_at_smul_fderiv_apply := smooth_lie_word_family (bounds_preserved_by_family_extension e (L := L') fun f hf k => by
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    exacts [hL f u k, Complex.reCLM.contDiff.comp (hφ a k), Complex.imCLM.contDiff.comp (hφ a k)])
  have h_loc_20596 := fun i => generated_degree_bound_of_mem_pow S _ (hH i)
  obtain ⟨F, f1, f2⟩ := generated_degree_pullback (C := (lie_word_valuation_family (eventually_distance_bound_of_rationality e L)).ext Λ) (fun x => (x, r x)) 1 (by
    rintro _ (⟨i, rfl⟩ | u)
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩), fun _ _ => rfl⟩
    obtain ⟨i, f, hf, rfl⟩ := mem_pull_family_iff.1 u
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inr (mem_pull_family_iff.2 ⟨i, f, u, rfl⟩), rfl⟩), fun _ _ => rfl⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.reCLM.comp l, rfl⟩), fun x _ => congrArg Complex.re (h x)⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.imCLM.comp l, rfl⟩), fun x _ => congrArg Complex.im (h x)⟩)
    (differential_order_of_coordinates (F := fun x i => H i x) h_loc_20596)
  refine ⟨F, one_mul S ▸ f1, ?_⟩
  simp only [← f2 _ trivial]
  exact ⟨contDiffOn_univ.1 (cont_diff_on_of_differential_order cont_diff_at_smul_fderiv_apply (differential_order_of_coordinates h_loc_20596)), fun x hx =>
    ⟨⟨trivial, (equivariant_domain_map_iff_injective_fderiv cont_diff_at_smul_fderiv_apply h_loc_20596 x).1 (hP x hx).2⟩, funext (hP x hx).1⟩⟩
end

theorem modular_matrix_regularity : residue_ring_matrix_condition := by
  intro I _ _ L L' c b ν _ φ q hb h hL hν hφ hq h0 hD hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  have a := transpose_mul_form_eq_form_mul (hb.trans h1)
  have s : S * S * 2 + S + S ≤ S ^ 4 := by
    nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  have cont_diff_at_smul_fderiv_apply := smooth_lie_word_family (bounds_preserved_by_family_extension e hL)
  have period_growth_bounds : ∀ w : Fin n × ν, ContDiff ℝ 1 fun x : κ → ℝ => φ w.2 (x ∘ fun j => e (w.1, j)) := fun w =>
    (hφ w.2 1).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  obtain ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := embedded_polynomial_family_bound hE hL hφ e (fun x (w : Fin n × ν) => φ w.2 (x ∘ fun j => e (w.1, j)))
    (fun i a => ⟨.proj (i, a), fun _ => rfl⟩) hH hP
  let D : Fin n × ν → Set (κ → ℝ) := fun w => (fun x => x ∘ fun j => e (w.1, j)) ⁻¹'
    {x | ∑ k ∈ Finset.range b, (k + 1) * q w.2 (k + 1) x * φ w.2 x ^ k ≠ 0}
  have h_loc_16357 : ∀ w, IsOpen (D w) := fun w => isOpen_ne_fun (continuous_finset_sum _ fun k _ => (continuous_const.mul
    (contDiffOn_univ.1 (cont_diff_on_of_differential_order cont_diff_at_smul_fderiv_apply (polynomial_bound_reindex_1 e w.1 (hq w.2 (k + 1))))).continuous).mul ((period_growth_bounds w).continuous.pow k))
    continuous_const
  obtain ⟨y, hy⟩ := (local_inverse_near_fiber rfl f2 (isOpen_iInter_of_finite h_loc_16357) (dense_iInter_of_isOpen h_loc_16357 fun w => (hD w.2).preimage
    ((ContinuousLinearMap.pi fun j => (.proj (e (w.1, j)) : (κ → ℝ) →L[ℝ] ℝ)).isOpenMap
      (Injective.surjective_comp_right (e.injective.comp (Prod.mk_right_injective w.1))))) P map_ring_bifiltration_exp_mul_exp isOpen_univ
    fun _ _ => trivial).exists
  have mul := (coordinate_field_property _ ((lie_word_valuation_family (eventually_distance_bound_of_rationality e L)).ext (Fin n × ν → ℂ))).2.2.2.2.2.2
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ w k, differential_order_condition_1 ((lie_word_valuation_family (eventually_distance_bound_of_rationality e L)).ext (Fin n × ν → ℂ)) k fun p => p.2 w ^ k := fun w k => by
    induction k with
    | zero => exact fun l => .congr (fun _ _ => congrArg l (pow_zero _)) (.const (l 1))
    | succ k ih => simpa only [pow_succ] using mul k 1 _ (fun p => p.2 w) ih fun l => .gen (Or.inr ⟨l.comp (.proj w), rfl⟩)
  refine (smooth_family_differential_estimate cont_diff_at_smul_fderiv_apply rfl (refinement_max_limit h hL e h1 h3 (2 ^ S) _ ?_) rfl (differentiable_pi.2 fun w => (period_growth_bounds w).differentiable one_ne_zero)
    (p := fun p w => ∑ k ∈ Finset.range (b + 1), q w.2 k (p.1 ∘ fun j => e (w.1, j)) * p.2 w ^ k) (fun l => ?_)
    (fun x => funext fun w => h0 _ _) (differential_order_mono_1 f1 (by omega)) (fun x hx τ u => funext fun w => ?_) hy).trans ?_
  · have := Nat.mul_le_mul h3 (hν.trans h1)
    simp only [finrank_pi_fintype, Complex.finrank_real_complex, finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    omega
  · refine .congr (fun p _ => ?_) (generated_degree_finset_sum Finset.univ fun w => generated_degree_finset_sum Finset.univ fun k : Fin (b + 1) =>
      (mul b k _ _ (fun l => generated_degree_bound_ext (polynomial_bound_reindex_1 e w.1 (hq w.2 k) l)) (exists_uniform_valuation_bound_of_is_algebraic w k) (l.comp (.single ℝ (fun _ => ℂ) w))).mono (by omega))
    rw [← ContinuousLinearMap.sum_comp_single (L := l)]
    exact Finset.sum_congr rfl fun w _ => (congrArg _ (Finset.sum_range _)).trans (map_sum _ _ _)
  · have v := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (b + 1)) => ((((hasDerivAt_id (0 : ℝ)).smul_const (τ w)).const_add
      (φ w.2 (x ∘ fun j => e (w.1, j)))).fun_pow k).const_mul (q w.2 k (x ∘ fun j => e (w.1, j)))).unique
        (hasDerivAt_pi.1 u w)
    refine (mul_eq_zero.1 (Eq.trans ?_ v)).resolve_left (mem_iInter.1 hx.2 w)
    rw [Finset.sum_range_succ', Finset.sum_mul]
    simp [mul_assoc, mul_left_comm]
  · exact (norm_word_sum_le le_rfl (max_le le_rfl (by omega))).trans (refinement_add c 1 S).le

end PolynomialMatrix_4.analytic_function_continuity_condition
