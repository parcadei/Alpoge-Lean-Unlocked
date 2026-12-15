import P.ExistsGluedResidueData_M38800
import P.DualDerivationBasis_M66537
import P.ExistsRightInverseMinorBound_M98117

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SelfAdjointLieProjection
open Matrix Filter finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l m m' m'' p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : transform_compatible n A} {u : Fin m → A}

variable (p H Λ a) in
structure SplitAdicFrameConditions : Prop where
  pad : comm_ring_condition p R
  exists_unique_adic_variable_lift : SplitInvariantFrame p a.t
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  is_algebraic_of_forall_valuation_subrings : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
theorem local_condition_of_mem_1 (h : a.AffineRelationSystem p H μ Λ) : SplitAdicFrameConditions p H Λ a := ⟨h.pad.1, h.exists_unique_adic_variable_lift, h.dt, h.sub, h.is_algebraic_of_forall_valuation_subrings⟩
theorem ad_linear_combination_map (c : Fin m → A) : ad H.L A (∑ j, c j • fun r => x (a.A j r)) = ∑ j, c j • (ad H.L R (a.A j)).map x := by
  simp only [L.ad_sum_1, L.ad_smul_of_comm_ring, ← map_matrix_ad]; rfl
theorem self_adjoint_lie_projection_map_1 (f : A →+* A') {I' : Ideal A'} (l : I ≤ I'.comap f) (h : SelfAdjointLieProjection H a I x x' Y) :
    SelfAdjointLieProjection H a I' (f.comp x) (f.comp x') (Y.map f) := ⟨fun r => by simpa using l (h.1 r), h.2.elim fun q h =>
  ⟨f ∘ q, fun J => by simpa using congrArg f (h.1 J), fun k => (h.2 k).mono fun N t i j => by
    simpa [Matrix.sum_apply] using Ideal.le_comap_pow f k (Ideal.pow_right_mono l k (t i j))⟩⟩
theorem differential_transition_mul {c : ScaledLaurentMonomialData n m'' R''} {d : DualDerivationBasis A} {y z} (h : differential_transform_compatible H a b d x y Y) (k : differential_transform_compatible H b c d y z Y') :
    differential_transform_compatible H a c d x z (Y' * Y) := by
  rw [differential_transform_compatible, PeriodGrowthBounds.derivation_map_matrix_mul, ← mul_assoc, ← k, add_mul, mul_assoc Y' _ Y, ← h, mul_add, add_assoc, mul_assoc]
theorem frobenius_lifts_congruent {φ : A →+* A} {ψ : R →+* R} (h : Lift p φ) (k : Lift p ψ) : dist_le_of_observable_family_close (.span {(p : A)}) (x.comp ψ) (φ.comp x) :=
  fun f => by simpa using sub_mem (h (x f)) (Ideal.mem_span_singleton.2
    (by simpa using map_dvd x (Ideal.mem_span_singleton.1 (k f))) : x (ψ f) - x f ^ p ∈ _)
theorem witt_lift_of_coordinate_congruence (f : A →+* A') : Ideal.span {(p : A)} ≤ (Ideal.span {(p : A')}).comap f :=
  (Ideal.span_singleton_le_iff_mem _).2 (by simp)
theorem bounded_matrix_comparison_of_odd_prime (hp : p.Prime) (o : p ≠ 2) (h : comm_ring_condition p A) : BoundedMatrixComparison p (.span {(p : A)}) (p : A) := by
  have := h.2
  obtain ⟨q, hq⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv hp (Ideal.mem_span_singleton_self (p : A)) o
  exact ⟨h.1, h.1, h.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _, q, fun j => (hq j).1,
    fun j => Ideal.mem_span_singleton.2 ((dvd_pow_self _ (by omega)).trans (hq _).2), fun k =>
      (eventually_ge_atTop (2 * k)).mono fun j l => by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (pow_dvd_pow _ (by omega)).trans (hq j).2⟩
def bounded_comparison_of_total_degree (hp : p.Prime) (h : BoundedMatrixComparison p I π) : InseparableResidueComparison A :=
  have := h.2.2.1
  adic_complete_of_valuation_convergence hp h.2.2.2.1 h.1 h.2.1 h.2.2.2.2.2.choose_spec.1 h.2.2.2.2.2.choose_spec.2.2
namespace SplitAdicFrameConditions
variable (o : SplitAdicFrameConditions p H Λ a)
include o
theorem value_direct_sum_ge_log_card [IsHausdorff I A] (differential_lie_comparison_reindex : (p : A) ∈ I) (δ : DualDerivationBasis A) (f : R) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  o.exists_unique_adic_variable_lift.value_direct_sum_ge_log_card differential_lie_comparison_reindex (δ := δ.toLinearMap.toAddMonoidHom.comp x) (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) o.dt f
def common_zero_iff_of_span_eq : PeriodGrowthBounds R (Fin n) m where
  d := a.d
  B i := ad H.L R (a.A i)
  adjoint_commutator_estimate i j f := have := o.pad.2
    sub_eq_zero.1 ((o.value_direct_sum_ge_log_card (x := .id R) (Ideal.mem_span_singleton_self _) ⁅a.d i, a.d j⁆ f).trans (by
      simp [Derivation.commutator_apply, o.dt, apply_ite (a.d _)]))
  is_algebraic_of_forall_valuation_subrings i j := by
    have e : ∀ i j, (ad H.L R (a.A j)).map (a.d i) = ad H.L R (a.d i ∘ a.A j) := fun i j => by
      ext; simp [ad_entry, mul_comm]
    rw [e, e, add_comm _ (ad H.L R (a.A i) * _), ← sub_eq_sub_iff_add_eq_add, ← L.ad_sub_1, ← L.ad_mul_vec_eq_commutator]
    exact congrArg _ (funext (o.is_algebraic_of_forall_valuation_subrings i j))
theorem residue_coordinate_eq : ∀ w, RankedValueSpace.exists_glued_residue_data H a w = o.common_zero_iff_of_span_eq.exists_glued_residue_data w
  | [] => rfl
  | i :: w => by rw [RankedValueSpace.exists_glued_residue_data, residue_coordinate_eq w]; rfl
theorem derivation_compatibility_of_basis [IsHausdorff I A] (differential_lie_comparison_reindex : (p : A) ∈ I) {η : R' →+* R} {Γ : transform_compatible n R}
    (h : ∀ i, differential_transform_compatible H a b (a.d i) (.id R) η Γ) (d : DualDerivationBasis A) : differential_transform_compatible H a b d x (x.comp η) (Γ.map x) := by
  simp only [differential_transform_compatible, ad_linear_combination_map, RingHom.id_apply, o.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, RingHom.coe_id, Matrix.map_id] at h ⊢
  rw [show (Γ.map x).map d = ∑ j, d (x (a.t j)) • (Γ.map (a.d j)).map x by
    ext i j; simpa [Matrix.sum_apply] using o.value_direct_sum_ge_log_card differential_lie_comparison_reindex d _, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add x), h, RingHom.comp_apply,
    o.value_direct_sum_ge_log_card differential_lie_comparison_reindex d (η _), Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_mul, ← smul_mul_assoc]
  congr 1; ext i j; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
theorem algebraic_adjoin_of_dimension_gap (F : InseparableResidueComparison A) : valuation_transform_condition H Λ (o.common_zero_iff_of_span_eq.Y F x u) := by
  have j : ∀ w, GermExpressionBound H Λ (o.common_zero_iff_of_span_eq.exists_glued_residue_data w) := fun w => by
    induction w with
    | nil => exact one_action_witt_lift.2
    | cons i w ih => exact GermExpressionBound.add (fun r s e => ih r s fun z => e ((congrArg (a.d i) z).trans (map_zero _)))
                      (ih.mul (valuation_tuple_equivalent.ad (o.sub i)) fun _ s _ t => add_mem s t)
  have s : ∀ (B : Type) [CommRing B] (M : transform_compatible n B) k, ∑ l, M l k • finite_type_countable_fibre_relations (H.L.c l) = ad H.L B (M *ᵥ Pi.single k 1) :=
    fun B _ M k => by simp [ad]
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((o.common_zero_iff_of_span_eq.automorphy_factor_action o.dt (-u)).2.symm.trans
    (by rw [add_neg_cancel, PeriodGrowthBounds.value_zero_eq_one]))), fun v => ?_⟩, fun r c e =>
    by_contra fun z => e ((o.common_zero_iff_of_span_eq.matrix_eq_period_product F x u r c).trans ((congrArg (F.S u) (funext fun J => (congrArg x
      (by_contra fun t => z (j _ r c t))).trans (map_zero x))).trans (map_zero _)))⟩
  have := o.common_zero_iff_of_span_eq.conjugation_basis_expansion F x u H.L.c fun i k => by
    rw [s, ← show ad H.L R (Pi.single k 1) = finite_type_countable_fibre_relations (H.L.c k) by simp [ad, Pi.single_apply]]; exact (L.ad_mul_vec_eq_commutator _ _).symm
  simp only [s] at this
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum, L.ad_sum_1, Finset.sum_mul]
  simp only [mulVec_smul, L.ad_smul_of_comm_ring, smul_mul_assoc, ← this]
  simp only [ad, Finset.mul_sum, mul_smul_comm]
variable (hp : p.Prime) (h : BoundedMatrixComparison p I π)
include hp h
theorem addition_formula_derivatives (dyadic_quadratic_valuation_bound : dist_le_of_observable_family_close I x x') (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i) :
    o.common_zero_iff_of_span_eq.lie_projection_bound_mono (bounded_comparison_of_total_degree hp h) x u = x' ∧ ∀ Y, SelfAdjointLieProjection H a I x x' Y ↔ Y = o.common_zero_iff_of_span_eq.Y (bounded_comparison_of_total_degree hp h) x u := by
  have := h.2.2.1
  have q : ∀ J, (∏ i, (J i).factorial) • ((bounded_comparison_of_total_degree hp h).co J * InseparableResidueComparison.local_congruence_of_intertwining u J) = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i := fun J => by
    rw [← smul_mul_assoc, InseparableResidueComparison.co_mul_vec_eq_map_of_real_mul_vec, ← Finset.prod_pow_eq_pow_sum, InseparableResidueComparison.local_congruence_of_intertwining, ← Finset.prod_mul_distrib]
    simp only [hu, add_sub_cancel_left, mul_pow]; rfl
  have t : ∀ k, ∀ᶠ N in atTop, growth_subalgebra.coordinate_integrality_condition_1 (I ^ k) (o.common_zero_iff_of_span_eq.Y (bounded_comparison_of_total_degree hp h) x u) (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      ((bounded_comparison_of_total_degree hp h).co J * InseparableResidueComparison.local_congruence_of_intertwining u J) • (RankedValueSpace.exists_glued_residue_data H a (exists_eventual_affine_exponent J)).map x) := fun k => eventually_all.2 fun i => eventually_all.2 fun j =>
    ((tendsto_atTop_finset_of_monotone (fun _ _ l => Fintype.piFinset_subset _ _ fun _ => Finset.range_mono l) fun J =>
      ⟨∑ i, J i + 1, Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))⟩).eventually
      ((bounded_comparison_of_total_degree hp h).InvariantLieSubalgebra u (fun J => x (o.common_zero_iff_of_span_eq.exists_glued_residue_data (exists_eventual_affine_exponent J) i j)) k)).mono fun N e => by
        simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, PeriodGrowthBounds.matrix_eq_period_product, o.residue_coordinate_eq, smul_eq_mul,
          mul_assoc] using! e
  refine ⟨o.exists_unique_adic_variable_lift.ext h.2.2.2.1 (fun f => by
    simpa using sub_mem (I.mem_of_dvd ((o.common_zero_iff_of_span_eq.projection_matrix_congruences (bounded_comparison_of_total_degree hp h) x u).1 f) h.2.2.2.2.1) (dyadic_quadratic_valuation_bound f))
    fun i => (o.common_zero_iff_of_span_eq.projection_on_dual_coordinates _ x u o.dt i).trans (hu i).symm, fun Y => ⟨fun ⟨_, q', e, s⟩ => ?_, fun e => e ▸ ⟨dyadic_quadratic_valuation_bound, _, q, t⟩⟩⟩
  obtain rfl : q' = _ := funext fun J => (bounded_comparison_of_total_degree hp h).compressed_linear_combination (Finset.prod_ne_zero_iff.2 fun i _ => (J i).factorial_ne_zero)
    ((e J).trans (q J).symm)
  exact Matrix.ext fun i j => sub_eq_zero.1 (eq_zero_of_mem_all_ideal_powers (I := I) fun k => ((s k).and (t k)).exists.elim fun N c =>
    (congrArg (· ∈ I ^ k) (sub_sub_sub_cancel_right _ _ _)).mp (sub_mem (c.1 i j) (c.2 i j)))
theorem commutator_of_weight_vector (dyadic_quadratic_valuation_bound : dist_le_of_observable_family_close (.span {π}) x x') : ∃ u, (∀ i, x' (a.t i) = x (a.t i) + π * u i) ∧
    o.common_zero_iff_of_span_eq.lie_projection_bound_mono (bounded_comparison_of_total_degree hp h) x u = x' ∧ ∀ Y, SelfAdjointLieProjection H a I x x' Y ↔ Y = o.common_zero_iff_of_span_eq.Y (bounded_comparison_of_total_degree hp h) x u := by
  choose u hu using fun i => Ideal.mem_span_singleton.1 (dyadic_quadratic_valuation_bound (a.t i))
  exact ⟨u, fun i => eq_add_of_sub_eq' (hu i), o.addition_formula_derivatives hp h (fun f => (Ideal.span_singleton_le_iff_mem _).2 h.2.2.2.2.1 (dyadic_quadratic_valuation_bound f))
    fun i => eq_add_of_sub_eq' (hu i)⟩
variable (dyadic_quadratic_valuation_bound : dist_le_of_observable_family_close (.span {π}) x x')
include dyadic_quadratic_valuation_bound
theorem exists_unique_self_adjoint_projection : ∃! Y, SelfAdjointLieProjection H a I x x' Y := (o.commutator_of_weight_vector hp h dyadic_quadratic_valuation_bound).elim fun _ k => ⟨_, (k.2.2 _).2 rfl, fun _ => (k.2.2 _).1⟩
variable (t : SelfAdjointLieProjection H a I x x' Y)
include t
theorem projection_congruent_one : valuation_transform_condition H Λ Y ∧ ∀ i j, π ∣ (Y - 1) i j := (o.commutator_of_weight_vector hp h dyadic_quadratic_valuation_bound).elim fun u k => (k.2.2 _).1 t ▸
  ⟨o.algebraic_adjoin_of_dimension_gap _, (o.common_zero_iff_of_span_eq.projection_matrix_congruences (bounded_comparison_of_total_degree hp h) x u).2⟩
theorem lie_projection_comp (md' : dist_le_of_observable_family_close (.span {π}) x' x'') (t' : SelfAdjointLieProjection H a I x' x'' Y') : SelfAdjointLieProjection H a I x x'' (Y' * Y) := by
  obtain ⟨u, a1, rfl, a2⟩ := o.commutator_of_weight_vector hp h dyadic_quadratic_valuation_bound
  obtain ⟨v, evr_100, -, blm_100⟩ := o.commutator_of_weight_vector hp h md'
  refine ((o.addition_formula_derivatives hp h (u := u + v) (fun f => by simpa using add_mem (t'.1 f) (t.1 f)) fun i => ?_).2 _).2 ?_
  · rw [evr_100, a1, Pi.add_apply, mul_add, add_assoc]
  · rw [(a2 _).1 t, (blm_100 _).1 t', (o.common_zero_iff_of_span_eq.automorphy_factor_action o.dt v).2]
theorem projection_intertwines_base_change (o' : SplitAdicFrameConditions p H Λ' b) {η : R' →+* R} {Γ : transform_compatible n R} (fl : ∀ i, differential_transform_compatible H a b (a.d i) (.id R) η Γ)
    (t' : SelfAdjointLieProjection H b I (x.comp η) (x'.comp η) Y') : Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨v, evr_100, -, blm_100⟩ := o'.commutator_of_weight_vector hp h (x := x.comp η) (x' := x'.comp η) fun f => dyadic_quadratic_valuation_bound (η f)
  obtain ⟨u, -, rfl, a2⟩ := o.commutator_of_weight_vector hp h dyadic_quadratic_valuation_bound
  have := o.pad.2
  rw [(a2 _).1 t, (blm_100 _).1 t']
  exact (o.common_zero_iff_of_span_eq.linear_differential_operator_identity o'.common_zero_iff_of_span_eq η (fun k => η (b.t k)) (fun i => o'.value_direct_sum_ge_log_card (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => by simpa [differential_transform_compatible, ad_linear_combination_map, o.dt] using! fl i) evr_100).2
theorem differential_compatible_of_preserves_powers {d : DualDerivationBasis A} (c : d π = 0) (l : ∀ k, ∀ z ∈ I ^ k, d z ∈ I ^ k) : differential_transform_compatible H a a d x x' Y := by
  obtain ⟨u, a1, rfl, a2⟩ := o.commutator_of_weight_vector hp h dyadic_quadratic_valuation_bound
  have := h.2.2.1
  rw [differential_transform_compatible, (a2 _).1 t, (o.common_zero_iff_of_span_eq.derivation_map_of_solution ⟨c, l⟩ (o.value_direct_sum_ge_log_card h.2.2.2.1 d)).2, ad_linear_combination_map, ad_linear_combination_map]
  simp only [a1, map_add, d.leibniz, c, smul_zero, add_zero]
  exact sub_add_cancel _ _
theorem exists_matrix_linearization_mod_ideal {𝔟 : Ideal A} {k : ℕ} (l : I ^ k ≤ 𝔟) (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i)
    (s : ∀ i j, ∀ r ∈ I, r * (u i * u j) ∈ 𝔟) : (∀ f, ∃ e ∈ 𝔟, x' f = x f + π * (∑ j, u j * x (a.d j f) + e)) ∧
      ∃ e : transform_compatible n A, (∀ i j, e i j ∈ 𝔟) ∧ Y = 1 + π • (ad H.L A (∑ j, u j • fun r => x (a.A j r)) + e) := by
  obtain ⟨rfl, a2⟩ := o.addition_formula_derivatives hp h t.1 hu
  rw [(a2 _).1 t, ad_linear_combination_map]
  exact o.common_zero_iff_of_span_eq.exists_first_order_expansion (bounded_comparison_of_total_degree hp h) x u l fun i j K r e =>
    s i j r ((bounded_comparison_of_total_degree hp h).coefficient_quotient_mem_ideal h.2.2.2.2.1 h.2.2.2.2.2.choose_spec.2.1 i j K r e)
end SplitAdicFrameConditions
theorem derivation_mem_prime_span_pow (d : DualDerivationBasis A) (k : ℕ) : ∀ z ∈ Ideal.span {(p : A)} ^ k, d z ∈ Ideal.span {(p : A)} ^ k := by
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro _ ⟨z, rfl⟩
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem low (h : ∀ i j, π ∣ (Y - 1) i j) (i j : Fin n) (l : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : π ∣ Y i j := by
  simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) l.ne)] using h i j

theorem lie_projection_bound_mono : ranked_value_intermediate_field_condition := fun _ _ H s => (lie_word_functional_of_index_bounds s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h dyadic_quadratic_valuation_bound => by
  have o := local_condition_of_mem_1 ok
  refine ⟨o.exists_unique_self_adjoint_projection hp h dyadic_quadratic_valuation_bound, fun Y t => ?_⟩
  obtain ⟨evr_100, blm_100⟩ := o.projection_congruent_one hp h dyadic_quadratic_valuation_bound t
  have := h.2.2.1
  exact ⟨evr_100, fun i j => Ideal.mem_span_singleton.2 (blm_100 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).exists_weighted_intertwiner h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) evr_100 (low (e ▸ blm_100)), fun _ _ => o.lie_projection_comp hp h dyadic_quadratic_valuation_bound t⟩⟩
theorem linear_differential_operator_identity : padic_intertwiner_criterion := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_loc_15063 fl _ _ _ _ _ _ h dyadic_quadratic_valuation_bound t =>
  (local_condition_of_mem_1 ok).projection_intertwines_base_change hp h dyadic_quadratic_valuation_bound t (local_condition_of_mem_1 h_loc_15063) fl⟩
theorem differential_transform_identity (h : a.AffineRelationSystem p H μ Λ) (i : Fin m) : differential_transform_compatible H a a (a.d i) (.id R) a.φ a.G := by
  simpa [differential_transform_compatible, h.dt] using h.flat i
theorem projection_inverse_identities : ComplexMatrixHypotheses := fun _ _ H s => (lie_word_functional_of_index_bounds s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa affine_lie_morphism_of_torsion_fixed => by
  have o := local_condition_of_mem_1 ok
  have h := bounded_matrix_comparison_of_odd_prime hp (by have := (g.2 p μ hp l w).1; omega) pa
  have dyadic_quadratic_valuation_bound := fun x : R →+* A => frobenius_lifts_congruent (x := x) affine_lie_morphism_of_torsion_fixed ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.exists_unique_self_adjoint_projection hp h (dyadic_quadratic_valuation_bound x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨evr_100, blm_100⟩ := o.projection_congruent_one hp h (dyadic_quadratic_valuation_bound x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).exists_weighted_intertwiner h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) evr_100 (low blm_100)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ok.wn
  refine ⟨⟨_, siegel_arithmetic_action_mul c1 (map_aeval_matrix shifted_commutator_sandwich_eq_zero x), by rw [mul_106, Matrix.map_mul, map_canonical_polynomial, ← mul_assoc, c2, mul_assoc]⟩, fun d => differential_transition_mul
    (o.derivation_compatibility_of_basis h.2.2.2.1 (differential_transform_identity ok) d) (o.differential_compatible_of_preserves_powers hp h (dyadic_quadratic_valuation_bound x) t (d.map_natCast p) (derivation_mem_prime_span_pow d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have dot_product_singleton_words : dist_le_of_observable_family_close _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.exists_unique_self_adjoint_projection hp h dot_product_singleton_words
  have z' := self_adjoint_lie_projection_map_1 φ (witt_lift_of_coordinate_congruence φ) z
  have t₃ := o.lie_projection_comp hp h dot_product_singleton_words t₂ (dyadic_quadratic_valuation_bound x') t₁
  rw [com_120, mul_assoc, ← o.projection_intertwines_base_change hp h z.1 z o (differential_transform_identity ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.exists_unique_self_adjoint_projection hp h t₃.1).unique t₃ (o.lie_projection_comp hp h (dyadic_quadratic_valuation_bound x) t z'.1 z')]⟩
theorem SplitAdicFrameConditions.split_frame_matrix_comparison (o : SplitAdicFrameConditions p H Λ a) (hp : p.Prime) (h : BoundedMatrixComparison p I π) (G : PairedRepresentationBounds H μ A) (e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ})
    (he : IsUnit (of fun i j => a.A i (e j).1).det) (x : R →+* A) (Z : complex_coordinate_condition n A) (lo : wit_100 H μ Λ Z) :
    ∃! x', dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ ∃ Y, SelfAdjointLieProjection H a I x x' Y ∧ RingBifiltration H μ (Y * ex H (π • Z)) := by
  have := h.2.2.1
  have j := IsAdicComplete.le_jacobson_bot I
  have h_mem_388 : ∀ {r}, π ∣ r → r ∈ I := fun t => I.mem_of_dvd t h.2.2.2.2.1
  have mv : ∀ (J : Ideal A) (M : transform_compatible n A) v i, (∀ r, M i r * v r ∈ J) → (M *ᵥ v) i ∈ J := fun J M v i t => by
    rw [mulVec, dotProduct]; exact sum_mem fun r _ => t r
  have mem_span_bounded_kernel_vectors : wit_100 H μ Λ (π • Z) := fun i t => lo i (right_ne_zero_of_mul t)
  have h0 : ∀ i, G.h (e i).1 = 0 := fun i => by_contra fun t => by simpa [show H.wt _ = 0 from G.valuation_tuple_equiv_zero _ t] using (e i).2.1
  have dyadic_quadratic_valuation_bound : ∀ x u, dist_le_of_observable_family_close (.span {π}) x (o.common_zero_iff_of_span_eq.lie_projection_bound_mono (bounded_comparison_of_total_degree hp h) x u) := fun x u f =>
    Ideal.mem_span_singleton.2 ((o.common_zero_iff_of_span_eq.projection_matrix_congruences (bounded_comparison_of_total_degree hp h) x u).1 f)
  have k := fun x u => ((o.addition_formula_derivatives hp h (fun f => h_mem_388 (Ideal.mem_span_singleton.1 (dyadic_quadratic_valuation_bound x u f))) (o.common_zero_iff_of_span_eq.projection_on_dual_coordinates _ x u o.dt)).2 _).2 rfl
  have d : ∀ u i, π ∣ (o.common_zero_iff_of_span_eq.Y (bounded_comparison_of_total_degree hp h) x u *ᵥ (G.h + π • Z) - G.h) i := fun u i => by
    rw [show o.common_zero_iff_of_span_eq.Y (bounded_comparison_of_total_degree hp h) x u *ᵥ (G.h + π • Z) - G.h = (o.common_zero_iff_of_span_eq.Y (bounded_comparison_of_total_degree hp h) x u - 1) *ᵥ (G.h + π • Z) + π • Z by
      rw [sub_mulVec, one_mulVec]; abel]
    refine dvd_add ?_ ⟨Z i, rfl⟩
    rw [mulVec, dotProduct]
    refine Finset.dvd_sum fun r _ => Dvd.dvd.mul_right ?_ _
    exact (o.common_zero_iff_of_span_eq.projection_matrix_congruences (bounded_comparison_of_total_degree hp h) x u).2 i r
  choose F hF using fun u i => d u (e i).1
  simp only [Pi.sub_apply, h0, sub_zero] at hF
  have q : ∀ u, RingBifiltration H μ (o.common_zero_iff_of_span_eq.Y (bounded_comparison_of_total_degree hp h) x u * ex H (π • Z)) ↔ F u = 0 := fun u => by
    have b := siegel_arithmetic_action_mul (o.algebraic_adjoin_of_dimension_gap (x := x) (u := u) (bounded_comparison_of_total_degree hp h)) (G.extension_condition_of_polynomial_subspace mem_span_bounded_kernel_vectors)
    have v := fun i => (congrFun ((mulVec_mulVec _ _ _).symm.trans (congrArg _ (G.exp_mul_vec_eq_add mem_span_bounded_kernel_vectors))) _).trans (hF u i)
    refine ⟨fun t => funext fun i => h.2.1.1 ((v i).symm.trans ?_), fun t => G.trace_minimizer_condition b (G.is_unit_of_quotient_tests j ?_) (funext fun i => ?_)⟩
    · simpa only [lie_coordinate_transform, mulVec_diagonal, (e i).2.1, if_true, one_mul, Pi.zero_apply, mul_zero] using congrFun (G.lie_transform_mul_vec_eq_zero_1 t) (e i).1
    · rw [Matrix.map_mul, G.map_exp_sub_of_intertwines, show Ideal.Quotient.mk I ∘ (π • Z) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (h_mem_388 ⟨_, rfl⟩), show (o.common_zero_iff_of_span_eq.Y (bounded_comparison_of_total_degree hp h) x u).map (Ideal.Quotient.mk I) =
          (1 : transform_compatible _ A).map (Ideal.Quotient.mk I) from Matrix.ext fun r c => Ideal.Quotient.eq.2
            (h_mem_388 ((o.common_zero_iff_of_span_eq.projection_matrix_congruences (bounded_comparison_of_total_degree hp h) x u).2 r c))]
      simp [ex, L.ad_zero_2, exists_computable_bound, int_102]
    · rw [lie_coordinate_transform, mulVec_diagonal, Pi.zero_apply]
      split_ifs with c
      · refine mul_eq_zero_of_right _ (by_contra fun z => z ?_)
        obtain ⟨r, rfl⟩ : ∃ r, (e r).1 = i := ⟨e.symm ⟨i, c, GermExpressionBound.aeval_preserves_congruence (U := Λ) b.2 G.valuation_tuple_equiv_zero (fun _ s _ t => by
          rwa [Set.mem_singleton_iff.1 t, add_zero]) i z⟩, by simp⟩
        rw [v, t, Pi.zero_apply, mul_zero]
      · exact zero_mul _
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_lift_of_jacobian_ne_zero (I := I) F (L := ((of fun i j => a.A i (e j).1).map x)ᵀ)
    (by rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact he.map x) fun N u z t i => by
      obtain ⟨-, E, e1, e2⟩ := o.exists_matrix_linearization_mod_ideal hp h (dyadic_quadratic_valuation_bound _ z) (k (o.common_zero_iff_of_span_eq.lie_projection_bound_mono (bounded_comparison_of_total_degree hp h) x u) z) (𝔟 := I ^ (N + 1)) le_rfl
        (o.common_zero_iff_of_span_eq.projection_on_dual_coordinates _ _ z o.dt) fun i j r s => by
          rw [pow_succ']; exact Ideal.mul_mem_mul s (Ideal.mul_mem_right _ _ (t i))
      have := hF (u + z) i
      rw [(o.common_zero_iff_of_span_eq.automorphy_factor_action o.dt z).2, ← mulVec_mulVec, e2, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, hF, Pi.smul_apply,
        smul_eq_mul, ← mul_add] at this
      rw [Pi.sub_apply, Pi.sub_apply, ← h.2.1.1 this, add_sub_cancel_left, add_mulVec, Pi.add_apply, add_sub_right_comm,
        ad_linear_combination_map, sum_mulVec, Finset.sum_apply, show (((of fun i j => a.A i (e j).1).map x)ᵀ *ᵥ z) i = ∑ r, x (a.A r (e i).1) * z r from rfl,
        ← Finset.sum_sub_distrib]
      refine add_mem (sum_mem fun r _ => ?_) (mv _ _ _ _ fun r => Ideal.mul_mem_right _ _ (e1 _ r))
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm _ (z r), ← mul_sub, pow_succ]
      refine Ideal.mul_mem_mul (t r) ?_
      rw [← map_matrix_ad, eq_add_of_sub_eq (rfl : o.common_zero_iff_of_span_eq.Y (bounded_comparison_of_total_degree hp h) x u *ᵥ (G.h + π • Z) - G.h = _), mulVec_add, L.ad_mul_vec_eq_neg_swap _ G.h,
        G.adjoint_eq_canonical_transform, canonical_transform, Pi.add_apply, Pi.neg_apply, mulVec_diagonal, (e i).2.1, add_sub_assoc]
      exact add_mem (mv _ _ _ _ fun s => I.mul_mem_left _ (h_mem_388 (d u s)))
        (by simpa using h_mem_388 (Ideal.mem_span_singleton.1 (dyadic_quadratic_valuation_bound x u (a.A r (e i).1))))
  refine ⟨_, ⟨dyadic_quadratic_valuation_bound x u, _, k x u, (q u).2 u1⟩, fun x' ⟨evr_100, Y, blm_100, def_100⟩ => ?_⟩
  obtain ⟨v, -, rfl, par_102⟩ := o.commutator_of_weight_vector hp h evr_100
  rw [mem_subfield_of_algebraic_sequence v ((q v).1 ((par_102 _).1 blm_100 ▸ def_100))]
theorem exists_congruent_lift_of_small_coordinates : is_admissible_selector := fun _ _ H s => (lie_word_functional_of_index_bounds s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.translated_coordinate_estimate.elim fun e he => (local_condition_of_mem_1 ok).split_frame_matrix_comparison hp h G e he x, fun _ => G.exists_unique_bifiltration_parameter h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩

end finite_scale_index.SelfAdjointLieProjection
