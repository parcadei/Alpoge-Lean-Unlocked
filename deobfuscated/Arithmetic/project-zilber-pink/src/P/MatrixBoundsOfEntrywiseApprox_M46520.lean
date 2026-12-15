import P.ExistsQuarticDuplicationMatrix_M01080

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix MvPowerSeries
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l p m : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A R : Type} [CommRing A] [CommRing R] {a : ScaledLaurentMonomialData n m R}

variable (m A) in
abbrev power_series_ideal : Ideal (BasePointFreeForms m A) := Ideal.span (Set.range X)
theorem mem_series_ideal_pow_iff (r : ℕ) (f : BasePointFreeForms m A) : f ∈ power_series_ideal m A ^ r ↔ ∀ d : Fin m →₀ ℕ, ∑ i, d i < r → coeff d f = 0 := by
  classical
  have complex_of_rooted_direction_system : ∀ i (g : BasePointFreeForms m A) d, coeff d (X i * g) = if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) g else 0 :=
    fun i g d => by rw [X_def, coeff_monomial_mul, one_mul]
  have dg : ∀ i (d : Fin m →₀ ℕ), ∑ j, (d + Finsupp.single i 1 : Fin m →₀ ℕ) j = ∑ j, d j + 1 := fun i d => by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    refine ⟨fun h => Submodule.mul_induction_on (C := fun f => ∀ d : Fin m →₀ ℕ, ∑ i, d i < r + 1 → coeff d f = 0) h
      (fun u hu v wed_100 d e => ?_) fun u v a b d e => by rw [map_add, a d e, b d e, add_zero],
      fun h => ?_⟩
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hu
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_comm (c i), mul_assoc, complex_of_rooted_direction_system]
      split_ifs with q
      · refine (ih _).1 (Ideal.mul_mem_left _ _ wed_100) _ ?_
        have := dg i (d - Finsupp.single i 1)
        rw [tsub_add_cancel_of_le q] at this
        omega
      · rfl
    obtain ⟨g, hg⟩ : ∃ g : Fin m → BasePointFreeForms m A, ∀ i d, coeff d (g i) = if ∀ j < i, d j = 0 then coeff (d + Finsupp.single i 1) f else 0 :=
      ⟨fun i d => _, fun _ _ => rfl⟩
    have e : f = ∑ i, X i * g i := MvPowerSeries.ext fun d => by
      have t : ∀ i, coeff d (X i * g i) = if d i ≠ 0 ∧ ∀ j < i, d j = 0 then coeff d f else 0 := fun i => by
        rw [complex_of_rooted_direction_system, hg, ite_and]
        refine ite_congr (by rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]) (fun q => ite_congr (propext (forall₂_congr
          fun j c => by simp [c.ne])) (fun _ => ?_) fun _ => rfl) fun _ => rfl
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 q))]
      simp only [map_sum, t]
      by_cases z : ∃ i, d i ≠ 0
      · obtain ⟨i, ist_101, ite_101⟩ := (wellFounded_lt (α := Fin m)).has_min {i | d i ≠ 0} z
        have ite_102 : ∀ j < i, d j = 0 := fun j c => by_contra fun q => ite_101 j q c
        rw [Finset.sum_eq_single i (fun j _ c => ite_eq_right fun q => (lt_or_gt_of_ne c).elim (fun c => q.1 (ite_102 j c))
          fun c => ist_101 (q.2 i c)) (by simp), ite_eq_left ⟨ist_101, ite_102⟩]
      · simp [h d (by simp [fun i => not_not.1 (not_exists.1 z i)])]
    rw [e]
    refine sum_mem fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) ((ih _).2 fun d c => ?_)
    rw [hg, h _ (by rw [dg]; omega), ite_self]
theorem mem_series_ideal_iff_constant_zero (f : BasePointFreeForms m A) : f ∈ power_series_ideal m A ↔ constantCoeff f = 0 := by
  rw [← pow_one (power_series_ideal m A), mem_series_ideal_pow_iff]
  refine ⟨fun h => h 0 (by simp), fun h d c => ?_⟩
  rwa [show d = 0 from Finsupp.ext fun i => Finset.sum_eq_zero_iff.1 (Nat.lt_one_iff.1 c) i (Finset.mem_univ i)]
theorem prime_ring_power_quotient (P : comm_ring_condition p A) (r : ℕ) : comm_ring_condition p (BasePointFreeForms m A ⧸ power_series_ideal m A ^ r) := by
  classical
  refine prime_ring_of_add_equiv_fun (ι := {d : Fin m →₀ ℕ // ∑ i, d i < r}) (AddEquiv.ofBijective (QuotientAddGroup.lift (power_series_ideal m A ^ r).toAddSubgroup
    (Pi.addMonoidHom fun d : {d : Fin m →₀ ℕ // ∑ i, d i < r} => (coeff d.1).toAddMonoidHom)
    fun f h => funext fun d => (mem_series_ideal_pow_iff r f).1 h d.1 d.2) ⟨?_, fun v => ?_⟩) P
  · refine (injective_iff_map_eq_zero _).2 fun f h => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem_series_ideal_pow_iff r f).2 fun d c => congrFun h ⟨d, c⟩)
  · exact ⟨Ideal.Quotient.mk _ fun d => if c : ∑ i, d i < r then v ⟨d, c⟩ else 0, funext fun d => dif_pos d.2⟩

variable (p H μ Λ a) in
def prime_ideal_condition_20 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x', BoundedMatrixComparison p I π → dist_le_of_observable_family_close (Ideal.span {π}) x x' →
  (∃! Y, SelfAdjointLieProjection H a I x x' Y) ∧ ∀ Y, SelfAdjointLieProjection H a I x x' Y → valuation_transform_condition H Λ Y ∧ growth_subalgebra.coordinate_integrality_condition_1 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', valuation_transform_condition H Λ Y' ∧ Y * bounded_bilinear_relation_complexity p H μ A = bounded_bilinear_relation_complexity p H μ A * Y') ∧
    ∀ x'' Y', dist_le_of_observable_family_close (Ideal.span {π}) x' x'' → SelfAdjointLieProjection H a I x' x'' Y' → SelfAdjointLieProjection H a I x x'' (Y' * Y)
variable (p H μ Λ a) in
def prime_ideal_quotient_condition : Prop := ∀ (A : Type) [CommRing A] I (π : A) x, BoundedMatrixComparison p I π →
  ∀ Z, wit_100 H μ Λ Z → ∃! x', dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ ∃ Y, SelfAdjointLieProjection H a I x x' Y ∧ RingBifiltration H μ (Y * ex H (π • Z))
variable (p H μ Λ) in
structure AdicLiftingConditions : Prop where
  hp : p.Prime ∧ 3 < p
  g_of_lefschetz_and_symmetric_operators : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → PairedRepresentationBounds H μ A
  ch : ∀ m (R : Type) [CommRing R] (a : ScaledLaurentMonomialData n m R), a.AffineRelationSystem p H μ Λ → prime_ideal_condition_20 p H μ Λ a ∧ exists_unique_controlled_fiber_map_of_lift p H μ Λ a ∧ prime_ideal_quotient_condition p H μ Λ a
theorem exists_computable_theta_level (ty : ranked_value_intermediate_field_condition) (fb : ComplexMatrixHypotheses) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) : uniform_paired_coordinate_condition fun p _ _ H μ Λ _ => AdicLiftingConditions p H μ Λ :=
  both ty (both fb (both exists_congruent_lift_of_small_coordinates (adic_complete_prime_lifting fun _ _ _ _ _ _ _ hp o E exists_congruent_lift_of_small_coordinates fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (exists_congruent_lift_of_small_coordinates m R a k A I π x h).1⟩⟩)))
namespace AdicLiftingConditions
variable (W : AdicLiftingConditions p H μ Λ) (o : a.AffineRelationSystem p H μ Λ)
include W
theorem exists_generic_point_of_prime (P : comm_ring_condition p A) : PairedRepresentationBounds H μ A := W.g_of_lefschetz_and_symmetric_operators A _ P.2 (Ideal.mem_span_singleton_self _)
include o
theorem mab_100 {I : Ideal A} {π : A} (d : BoundedMatrixComparison p I π) (x : R →+* A) {k : transform_compatible n A} (shifted_commutator_sandwich_eq_zero : valuation_transform_condition H Λ k)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ k i j) : ∃! s : (R →+* A) × transform_compatible n A, dist_le_of_observable_family_close (Ideal.span {π}) x s.1 ∧
      SelfAdjointLieProjection H a I x s.1 s.2 ∧ RingBifiltration H μ (k * s.2⁻¹) := by
  obtain ⟨ty, -, exists_congruent_lift_of_small_coordinates⟩ := W.ch _ _ a o
  have := d.2.2.1
  have E := W.g_of_lefschetz_and_symmetric_operators A I this d.2.2.2.1
  obtain ⟨Z, ⟨z, f⟩, -⟩ := E.exists_unique_bifiltration_parameter d.2.1 (IsAdicComplete.le_jacobson_bot I d.2.2.2.2.1) shifted_commutator_sandwich_eq_zero h
  obtain ⟨x', ⟨m1, Y, t, y⟩, u⟩ := exists_congruent_lift_of_small_coordinates A I π x d Z z
  have e := E.extension_condition_of_polynomial_subspace (valuation_tuple_equivalent.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)
  refine ⟨(x', Y), ⟨m1, t, ?_⟩, fun s ⟨dot_product_singleton_words, t', y'⟩ => ?_⟩
  · have := exists_leibniz_correction f (exists_nonzero_product_inv_mem y (analytic_at_det_of_entries (siegel_arithmetic_action_mul ((ty A I π x x' d m1).2 Y t).1 e)))
    rwa [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries e)] at this
  have b := ((ty A I π x _ d dot_product_singleton_words).2 _ t').1
  have := exists_leibniz_correction (exists_nonzero_product_inv_mem y' (analytic_at_det_of_entries (siegel_arithmetic_action_mul shifted_commutator_sandwich_eq_zero (eval_fixed_of_mem b)))) f
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero), nonsing_inv_nonsing_inv _ (analytic_at_det_of_entries b)] at this
  obtain rfl := u _ ⟨dot_product_singleton_words, _, t', this⟩
  exact Prod.ext rfl ((ty A I π x _ d dot_product_singleton_words).1.unique t' t)
theorem move {φ : A →+* A} (P : comm_ring_condition p A) (L' : Lift p φ) (r : nat_comm_ring_condition p A) {x : R →+* A} {G₀ G k : transform_compatible n A} (b : ControlledFiberMap p H a φ x G₀)
    (w : differential_family_bound p H μ Λ G) (shifted_commutator_sandwich_eq_zero : valuation_transform_condition H Λ k) (c : com_120 φ G₀ G k) : ∃! s : (R →+* A) × transform_compatible n A, Inv_100 p H μ Λ a φ G s.1 s.2 ∧
      ∃ Y, SelfAdjointLieProjection H a (Ideal.span {(p : A)}) x s.1 Y ∧ s.2 * Y = k := by
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  have d := deriv_eval_eq_sum_linear_coeff_mul_deriv W.hp.1 W.hp.2 P
  obtain ⟨⟨x', Y⟩, ⟨m1, t, y⟩, u⟩ := W.mab_100 o d x shifted_commutator_sandwich_eq_zero fun i j h => dist_le_of_rare_residue_error L' r (by
    obtain ⟨g, -, rfl⟩ := w
    obtain ⟨g₀, g1, rfl⟩ := ((fb A φ x P L').2 _ b).1
    have e : bounded_bilinear_relation_complexity p H μ A * (g * k * g₀⁻¹) = k.map φ * bounded_bilinear_relation_complexity p H μ A := by
      rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries g1)]
    have e := congrFun₂ e i j
    have := abs_le.1 ((W.exists_generic_point_of_prime P).w i); have := abs_le.1 ((W.exists_generic_point_of_prime P).w j)
    obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
      ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
    rw [bounded_bilinear_relation_complexity, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (k.map φ i j), pow_succ', mul_assoc] at e
    exact ⟨_, ((P.1.pow _).left e).symm⟩)
  have mixed_anticommutator_eq_scaled_delta := ((ty A _ _ x _ d m1).2 _ t).1
  obtain ⟨G₁, evr_100, -⟩ := (fb A φ x' P L').1
  refine ⟨(x', k * Y⁻¹), ⟨⟨siegel_arithmetic_action_mul shifted_commutator_sandwich_eq_zero (eval_fixed_of_mem mixed_anticommutator_eq_scaled_delta), y, G₁, evr_100, coeff_mul_sub_extremes_mem (continuous_at_period_matrix (((fb A φ x P L').2 _ b).2.2 _ _ _ evr_100 t) (analytic_at_det_of_entries mixed_anticommutator_eq_scaled_delta)) c⟩, Y, t,
    nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries mixed_anticommutator_eq_scaled_delta)⟩, ?_⟩
  rintro ⟨x₂, k₂⟩ ⟨f, Y₂, t₂, rfl⟩
  have e := mul_nonsing_inv_cancel_right Y₂ k₂ (analytic_at_det_of_entries ((ty A _ _ x _ d t₂.1).2 _ t₂).1)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (u (x₂, Y₂) ⟨t₂.1, t₂, e.symm ▸ f.2.1⟩)
  exact Prod.ext rfl e.symm
theorem invariant_siegel_family_of_exp_action (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) {m' : ℕ} {φ₀ : A →+* A} {φ : BasePointFreeForms m' A →+* BasePointFreeForms m' A} (w : is_frobenius_lift p φ₀ φ) {G : transform_compatible n (BasePointFreeForms m' A)} (wn : differential_family_bound p H μ Λ G)
    {x : R →+* A} {k : transform_compatible n A} (f : Inv_100 p H μ Λ a φ₀ (G.map constantCoeff) x k) : ∃! s : (R →+* BasePointFreeForms m' A) × transform_compatible n (BasePointFreeForms m' A),
      Inv_100 p H μ Λ a φ G s.1 s.2 ∧ constantCoeff.comp s.1 = x ∧ s.2.map constantCoeff = k := by
  obtain ⟨-, l', P, -, -, c1, c2, -⟩ := zero_free_polydisc_iff_ring_bifiltration p m' A φ₀ W.hp.1 w.1 w.2.1
  obtain ⟨-, fb, -⟩ := W.ch _ _ a o
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, G₁, b, c⟩ := invariant_family_map f C (RingHom.ext w.2.2.2)
  rw [Ideal.span_insert] at c2
  have j : power_series_ideal m' A ≤ (power_series_ideal m' A ^ 2).comap φ := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact show φ (X i) ∈ _ from w.2.2.1 i ▸ Ideal.pow_le_pow_right W.hp.1.two_le (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) p))
  refine (existsUnique_congr fun s => and_congr_right' (and_congr ?_ ?_)).1 (exists_quartic_duplication_matrix o fb (W.exists_generic_point_of_prime P) (power_series_ideal m' A) c2 P
    (prime_ring_power_quotient w.1) (l' φ w) (fun r => (Ideal.pow_right_mono j _).trans ((Ideal.le_comap_pow φ _).trans (Ideal.comap_mono (by
      rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega))))) wn (z₀ := C.comp x) shifted_commutator_sandwich_eq_zero mul_106 fun G₂ b' => ?_)
  · exact (forall_congr' fun f => (mem_series_ideal_iff_constant_zero _).trans (by rw [map_sub, sub_eq_zero]; rfl)).trans RingHom.ext_iff.symm
  · exact (forall₂_congr fun i j => (mem_series_ideal_iff_constant_zero _).trans (by rw [Matrix.sub_apply, map_sub, sub_eq_zero]; rfl)).trans Matrix.ext_iff
  · rw [(fb _ φ _ P (l' φ w)).1.unique b' b, ← c, Matrix.map_mul, Matrix.map_mul]
    exact congrArg (· * _) (Matrix.ext fun i j => Ideal.Quotient.eq.2 (by rw [pow_one, mem_series_ideal_iff_constant_zero]; simp))
end AdicLiftingConditions

theorem ideal_bound_of_congruent_lifts (ty : ranked_value_intermediate_field_condition) (fb : ComplexMatrixHypotheses) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) : matrix_ideal_hypothesis := both (exists_computable_theta_level ty fb exists_congruent_lift_of_small_coordinates) (adic_complete_prime_lifting fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn shifted_commutator_sandwich_eq_zero c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (eventually_comap_eq wn _) shifted_commutator_sandwich_eq_zero c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.invariant_siegel_family_of_exp_action o zero_free_polydisc_iff_ring_bifiltration w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨invariant_family_map ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ constantCoeff (constant_coeff_comp_frobenius zero_free_polydisc_iff_ring_bifiltration hp w).symm, distinguished_value_2⟩)
  exact u' y ⟨⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩, this⟩)

end finite_scale_index.RankedValueSpace.BoundedLieFiltration
