import P.MatrixBoundsOfEntrywiseApprox_M46520
import P.ValuationPowDegreeLeOfTotalDegreeLe_M26734
import P.ExistsFixedTripotentOfIdempotent_M72525

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l p m N : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : ScaledLaurentMonomialData n m R} {I : Ideal A} {π : A} {x x₁ x₂ : R →+* A} {g Γ Y₁ Y₂ : transform_compatible n A}

abbrev ValuationDegreeRules := ∀ {p : ℕ}, Loc p → Prop
theorem eventually_mono {P Q : ValuationDegreeRules} (a : embedding_family_condition fun e _ => P e) (b : embedding_family_condition fun e _ => P e → Q e) : embedding_family_condition fun e _ => Q e := fun s =>
  let ⟨c, h, u⟩ := a s
  let ⟨c', _, v⟩ := b s
  ⟨c + c', by omega, fun p e t l => v p e t (by omega) (u p e t (by omega))⟩
theorem local_property_of_uniform_presentations {Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → Prop} (h : uniform_paired_coordinate_condition fun p _ _ H μ Λ _ => Q p H μ Λ) {P : ValuationDegreeRules}
    (k : ∀ p (e : Loc p), (∀ Λ, Q p e.H e.μ Λ) → P e) : embedding_family_condition fun e _ => P e := fun s =>
  (h _ _ s.H s.hH.1).imp fun c u => ⟨u.1, fun p e t l => k p e fun Λ => by
    subst t
    exact u.2 Λ p _ e.v.hp.1 l fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega⟩
theorem factorial_mem_prime_of_log_norm_bound (j : A →+* B) (i : Function.Injective j) (y : R →+* B) (h : ∀ f, ∃ s, j s = y f) : ∃ x, j.comp x = y := by
  choose s hs using h
  exact ⟨⟨⟨⟨s, i (by simp [hs])⟩, fun _ _ => i (by simp [hs])⟩, i (by simp [hs]), fun _ _ => i (by simp [hs])⟩, RingHom.ext hs⟩
theorem is_adic_complete_span_singleton_1 [IsAdicComplete I A] (h : π ∈ I) : IsAdicComplete (Ideal.span {π}) A := by
  have h1 : IsHausdorff (Ideal.span {π}) A := ⟨fun b c => finite_scale_index.SelfAdjointLieProjection.eq_zero_of_mem_all_ideal_powers (I := I) fun k => by
    obtain ⟨w, e⟩ := (has_prescribed_valuation_weights_1.finrank_add_inf_le k _ _).1 (c k)
    exact sub_zero b ▸ e ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h k)⟩
  have h2 : IsPrecomplete (Ideal.span {π}) A := ⟨fun f c => by
    choose w hw using fun k => (has_prescribed_valuation_weights_1.finrank_add_inf_le k _ _).1 (c k.le_succ)
    obtain ⟨v, e, -⟩ := exists_base_coordinates_of_galois_stable_line I (fun v k => w k + π * v (k + 1)) fun k v v' e i => by
      rw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul h (e _)
    refine ⟨f 0 - v 0, fun k => (has_prescribed_valuation_weights_1.finrank_add_inf_le k _ _).2 ⟨v k, ?_⟩⟩
    induction k with
    | zero => simp
    | succ k ih => linear_combination ih - hw k - π ^ k * congrFun e k⟩
  exact ⟨⟩
theorem PairedRepresentationBounds.valuation_transform_of_map (E : PairedRepresentationBounds H μ A) (τ : A →+* B) (i : Function.Injective τ) (h : valuation_transform_condition H Λ (g.map τ)) : valuation_transform_condition H Λ g := by
  have k : gᵀ * scaled_mul_mem_filtration H.L A * g = scaled_mul_mem_filtration H.L A := Matrix.map_injective i (by
    simp only [Matrix.map_mul, map_scaled_matrix]; exact L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration h.1.2 (mul_nonsing_inv _ (analytic_at_det_of_entries h)))
  refine ⟨⟨isUnit_of_mul_isUnit_right (k.symm ▸ (isUnit_iff_isUnit_det _).2 E.k), fun v => Matrix.map_injective i ?_⟩,
    fun u v c => h.2 u v fun z => c (i (z.trans (map_zero τ).symm))⟩
  simp only [Matrix.map_mul, ← map_matrix_ad, ← map_mul_vec_comp_eq_comp_mul_vec]
  exact h.1.2 _
namespace AdicLiftingConditions
variable (W : AdicLiftingConditions p H μ Λ) (o : a.AffineRelationSystem p H μ Λ) (d : BoundedMatrixComparison p I π) (u : IsRegular Γ.det)
include W o d u
theorem lie_projection_unique (m₁ : dist_le_of_observable_family_close (Ideal.span {π}) x x₁) (t₁ : SelfAdjointLieProjection H a I x x₁ Y₁) (f₁ : RingBifiltration H μ (Y₁ * Γ)) (m₂ : dist_le_of_observable_family_close (Ideal.span {π}) x x₂)
    (t₂ : SelfAdjointLieProjection H a I x x₂ Y₂) (f₂ : RingBifiltration H μ (Y₂ * Γ)) : x₁ = x₂ ∧ Y₁ = Y₂ := by
  obtain ⟨a₁, c, -⟩ := ((W.ch _ _ a o).1 A I π x _ d m₁).2 _ t₁
  have a₂ := analytic_at_det_of_entries (((W.ch _ _ a o).1 A I π x _ d m₂).2 _ t₂).1
  exact Prod.ext_iff.1 ((W.mab_100 o d x a₁ fun i j h => by
    simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) h.ne), Ideal.mem_span_singleton] using c i j).unique (y₁ := (x₁, Y₁))
      (y₂ := (x₂, Y₂)) ⟨m₁, t₁, (mul_nonsing_inv _ (analytic_at_det_of_entries a₁)).symm ▸ complex_eigenspace_factorization.2 (diagonal_germ_bound (localized_indicator_weight_sub_eq μ).zero_mem _)⟩ ⟨m₂, t₂,
        ring_bifiltration_of_mul_right f₂ (det_mul Y₂ Γ ▸ a₂.isRegular.mul u) (by rwa [mul_assoc, nonsing_inv_mul_cancel_left _ _ a₂])⟩)
omit u in
theorem exists_lie_projection_bifiltration (x : R →+* A) {Z : complex_coordinate_condition n A} (z : wit_100 H μ Λ Z) (f : RingBifiltration H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ SelfAdjointLieProjection H a I x x' Y ∧ RingBifiltration H μ (Y * Γ) := by
  have E := W.g_of_lefschetz_and_symmetric_operators A I d.2.2.1 d.2.2.2.1
  have z' := valuation_tuple_equivalent.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π
  obtain ⟨x', ⟨m1, Y, t, y⟩, -⟩ := (W.ch _ _ a o).2.2 A I π x d _ (valuation_tuple_equivalent.exi_106 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z)
  refine ⟨x', Y, m1, t, ?_⟩
  have := exists_leibniz_correction y f
  rwa [mul_assoc, ← mul_assoc (ex H _), smul_neg, E.ex_mul_ex_eq_one_of_add_eq_zero z', one_mul] at this
end AdicLiftingConditions

theorem intermediate_field_ideal_bound (ty : ranked_value_intermediate_field_condition) (fb : ComplexMatrixHypotheses) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (ideal_condition_of_translation : prime_ideal_lifting_condition_1) (norm_algebraic_embeddings_eq : prime_ideal_lift_condition) (ext : intermediate_field_matrix_condition_4) : prime_ideal_extension_condition :=
  eventually_mono ideal_condition_of_translation (eventually_mono norm_algebraic_embeddings_eq (eventually_mono ext (local_property_of_uniform_presentations (exists_computable_theta_level ty fb exists_congruent_lift_of_small_coordinates) fun p e W ext norm_algebraic_embeddings_eq ideal_condition_of_translation r m R _ a x G₂ G g o cont_diff_at_smul_fderiv_apply matrix_family_bilinear_form al h_loc_18757 weighted_projectors_mul_inverse wn b c => by
  replace W := W ⊤
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  obtain ⟨-, l', P, -⟩ := zero_free_polydisc_iff_ring_bifiltration p 1 _ _ W.hp.1 r.exists_uniform_valuation_bound_of_is_algebraic.1.1 r.exists_uniform_valuation_bound_of_is_algebraic.1.2.1
  replace l' := l' _ r.exists_uniform_valuation_bound_of_is_algebraic.1
  obtain ⟨h_ne_99, galois_integral_coordinate, homogeneous_relation_matrix, st⟩ := r.matrix_bound_of_embedding_weights
  have := has_prescribed_valuation_weights_1.prime_quotient_substitution_relations r
  have inj : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun s h => has_prescribed_valuation_weights_1.eq_zero_of_recursive_divisibility P.2 (α := {s // r.ι s = 0}) (·.1)
    (fun s => let ⟨s', e⟩ := st s.1 (by rw [s.2]; exact dvd_zero _); ⟨1, ⟨s', h_ne_99.1.left.mul_left_eq_zero_iff.1 (by
      rw [← map_natCast r.ι, ← map_mul, ← e, s.2])⟩, by rw [mul_one]; exact e⟩) ⟨s, h⟩
  obtain ⟨y, hy⟩ := factorial_mem_prime_of_log_norm_bound (Ideal.quotientMap _ r.ι (pow_le_restrict_scalars (p := p) _)) (Ideal.quotientMap_injective' fun s h =>
    Ideal.mem_span_singleton.2 (st s (Ideal.mem_span_singleton.1 h))) ((Ideal.Quotient.mk _).comp x) fun f =>
      let ⟨s, h⟩ := (r.res.2.2.2 _).1 (matrix_family_bilinear_form f); ⟨Ideal.Quotient.mk _ s, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)).symm⟩
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (y (a.t i))
  obtain ⟨x₁, ⟨rfl, -⟩, -⟩ := cont_diff_at_smul_fderiv_apply _ _ P.2 (Ideal.mem_span_singleton_self _) y τ hτ
  have m1 : dist_le_of_observable_family_close (Ideal.span {(p : r.O)}) (r.ι.comp x₁) x := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun hy f).symm
  choose w hw using fun i => Ideal.mem_span_singleton.1 (m1 (a.t i))
  choose D J blo_104 using fun i : Fin m ⊕ Fin e.s.N × Fin e.s.N => (norm_algebraic_embeddings_eq r).1 (Sum.elim w (fun q : _ × _ => g q.1 q.2) i) (by
    rcases i with i | q
    · exact IsAlgebraic.of_smul (y := (p : r.ι.range)) (mem_nonZeroDivisors_of_ne_zero fun z => h_ne_99.1.ne_zero
        (congrArg Subtype.val z)) ((hw i ▸ (al i).sub (isAlgebraic_algebraMap (⟨_, x₁ (a.t i), rfl⟩ : r.ι.range)) :
          IsAlgebraic r.ι.range (p * w i)))
    · exact h_loc_18757 _ _)
  obtain ⟨local_congruence_of_intertwining, iA, -, ad⟩ := ideal_condition_of_translation r
  obtain ⟨j, d, differentiable_at_jacobian_det, hj⟩ : ∃ j d, 2 * j ≤ d ∧ ∀ i, r.τ.1 ^ j * Sum.elim w (fun q : _ × _ => g q.1 q.2) i ∈ r.A d :=
    ⟨∑ i, J i, 2 * ∑ i, J i + ∑ i, D i, by omega, fun i => by
      obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun i _ => (J i).zero_le) (Finset.mem_univ i))
      have := Finset.single_le_sum (fun i _ => (D i).zero_le) (Finset.mem_univ i)
      exact local_congruence_of_intertwining (show D i ≤ _ by omega) (by rw [e, pow_add, mul_assoc]; exact mul_mem (has_prescribed_valuation_weights_1.tau_pow_mem r _ _) (blo_104 i))⟩
  obtain ⟨u, π, hu, hπ, pd', -⟩ := ad d j differentiable_at_jacobian_det
  have := pd'.2.2.1
  have h_lt_448 : ∀ z : r.O, π.1 * (r.τ.1 ^ j * z) = p * z := fun z => by
    rw [hπ, mul_assoc, ← mul_assoc _ _ z, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨x₂, ⟨dot_product_singleton_words, t2⟩, -⟩ := o.exists_unique_adic_variable_lift _ _ (is_adic_complete_span_singleton_1 pd'.2.2.2.2.1) (Ideal.mem_span_singleton.2 ⟨⟨_, has_prescribed_valuation_weights_1.tau_pow_mem r d j⟩, Subtype.ext
    (by simpa using (h_lt_448 1).symm)⟩) ((r.ι.codRestrict _ (iA d)).comp x₁) (fun i => ⟨_, iA d (x₁ (a.t i))⟩ + π * ⟨_, hj (.inl i)⟩)
    fun i => Ideal.mem_span_singleton.2 ⟨_, add_sub_cancel_left _ _⟩
  obtain rfl : (r.A d).subtype.comp x₂ = x := (o.exists_unique_adic_variable_lift _ _ h_ne_99.2 (Ideal.mem_span_singleton_self _) _ _ fun i => m1 _).unique
    ⟨fun f => le π _ hπ (dot_product_singleton_words f), fun i => (congrArg Subtype.val (t2 i)).trans ((congrArg (r.ι (x₁ (a.t i)) + ·)
      ((h_lt_448 _).trans (hw i).symm)).trans (add_sub_cancel _ _))⟩ ⟨m1, fun _ => rfl⟩
  obtain ⟨⟨Y, t, -⟩, ty2⟩ := ty _ _ π _ x₂ pd' dot_product_singleton_words
  have coordinate_local_weight := (ty2 Y t).1
  have h_mem_716 : SelfAdjointLieProjection e.H a _ (r.ι.comp x₁) _ _ := self_adjoint_lie_projection_map t (r.A d).subtype (le u _ hu)
  obtain ⟨G₁, evr_100, -⟩ := (fb _ r.φ₁ x₁ P l').1
  have distinguished_submodule := map_aeval_matrix coordinate_local_weight (r.A d).subtype
  have c1 := coeff_mul_sub_extremes_mem c (continuous_at_period_matrix (((fb _ _ _ h_ne_99 galois_integral_coordinate).2 _ (map_eval_specialization evr_100 r.ι r.exists_uniform_valuation_bound_of_is_algebraic.2.1)).2.2 _ _ _ b h_mem_716) (analytic_at_det_of_entries distinguished_submodule))
  obtain ⟨G', hG'⟩ := ((W.exists_generic_point_of_prime P).padic_subfield_of_differential_bound_1 wn).2.1
  obtain ⟨c₀, hc⟩ := ext r _ ((Y.map (r.A d).subtype)⁻¹ * g) G₁ G' d j (fun s t => by
    rw [← map_weighted_eval_sum_iff (analytic_at_det_of_entries coordinate_local_weight), mul_apply, Finset.mul_sum]
    exact sum_mem fun q _ => mul_left_comm (Y⁻¹ s q).1 _ _ ▸ mul_mem (Y⁻¹ s q).2 (hj (.inr (q, t)))) (by
      rw [c1, mul_assoc, ← Matrix.map_mul, hG']
      ext s t
      simp [mul_apply, one_apply, apply_ite r.ι, mul_comm])
  have a0 : valuation_transform_condition e.H ⊤ c₀ := (W.exists_generic_point_of_prime P).valuation_transform_of_map r.ι inj (hc ▸ siegel_arithmetic_action_mul (eval_fixed_of_mem distinguished_submodule) ⟨weighted_projectors_mul_inverse, fun _ _ _ => trivial⟩)
  have c0 : com_120 r.φ₁ G G₁ c₀ := Matrix.map_injective inj (by
    rw [hc] at c1
    simp only [Matrix.map_mul]
    exact c1.trans (congrArg (· * _) (Matrix.ext fun s t => DFunLike.congr_fun r.exists_uniform_valuation_bound_of_is_algebraic.2.1 _)))
  obtain ⟨⟨f, k⟩, ⟨F, Y₁, t1, e1⟩, -⟩ := W.move o P l' (fun s h => st s (Ideal.mem_span_singleton.1 (homogeneous_relation_matrix.isPrime.mem_of_pow_mem p
    (Ideal.mem_span_singleton.2 (by simpa using map_dvd r.ι h))))) evr_100 wn (eval_fixed_of_mem a0) (continuous_at_period_matrix c0 (analytic_at_det_of_entries a0))
  have h_loc_18743 := deriv_eval_eq_sum_linear_coeff_mul_deriv W.hp.1 W.hp.2 h_ne_99
  have t1 := self_adjoint_lie_projection_map t1 r.ι (pow_le_restrict_scalars _)
  have ad_cube_apply_eq_ad_apply : dist_le_of_observable_family_close (Ideal.span {(p : r.O)}) (r.ι.comp f) ((r.A d).subtype.comp x₂) := fun s => by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (m1 s) (t1.1 s)
  obtain ⟨Y', t', -⟩ := (ty _ _ _ _ _ h_loc_18743 ad_cube_apply_eq_ad_apply).1
  obtain ⟨a1, -, -, co⟩ := (ty _ _ _ _ _ h_loc_18743 t1.1).2 _ t1
  refine ⟨f, k, F, (a1.1.1.mul_right_cancel ?_ : Y' = g * k.map r.ι) ▸ t'⟩
  rw [(ty _ _ _ _ _ h_loc_18743 m1).1.unique (co _ _ ad_cube_apply_eq_ad_apply t') h_mem_716, mul_assoc, ← Matrix.map_mul, e1, map_weighted_eval_sum_iff (analytic_at_det_of_entries a0), ← hc, Matrix.mul_inv_rev,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det g).1 weighted_projectors_mul_inverse.1), nonsing_inv_nonsing_inv _ (analytic_at_det_of_entries distinguished_submodule)])))

end finite_scale_index.RankedValueSpace.BoundedLieFiltration
