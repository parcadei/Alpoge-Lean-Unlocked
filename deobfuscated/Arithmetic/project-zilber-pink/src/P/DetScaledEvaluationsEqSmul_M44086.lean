import P.WeightedSumOnCountFibre_M66543
import P.AnalyticParametrization_M78877
import P.TransferInvariantValuationPredicate_M65295
import P.ExistsPolynomialOfUnitDerivative_M11057

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.IntegralPolynomialRelations_1
open Polynomial PolynomialMethods.K AckermannBounds_1 finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.ValuationLinearAlgebra
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open finite_scale_index.integer_exponent_data.B (aeval_conjugate_diagonal)
section
variable {κ A B : Type} [Fintype κ] [CommRing A] [CommRing B] (e : κ → ℕ) (v : κ → A)
def complex_coordinate_components : A[X] := ∑ i, monomial (e i) (v i)
theorem map_coordinate_components_eq_smul (φ : A →+* B) {s : B} {u : κ → B} (h : ∀ i, φ (v i) = s * u i) : (complex_coordinate_components e v).map φ = C s * complex_coordinate_components e u := by
  simp only [complex_coordinate_components, Polynomial.map_sum, map_monomial, h, Finset.mul_sum, C_mul_monomial]
variable {e} (k : Function.Injective e)
include k
theorem coordinate_coeff_apply (i : κ) : (complex_coordinate_components e v).coeff (e i) = v i := by classical simp [complex_coordinate_components, coeff_monomial, k.eq_iff]
theorem coordinate_ne_zero_iff_valuation_one {v : κ → A} (h : ∃ i, v i ≠ 0) : complex_coordinate_components e v ≠ 0 := fun z => h.elim fun i n => n (by rw [← coordinate_coeff_apply v k i, z, coeff_zero])
end
variable {T T' : CompatibleLevelOperators} (m : T.PadicComplexRealization) (m' : T'.PadicComplexRealization) (L : SeparatingLevelCoordinates T T') (e : m.κ → ℕ) {ξ : T'.X} {R n : ℕ}
theorem homogeneous_of_eval_smul (g : GeneralPosition_1 ξ) {f j} (h : ∀ s : ℂˣ, T'.ev (s • ξ) f = s.1 ^ j * T'.ev ξ f) : T'.ideal_tuple_condition j f := by
  have : T'.recursive_weight_bound f = monomial j f := map_injective (T'.ev ξ : T'.R →+* ℂ) g (eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton 0).infinite_compl.mono fun s q => (eval_map _ _).trans ((eval_weight_polynomial f ξ (.mk0 s q)).trans ((h _).trans (by simp [mul_comm])))))
  have k := recursive_coeff_mem_1 f j
  rwa [this, coeff_monomial_same] at k
theorem stable_under_fiber_extension (a i x) : T'.ev x (L.lam a (m.z i)) = L.s a x * smul_mixed_monomial_inl m (L.l x) i := ((L.ev.2 a 1 _ (m.map_zeta_ratio_inv_action i)).2 x).trans (by rw [pow_one]; rfl)
theorem det_scaled_evaluations_eq_smul (a i) : T'.ideal_tuple_condition L.b (L.lam a (m.z i)) := mul_one L.b ▸ (L.ev.2 a 1 _ (m.map_zeta_ratio_inv_action i)).1
def evaluation_pair_mem_relation : Set (m'.κ ⊕ Unit → ℂ) := {v | ∃ x, v ∘ .inl = smul_mixed_monomial_inl m' x ∧ (complex_coordinate_components e (smul_mixed_monomial_inl m (L.l x))).eval (v (.inr ())) = 0}
def inv_height_bound_iff_mul_mem : MvPolynomial (m'.κ ⊕ Unit) Alg_100 →ₐ[Alg_100] T'.R[X] := MvPolynomial.aeval (Sum.elim (fun i => C (m'.z i)) fun _ => X)
theorem specialize_mixed_monomial (g x) : (inv_height_bound_iff_mul_mem m' g).map (T'.ev x : T'.R →+* ℂ) = exists_generic_point_of_prime (smul_mixed_monomial_inl m' x) (g.map (algebraMap Alg_100 ℂ)) :=
  (MvPolynomial.comp_aeval_apply _ (mapAlgHom (T'.ev x)) g).trans ((congrArg (MvPolynomial.aeval · g)
    (funext (Sum.rec (fun _ => map_C _) fun _ => map_X _))).trans (MvPolynomial.aeval_map_algebraMap ℂ _ g).symm)
theorem eval_zero_of_specialization_zero {g} : g ∈ MvPolynomial.vanishingIdeal ℂ (evaluation_pair_mem_relation m m' L e) ↔ ∀ x t, (complex_coordinate_components e (smul_mixed_monomial_inl m (L.l x))).eval t = 0 → (exists_generic_point_of_prime (smul_mixed_monomial_inl m' x) g).eval t = 0 :=
  ⟨fun h x t q => (eval_specialization_eq_eval_sum _ _ _).trans (h _ ⟨x, rfl, q⟩), fun h v ⟨x, p, q⟩ => Eq.trans (by
    rw [eval_specialization_eq_eval_sum, ← p]; exact congrArg (MvPolynomial.eval · g) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))) (h x _ q)⟩
theorem exists_lift_of_coeff_mem {N : T'.R[X]} (h : ∀ j, N.coeff j ∈ T'.exists_base_coordinates_of_galois_stable_line m'.Γ) : ∃ f, inv_height_bound_iff_mul_mem m' f = N := by
  choose P p using fun j => (MvPolynomial.aeval m'.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m'.full _).1 (h j)))
  refine ⟨∑ j ∈ N.support, (P j).rename .inl * .X (.inr ()) ^ j, (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) N.as_sum_support.symm)⟩
  rw [map_mul, map_pow, inv_height_bound_iff_mul_mem, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, ← C_mul_X_pow_eq_monomial, ← p]
  exact congrArg (· * X ^ j) (MvPolynomial.comp_aeval_apply m'.z (CAlgHom (R := Alg_100)) (P j)).symm
variable {e} (k : Function.Injective e)
include k
theorem exists_separating_vanishing_polynomial (y : T'.X) : ∃ f ∈ MvPolynomial.vanishingIdeal ℂ (evaluation_pair_mem_relation m m' L e), exists_generic_point_of_prime (smul_mixed_monomial_inl m' y) f ≠ 0 := by
  obtain ⟨Q, q⟩ : ∃ Q : T'.R[X], ∀ x, Q.map (T'.ev x : T'.R →+* ℂ) = complex_coordinate_components Fin.val (L.s · x) * complex_coordinate_components e (smul_mixed_monomial_inl m (L.l x)) :=
    ⟨∑ a, X ^ a.1 * complex_coordinate_components e fun i => L.lam a (m.z i), fun x => by
      rw [Polynomial.map_sum, complex_coordinate_components, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Polynomial.map_mul, map_coordinate_components_eq_smul _ _ (T'.ev x : T'.R →+* ℂ) (stable_under_fiber_extension m L a · x), Polynomial.map_pow, map_X, ← C_mul_X_pow_eq_monomial]; ring⟩
  obtain ⟨ι, _, γ, ⟨i, u⟩, fx⟩ := m'.norm Q
  obtain ⟨f, z⟩ := exists_lift_of_coeff_mem m' fx
  replace z : ∀ x, exists_generic_point_of_prime (smul_mixed_monomial_inl m' x) (f.map (algebraMap Alg_100 ℂ)) = ∏ i, (Q.map (T'.ρ (γ i) : T'.R →+* T'.R)).map (T'.ev x : T'.R →+* ℂ) := fun x => by
    rw [← specialize_mixed_monomial, z, Polynomial.map_prod]
  refine ⟨_, (eval_zero_of_specialization_zero m m' L e).2 fun x t r => ?_, (z y).trans_ne (Finset.prod_ne_zero_iff.2 fun j _ => ?_)⟩
  · rw [z, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [u, q, eval_mul, r, mul_zero])
  · rw [Polynomial.map_map, show (T'.ev y : T'.R →+* ℂ).comp (T'.ρ (γ j) : T'.R →+* T'.R) = (T'.ev ((γ j).1⁻¹ • y) : T'.R →+* ℂ) from
      RingHom.ext (eval_action (γ j).1 y), q]
    exact mul_ne_zero (coordinate_ne_zero_iff_valuation_one Fin.val_injective (L.local_orbit_comparison _)) (coordinate_ne_zero_iff_valuation_one k (m.ne_zero_of_order_eq_one _))
theorem local_orbit_comparison (g : GeneralPosition_1 ξ) (l : ∀ i, e i ≤ n) (l' : n ≤ R) (c : Fintype.card (m'.κ ⊕ Unit) ≤ R) {D} (d : exists_uniform_valuation_bound_of_is_algebraic^[8] (exists_uniform_valuation_bound_of_is_algebraic^[8] (exists_uniform_valuation_bound_of_is_algebraic^[8] (R + 2))) ≤ D)
    (h : MvPolynomial.vanishingIdeal ℂ (evaluation_pair_mem_relation m m' L e) ≤ .span {f ∈ MvPolynomial.vanishingIdeal ℂ (evaluation_pair_mem_relation m m' L e) | ZeroFreePolydisc R f}) (y : T'.X) :
    ∃ W : m.κ → T'.R, (∃ i, T'.ev y (W i) ≠ 0) ∧ ∃ s, ∀ i, T'.ideal_tuple_condition ((R + 1) * n) (W i) ∧ T'.ev ξ (W i) = s * smul_mixed_monomial_inl m (L.l ξ) i ∧
      absolute_value_profile_condition D (smul_mixed_monomial_inl m' ξ, T'.ev ξ (W i)) := by
  obtain ⟨f, ⟨f1, f2⟩, map_ring_bifiltration_exp_mul_exp⟩ : ∃ f ∈ {f ∈ MvPolynomial.vanishingIdeal ℂ (evaluation_pair_mem_relation m m' L e) | ZeroFreePolydisc R f}, exists_generic_point_of_prime (smul_mixed_monomial_inl m' y) f ≠ 0 := by
    by_contra! z
    obtain ⟨f, p, q⟩ := exists_separating_vanishing_polynomial m m' L k y
    exact q ((Ideal.span_le (I := RingHom.ker (exists_generic_point_of_prime (smul_mixed_monomial_inl m' y)))).2 z (h p))
  obtain ⟨δ, d1, f, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := weighted_sum_on_count_fibre f2 map_ring_bifiltration_exp_mul_exp
  obtain ⟨⟨j, eventually_eq_of_equal_invariants⟩, a, a0⟩ := And.intro (m'.ne_zero_of_order_eq_one y) (L.local_orbit_comparison ξ)
  have bounded_complexity_polynomial_locus : ∀ (s : ℂˣ) x, smul_mixed_monomial_inl m' (s • x) = s.1 • smul_mixed_monomial_inl m' x := fun s x => funext (eval_chart_coordinate s x)
  have pm := fun a x => map_coordinate_components_eq_smul e _ (T'.ev x : T'.R →+* ℂ) (stable_under_fiber_extension m L a · x)
  have zero_free_polydisc_iff_ring_bifiltration := fun a (s : ℂˣ) => (map_coordinate_components_eq_smul e _ (T'.ev (s • ξ) : T'.R →+* ℂ) fun i => aeval_conjugate_diagonal (det_scaled_evaluations_eq_smul m L a i) s ξ).trans (congrArg _
    ((one_mul _).symm.trans (map_coordinate_components_eq_smul e _ (T'.ev ξ : T'.R →+* ℂ) fun i => (one_mul _).symm).symm))
  have P0 := (pm a ξ).trans_ne (mul_ne_zero (C_ne_zero.2 a0) (coordinate_ne_zero_iff_valuation_one k (m.ne_zero_of_order_eq_one _)))
  have c' := c.trans (Nat.le_add_right R 2)
  have extend_with_witnesses := closed_projective_embedding_mono (zero_free_polydisc_pow ((c'.trans (le_iterate_bounded_step 8 _)).trans (le_iterate_bounded_step 8 _)) (zero_free_polydisc_mul_1 (c'.trans (le_iterate_bounded_step 8 _)) (zero_free_polydisc_pow c' (zero_free_polydisc_variable (by omega) (.inl j))
    (e := R + 1 - δ) (by omega)) (closed_projective_embedding_mono p1 ((Nat.le_add_right R 2).trans (le_iterate_bounded_step 8 _))) ((Nat.le_add_left 2 R).trans (le_iterate_bounded_step 8 _)))
    (e := n) (((l'.trans (Nat.le_add_right R 2)).trans (le_iterate_bounded_step 8 _)).trans (le_iterate_bounded_step 8 _))) d
  obtain ⟨G, h_loc_16674⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap Alg_100 ℂ)).2 fun c q => by
    obtain ⟨μ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 q
    obtain ⟨P, n, -, -, z⟩ := extend_with_witnesses.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars Int.cast_injective ⟨P, n, z⟩)⟩, rfl⟩
  have exists_congruent_lift_of_small_coordinates : ∀ x, (inv_height_bound_iff_mul_mem m' G).map (T'.ev x : T'.R →+* ℂ) = (C (smul_mixed_monomial_inl m' x j) ^ (R + 1 - δ) * exists_generic_point_of_prime (smul_mixed_monomial_inl m' x) f) ^ n := fun x => by
    rw [specialize_mixed_monomial, h_loc_16674]; simp [exists_generic_point_of_prime]
  rw [← h_loc_16674] at extend_with_witnesses
  have exists_monic_division_degree_bound := dvd_pow_of_vanishing P0 (n := n) (natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (l i)))
    (g := C (smul_mixed_monomial_inl m' ξ j) ^ (R + 1 - δ) * exists_generic_point_of_prime (smul_mixed_monomial_inl m' ξ) f) fun t z => by
      rw [eval_mul, transpose_mul_form_eq_form_mul _ t fun s s0 => ?_, mul_zero]
      obtain ⟨b, exi_122⟩ := L.local_orbit_comparison (Units.mk0 s s0 • ξ)
      have := congrArg (eval t) ((pm b _).symm.trans (zero_free_polydisc_iff_ring_bifiltration b (.mk0 s s0)))
      rw [pm, eval_mul, eval_C, mul_eq_zero_iff_left a0] at z
      simp only [pm, eval_mul, eval_C, z, mul_zero, mul_eq_zero_iff_left exi_122] at this
      exact (congrArg (fun u => (exists_generic_point_of_prime u _).eval t) (bounded_complexity_polynomial_locus (.mk0 s s0) ξ)).symm.trans ((eval_zero_of_specialization_zero m m' L e).1 f1 _ t this)
  rw [← exists_congruent_lift_of_small_coordinates] at exists_monic_division_degree_bound
  choose H scaled_pairing_coeff_square_bound using fun i => exists_pos_of_local_eval_bounds T'.Ω g exists_monic_division_degree_bound (e i)
  simp only [coordinate_coeff_apply _ k] at scaled_pairing_coeff_square_bound
  obtain ⟨h, exists_monic_division_degree_bound⟩ := exists_monic_division_degree_bound
  have mem_iff_mul_vec_eq := fun i x => (Polynomial.map_mul _).symm.trans ((congrArg (Polynomial.map (T'.ev x : T'.R →+* ℂ)) (scaled_pairing_coeff_square_bound i).symm).trans
    ((Polynomial.map_mul _).trans (congrArg (· * _) (map_C _))))
  have hx : ∀ i μ, T'.ev ξ ((H i).coeff μ) = T'.ev ξ (L.lam a (m.z i)) * h.coeff μ := fun i μ => (coeff_map (T'.ev ξ : T'.R →+* ℂ) μ).symm.trans
    ((congrArg (coeff · μ) (mul_left_cancel₀ P0 ((mem_iff_mul_vec_eq i ξ).trans ((congrArg _ exists_monic_division_degree_bound).trans (mul_left_comm _ _ _))))).trans (coeff_C_mul _))
  have PolynomialMatrixConditions := (exists_congruent_lift_of_small_coordinates y).trans_ne (pow_ne_zero n (mul_ne_zero (pow_ne_zero _ (C_ne_zero.2 eventually_eq_of_equal_invariants)) p2))
  obtain ⟨i, μ, n0⟩ : ∃ i μ, T'.ev y ((H i).coeff μ) ≠ 0 := by
    by_contra! z
    rw [show inv_height_bound_iff_mul_mem m' G = ∑ i, X ^ e i * H i from mul_left_cancel₀ (a := complex_coordinate_components e fun i => L.lam a (m.z i)) (fun z => P0 (by rw [z, Polynomial.map_zero])) (by
      simp only [Finset.mul_sum, mul_left_comm _ (X ^ _), ← scaled_pairing_coeff_square_bound]
      simp only [complex_coordinate_components, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, mul_assoc, mul_left_comm]), Polynomial.map_sum] at PolynomialMatrixConditions
    exact PolynomialMatrixConditions (Finset.sum_eq_zero fun i _ => (Polynomial.map_mul _).trans (mul_eq_zero_of_right _ (Polynomial.ext fun μ => (coeff_map _ μ).trans (z i μ))))
  have h0 := right_ne_zero_of_mul ((hx i μ).symm.trans_ne fun z => n0 (by rw [g (z.trans (map_zero _).symm), map_zero]))
  refine ⟨fun i => (H i).coeff μ, ⟨i, n0⟩, L.s a ξ * h.coeff μ, fun i => ⟨homogeneous_of_eval_smul g fun s => ?_, by rw [hx, stable_under_fiber_extension]; ring, ?_⟩⟩
  · have : (H i).map (T'.ev (s • ξ) : T'.R →+* ℂ) = C (s.1 ^ ((R + 1) * n)) * (H i).map (T'.ev ξ : T'.R →+* ℂ) :=
      mul_left_cancel₀ ((zero_free_polydisc_iff_ring_bifiltration a s).trans_ne (mul_ne_zero (C_ne_zero.2 (pow_ne_zero _ s.ne_zero)) P0)) (by
        rw [mem_iff_mul_vec_eq, zero_free_polydisc_iff_ring_bifiltration, mul_mul_mul_comm, mem_iff_mul_vec_eq, exists_congruent_lift_of_small_coordinates, exists_congruent_lift_of_small_coordinates, bounded_complexity_polynomial_locus, projection_eq_of_bracket_eq_zero, ← Nat.sub_add_cancel (d1.trans (R.le_add_right 1))]
        simp only [RingHom.coe_coe, aeval_conjugate_diagonal (det_scaled_evaluations_eq_smul m L a i), Pi.smul_apply, smul_eq_mul, map_mul, map_pow, Nat.add_sub_cancel]; ring)
    exact (coeff_map (T'.ev _ : T'.R →+* ℂ) μ).symm.trans ((congrArg (coeff · μ) this).trans ((coeff_C_mul _).trans (congrArg _ (coeff_map _ μ))))
  · have := profile_mul_coeff extend_with_witnesses ((specialize_mixed_monomial m' G ξ).symm.trans_ne (exists_monic_division_degree_bound.trans_ne (mul_ne_zero P0 fun z => h0 (by rw [z, coeff_zero])))) (exists_monic_division_degree_bound.symm.trans (specialize_mixed_monomial m' G ξ))
      ((l i).trans (((((l'.trans (Nat.le_add_right R 2)).trans (le_iterate_bounded_step 8 _)).trans (le_iterate_bounded_step 8 _)).trans (le_iterate_bounded_step 8 _)).trans d)) h0
    rwa [coeff_map, coordinate_coeff_apply _ k, RingHom.coe_coe, ← hx] at this
omit k
theorem mk (g : GeneralPosition_1 ξ) {N b : ℕ} (exi_122 : 0 < b) (W : Fin N → m.κ → T'.R) (h : ∀ a, ∃ s, ∀ i, T'.ideal_tuple_condition b (W a i) ∧ T'.ev ξ (W a i) = s * smul_mixed_monomial_inl m (L.l ξ) i)
    (c : ∀ y, ∃ a i, T'.ev y (W a i) ≠ 0) : ∃ L' : SeparatingLevelCoordinates T T', L'.l = L.l ∧ L'.b = b ∧ L'.N = N ∧ ∀ a i, ∃ a', W a' i = L'.lam a (m.z i) := by
  choose s h using h
  choose ι n0 using fun y => m.ne_zero_of_order_eq_one (L.l y)
  choose α a0 using L.local_orbit_comparison
  let Λ (a) : T.R →ₐ[Alg_100] ℂ := (eval₂AlgHom (T.ev (L.l ξ)) (s a) fun _ => .all _ _).comp T.recursive_weight_bound
  have ev : ∀ a j f, T.ideal_tuple_condition j f → Λ a f = s a ^ j * T.ev (L.l ξ) f := fun a j f d =>
    (congrArg (eval₂ _ _) (weight_eq_monomial d)).trans ((eval₂_monomial _ _).trans (mul_comm _ _))
  have specialize_integer_variables : ∀ a i, Λ a (m.z i) = T'.ev ξ (W a i) := fun a i => by rw [ev a 1 _ (m.map_zeta_ratio_inv_action i), (h a i).2, pow_one]; rfl
  have id : ∀ a j f, T.ideal_tuple_condition j f → ∀ u i, T'.ev ξ (L.lam u (m.z i) ^ j) * Λ a f = T'.ev ξ (W a i ^ j * L.lam u f) := fun a j f d u i => by
    rw [ev a j f d, map_mul, map_pow, map_pow, stable_under_fiber_extension, (h a i).2, (L.ev.2 u j f d).2]; ring
  have wei_121 : ∀ y j, T'.ev y (L.lam (α y) (m.z (ι y)) ^ j) ≠ 0 := fun y j => by rw [map_pow, stable_under_fiber_extension]; exact pow_ne_zero _ (mul_ne_zero (a0 y) (n0 y))
  let ψ := (AlgEquiv.ofInjective (T'.ev ξ) g).symm
  have h_loc_5319 : ∀ u, T'.ev ξ (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (T'.ev ξ).range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (T'.ev ξ).range := m.generated_subring_le (S := ((T'.ev ξ).range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => ⟨_, (specialize_integer_variables a i).symm⟩
    obtain ⟨n, f, d, rfl⟩ := T.transfer_invariant_valuation_predicate f
    letI := (T'.ev ξ).toRingHom.toAlgebra
    refine map_sum (Λ a) _ _ ▸ sum_mem fun j _ => ?_
    obtain ⟨P, p, q⟩ := (m.is_integral_over_top (f j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (T'.ev ξ).range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => h_loc_5319 ⟨_, u f f.2⟩)
    obtain ⟨v, z⟩ := TorsionUniformization_1.dvd_of_scale_roots_eval_zero (.id _) p (fun z => wei_121 ξ j ((congrArg _ z).trans (map_zero _))) (g ((eval₂_at_apply (T'.ev ξ).toRingHom _).symm.trans
      ((eval₂_congr rfl (id a j _ (d j) _ _).symm rfl).trans ((scaleRoots_eval₂_mul _ _ _).trans ((mul_eq_zero_of_right _ q).trans (map_zero _).symm)))))
    exact ⟨v, mul_left_cancel₀ (wei_121 ξ j) ((map_mul _ _ _).symm.trans ((congrArg _ z).symm.trans (id a j _ (d j) _ _).symm))⟩
  obtain ⟨l, el⟩ : ∃ l : Fin N → T.R →ₐ[Alg_100] T'.R, ∀ a f, T'.ev ξ (l a f) = Λ a f :=
    ⟨fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), fun a f => h_loc_5319 _⟩
  replace id := fun a j f d u i x => (map_mul _ _ _).symm.trans (congrArg (T'.ev x) (g ((map_mul _ _ _).trans ((congrArg _ (el a f)).trans (id a j f d u i)))))
  have specialize_coefficients : ∀ a j f, T.ideal_tuple_condition j f → ∀ y, T'.ev y (l a f) = (T'.ev y (W a (ι y)) / smul_mixed_monomial_inl m (L.l y) (ι y)) ^ j * T.ev (L.l y) f := fun a j f d y =>
    mul_left_cancel₀ (wei_121 y j) (by
      rw [id a j f d, map_mul, map_pow, map_pow, stable_under_fiber_extension, (L.ev.2 _ j f d).2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, mul_assoc (L.s _ _),
        mul_div_cancel₀ (b := smul_mixed_monomial_inl m (L.l y) (ι y)) _ (n0 y), mul_comm (L.s _ _)])
  have mem_span_bounded_kernel_vectors := fun a i => g ((el a _).trans (specialize_integer_variables a i))
  refine ⟨⟨L.l, N, l, _, b, ⟨exi_122, fun a j f d => ⟨homogeneous_of_eval_smul g fun t => mul_left_cancel₀ ((aeval_conjugate_diagonal (total_degree_pow_le_of_mul_le (det_scaled_evaluations_eq_smul m L _ _) j) t ξ).trans_ne
    (mul_ne_zero (pow_ne_zero _ t.ne_zero) (wei_121 ξ j))) ?_, specialize_coefficients a j f d⟩⟩, fun y => (c y).imp fun a ⟨i, n⟩ z => n ?_⟩, rfl, rfl, rfl, fun a i => ⟨a, (mem_span_bounded_kernel_vectors a i).symm⟩⟩
  · rw [id a j f d, aeval_conjugate_diagonal (total_degree_mul_le_of_add_le (total_degree_pow_le_of_mul_le (h a _).1 j) (L.ev.2 _ j f d).1), aeval_conjugate_diagonal (total_degree_pow_le_of_mul_le (det_scaled_evaluations_eq_smul m L _ _) j), mul_mul_mul_comm, id a j f d, add_comm, pow_add]
  · rw [← mem_span_bounded_kernel_vectors, specialize_coefficients a 1 _ (m.map_zeta_ratio_inv_action i), z, pow_one, zero_mul]
end PolynomialMethods.M.IntegralPolynomialRelations_1
