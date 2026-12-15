import P.IsBoundedIndependentPresentation_M42782
import P.ExistsCommonAlgebraicGermScaling_M80438
import P.ContDiffClmApplyOfContDiff_M19583
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsIntermediateFieldWithIndepGenera_M95694
import P.EvalEqZeroOfMappedThetaVanishing_M51349
import P.VanishingOfBaseFieldVanishing_M69940
import P.EventuallyTransferToAlgClosedFields_M12260

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.M.ValuedSubfields_1
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators Matrix MvPolynomial Set PolynomialMethods.K PolynomialMethods.AckermannBounds_1
open Algebra (adjoin subset_adjoin adjoin_le)
open finite_scale_index.exists_large_orbit_image_subset (integral_elem_of_monic_eval elliptic_relation_descent)
open finite_scale_index.valuation_polynomial_data_1.constantZero_1 (finite_place_approximation homogeneous_ideal_dependence)

variable {R r j k : ℕ} {σ κ : Type} [Fintype σ] [Fintype κ]
theorem le_growth_of_le (j R : ℕ) : R ≤ A j R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem weighted_polynomial_submodule_of_lattice_pairs : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem extend_rational_matrix_algebra (b : ContainsSpecialLinear_1 R) : ContainsSpecialLinear_1 (A j R) := b.trans (le_growth_of_le j R)
theorem small {β : Type} [WeightedAutomorphyFactor ℂ β] (b : ContainsSpecialLinear_1 R) (c : smooth_transition_chain_rule ℂ β ≤ A 1 R) {x : β} (h : ArithmeticProjectorData ℂ (A 2 (A 1 R)) () x) : dependent_automorphy_entries ℂ (A 4 R) x :=
  box_parametrization_principle.weighted_vanishing_transfer.1 Unit β _ (extend_rational_matrix_algebra (extend_rational_matrix_algebra b)) (Nat.zero_le _) (c.trans (le_growth_of_le 2 _)) () x nofun h
omit [Fintype σ] in
theorem lift {P : MvPolynomial σ ℂ} (h : ZeroFreePolydisc R P) : ∃ G : MvPolynomial σ Alg_100, map (algebraMap Alg_100 ℂ) G = P := by
  refine mem_range_map_iff_coeffs_subset.2 fun c u => ?_
  obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 u
  obtain ⟨p, p0, -, -, e⟩ := h.2 μ
  exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨p, p0, e⟩)⟩, rfl⟩
omit [Fintype σ] in
theorem projective_bound_of_coeff_le {G : MvPolynomial σ Alg_100} (h : ZeroFreePolydisc R (map (algebraMap Alg_100 ℂ) G)) : ZeroFreePolydisc R G :=
  ⟨by simpa only [totalDegree, support_map_of_injective G (algebraMap Alg_100 ℂ).injective] using h.1,
    fun μ => K.ValuedSubfields_1.dependent_of_injective_map (algebraMap Alg_100 ℂ) (coeff_map (algebraMap Alg_100 ℂ) G μ ▸ h.2 μ)⟩
theorem hol_100 (b : ContainsSpecialLinear_1 R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ ℂ} (p : ZeroFreePolydisc R P) (P0 : P ≠ 0) (d : Q ∣ P) {μ} (e : Q.coeff μ = 1) :
    ZeroFreePolydisc (A 4 R) Q := by
  classical
  have : ScaleDominates (det_102 b) (Fintype.card σ) 0 := ⟨n⟩
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 b) p
  have q := reconstruct_from_coefficients ((totalDegree_le_of_dvd_of_isDomain d P0).trans p.1)
  obtain ⟨μ, rfl⟩ : μ ∈ range (local_congruence_of_intertwining : MonomialPhaseOperator σ R → _) := by_contra fun z => one_ne_zero (e.symm.trans (q ▸ coeff_zero_of_not_mem_range _ z))
  obtain ⟨Q', rfl⟩ := d
  have group_action_of_lie_data : {c : MonomialPhaseOperator σ R → ℂ | (valuation_bound_polynomial_eval c).coeff (local_congruence_of_intertwining μ) = 1 ∧ valuation_bound_polynomial_eval c ∣ Q * Q'}.Finite :=
    (finite_normalized_polynomial_divisors P0 (local_congruence_of_intertwining μ)).preimage (f := valuation_bound_polynomial_eval) fun c _ c' _ z => funext fun m => by rw [← coeff_bounded_polynomial_eval c, z, coeff_bounded_polynomial_eval]
  have w := (box_parametrization_principle.polynomial_methods_valuation_extension_principle Unit (MonomialPhaseOperator σ R → ℂ) _ (extend_rational_matrix_algebra b) (Nat.zero_le _) (bound_of_contains_special_linear b _) (fun _ u => u.2 μ = 1 ∧ ∃ c : MonomialPhaseOperator σ R → ℂ, ∀ w : σ → ℂ,
    eval w (valuation_bound_polynomial_eval u.2) * eval w (valuation_bound_polynomial_eval c) = eval w (Q * Q')) (bounded_relation_estimate b) () () (fun m => Q.coeff (local_congruence_of_intertwining m)) ⟨e, fun m => Q'.coeff (local_congruence_of_intertwining m), fun w => by
      rw [q, reconstruct_from_coefficients ((totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ rfl) P0).trans p.1), map_mul]⟩).2
    (by
      refine group_action_of_lie_data.countable.mono ?_
      rintro c ⟨u, c', v⟩
      exact ⟨(coeff_bounded_polynomial_eval c μ).trans u, valuation_bound_polynomial_eval c', MvPolynomial.funext fun w => by rw [← v, ← map_mul]⟩)
  exact q ▸ zero_free_polydisc_of_coeff_bounds (fun m => small b (bound_of_contains_special_linear b _) w.1 (m, ())) ((bound_of_contains_special_linear b _).trans (le_growth_of_le 3 _))
section
variable (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) {V : (κ → ℂ) → Prop} (hV : bounded_automorphy_condition R V)
include b n hV
theorem adjoin_right_coordinate_eq_one : (bounded_automorphy_condition (A 1 R) fun p : Unit × (κ → ℂ) => V p.2) ∧ smooth_transition_chain_rule ℂ (κ → ℂ) ≤ A 1 R := by
  have : ScaleDominates (det_102 b) (Fintype.card κ) 0 := ⟨n⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 b) hV).comp
  exact ⟨bounded_relation_estimate b, bound_of_contains_special_linear b _⟩
variable (l : r ≤ R)
include l
theorem is_term_conditional_prod : (bounded_automorphy_condition (A 1 R) fun p : Matrix (Fin r) κ ℂ × (Fin r → ℂ) => ∃ w, V w ∧ p.2 = p.1 *ᵥ w) ∧ smooth_transition_chain_rule ℂ (Matrix (Fin r) κ ℂ) ≤ A 1 R := by
  have : ScaleDominates (det_102 b) (Fintype.card κ) 0 := ⟨n⟩
  have : ScaleDominates (det_102 b) r 0 := ⟨l⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 b) hV).comp
  exact ⟨bounded_relation_estimate b, bound_of_contains_special_linear b _⟩
theorem valuation_bound_mapped_linear_sum {g : (κ → ℂ) × ℂ → ℂ} (h : GeneratedDegreeBound ℂ R g) {π : Matrix (Fin r) κ ℤ} (s : ∀ b i, |π b i| ≤ R) : (bounded_automorphy_condition (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ p.1 = π.map (Int.cast : ℤ → ℂ) *ᵥ w ∧ g (w, p.2) = 0 ∧ ∃ t, ¬ g (w, t) = 0) ∧ smooth_transition_chain_rule ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : ScaleDominates (det_102 b) (Fintype.card κ) 0 := ⟨n⟩
  have : ScaleDominates (det_102 b) r 0 := ⟨l⟩
  have : ∀ x y, ScaleDominates (det_102 b) (π x y).natAbs 0 := fun x y => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s x y))⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 b) hV).comp
  have := (PadicComplexValuation.reindex_bounded_family (s := det_102 b) h).comp
  exact ⟨bounded_relation_estimate b, bound_of_contains_special_linear b _⟩
omit hV in
theorem incompatible_normalized_graphs {V : (κ → ℂ) × (Option (Fin r) → ℂ) → Prop} (hV : bounded_automorphy_condition R V) : (bounded_automorphy_condition (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ w.2 none = p.2 ∧ ∀ b, w.2 (some b) = p.1 b) ∧ smooth_transition_chain_rule ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : ScaleDominates (det_102 b) (Fintype.card κ) 0 := ⟨n⟩
  have : ScaleDominates (det_102 b) r 0 := ⟨l⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 b) hV).comp
  exact ⟨bounded_relation_estimate b, bound_of_contains_special_linear b _⟩
end

variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) {π : Matrix (Fin r) m.κ ℤ} {x : Fin r → T.R}
theorem eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds := PolynomialMethods.K.is_lie_invariant.eval_eq_zero_of_mapped_theta_vanishing box_parametrization_principle.norm_pairing_le_of_orthogonal box_parametrization_principle.exists_bounded_conjugate_fields box_parametrization_principle.weighted_vanishing_transfer box_parametrization_principle.number_field_valuation_condition_holds_6 box_parametrization_principle.polynomial_methods_valuation_extension_principle
omit [Fintype σ] in
theorem eval_frobenius_scaling (y : T.X) (u : σ → T.R) (G : MvPolynomial σ Alg_100) :
    aeval (fun i => T.ev y (u i)) (map (algebraMap Alg_100 ℂ) G) = T.ev y (aeval u G) :=
  (aeval_map_algebraMap ℂ _ G).trans (comp_aeval_apply u (T.ev y) G).symm
theorem mixed_monomial_mul_vec (π : Matrix (Fin r) m.κ ℤ) (y : T.X) :
    (fun b => T.ev y ((π.map (Int.cast : ℤ → T.R) *ᵥ m.z) b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ smul_mixed_monomial_inl m y := funext fun b => by
  simp [mulVec, dotProduct, smul_mixed_monomial_inl]
theorem integral_of_homogeneous_factorization (f : T.R) : IsIntegral (adjoin Alg_100 (range m.z)) f :=
  (m.is_integral_over_top f).map_of_comp_eq (Subring.inclusion (m.generated_subring_le (S := (adjoin Alg_100 (range m.z)).toSubring)
    (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => subset_adjoin ⟨i, rfl⟩)) (RingHom.id _) rfl
theorem is_integral_of_generators {S : Subalgebra Alg_100 T.R} (h : ∀ i, IsIntegral S (m.z i)) (f : T.R) : IsIntegral S f :=
  integral_elem_of_monic_eval (fun _ u => adjoin_le (S := (integralClosure _ T.R).restrictScalars Alg_100) (range_subset_iff.2 h) u) (integral_of_homogeneous_factorization m f)
include m in
theorem gen : ∃ ξ : T.X, GeneralPosition_1 ξ := by
  have : Countable Alg_100 := ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u).to_subtype
  have : Algebra.FiniteType Alg_100 (adjoin Alg_100 (range m.z)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩)
  obtain ⟨φ, i⟩ := K.R.siegel_height_consequence (k := Alg_100) (B := adjoin Alg_100 (range m.z))
  obtain ⟨y, -⟩ := constantZero_1.exists_algebraic_specialization_unit m
  obtain ⟨c, u, v⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨y, rfl⟩).1
  let ζ : m.κ → adjoin Alg_100 (range m.z) := fun i => ⟨_, subset_adjoin ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial m.κ Alg_100, (aeval ζ P).1 = aeval m.z P := comp_aeval_apply ζ (Subalgebra.val _)
  obtain ⟨ξ, q⟩ := (m.homogeneous_system_of_integral_extension fun i => φ (ζ i)).2 ⟨⟨c, u, fun j a z => v j a ((congrArg (fun t => T.ev y t.1)
    ((map_eq_zero_iff φ i).1 z)).trans (map_zero _))⟩, fun P z => by
      rw [← comp_aeval_apply, show aeval ζ P = 0 from Subtype.ext ((e P).trans z), map_zero]⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => by_contra fun pair_eq_code_of_equality => ?_⟩
  obtain ⟨⟨_, a⟩, a0, t, w⟩ := (integral_of_homogeneous_factorization m f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero pair_eq_code_of_equality)
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval Alg_100 m.z).le a
  refine a0 ((Subtype.ext (e P)).symm.trans ((map_eq_zero_iff φ i).1 ?_))
  rw [comp_aeval_apply, q, ← comp_aeval_apply, show aeval m.z P = f * t from w, map_mul, z, zero_mul]
variable {m}
theorem aeval_integral_of_coordinates_integral (a : AlgebraicIndependent Alg_100 x) (c : ∀ i, IsIntegral (adjoin Alg_100 (range x)) (m.z i)) (f : T.R) :
    (aeval (R := Alg_100) x).toRingHom.IsIntegralElem f :=
  letI := (aeval (R := Alg_100) x).toRingHom.toAlgebra
  (is_integral_of_generators m c f).map_of_comp_eq a.aevalEquiv.symm.toRingEquiv.toRingHom (RingHom.id _) (RingHom.ext fun u =>
    (a.algebraMap_aevalEquiv _).symm.trans (congrArg _ (a.aevalEquiv.apply_symm_apply u)))
theorem exi_113 {f : T.R} (i : (aeval (R := Alg_100) x).toRingHom.IsIntegralElem f) (a : Fin r → ℂ) :
    {c | ∃ y, (fun b => T.ev y (x b)) = a ∧ c = T.ev y f}.Finite := by
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := i
  refine (Polynomial.finite_setOf_isRoot (bracket_quadratic_form_le.map (aeval (R := Alg_100) a).toRingHom).ne_zero).subset ?_
  rintro _ ⟨y, rfl, rfl⟩
  rw [← comp_aeval]
  exact (Polynomial.eval_map _ _).trans ((Polynomial.hom_eval₂ _ _ (T.ev y).toRingHom _).symm.trans
    ((congrArg (T.ev y) definable_formula_exists_arrays).trans (map_zero _)))
theorem exists_map_of_cone_preserving (b : ContainsSpecialLinear_1 R) (l : r ≤ R) (a : AlgebraicIndependent Alg_100 x) (i : ∀ f, (aeval (R := Alg_100) x).toRingHom.IsIntegralElem f) (f : T.R) {ξ}
    (G : GeneralPosition_1 ξ) (h : ArithmeticProjectorData ℂ (A 2 (A 1 R)) (fun b => T.ev ξ (x b)) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) Alg_100), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, ZeroFreePolydisc (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[Alg_100] T.R) f = 0 := by
  let := (aeval (R := Alg_100) x).toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin r) Alg_100) T.R).2 a
  replace i : ∀ f : T.R, IsIntegral (MvPolynomial (Fin r) Alg_100) f := i
  obtain ⟨P, p, e, t, e'⟩ := h ()
  have : ScaleDominates (det_102 b) r 0 := ⟨l⟩
  have def_100 : ContainsSpecialLinear_1 (A 2 (A 1 R)) := extend_rational_matrix_algebra (extend_rational_matrix_algebra b)
  have n1 : Fintype.card (Option (Fin r)) ≤ A 2 (A 1 R) := (bound_of_contains_special_linear b _).trans (le_growth_of_le 2 _)
  have p' := closed_projective_embedding_mono (zero_free_polydisc_bind_1 (τ := (Fin r × Unit) ⊕ Unit) n1 ((bound_of_contains_special_linear b _).trans (le_growth_of_le 2 _)) (K.P.exists_rescaled_parameter_bounds def_100)
    (f := fun j => X (j.elim (some ·.1) fun _ => none)) (fun _ => zero_free_polydisc_variable (K.P.exists_rescaled_parameter_bounds def_100) _) p) (special_linear_small_rank def_100)
  have v : ∀ t, aeval (fun o : Option _ => o.elim t fun b => T.ev ξ (x b)) (bind₁ (fun j : (Fin r × Unit) ⊕ Unit =>
      X (j.elim (some ·.1) fun _ => none)) P) = ev (fun b => T.ev ξ (x b), t) P := fun t => (aeval_bind₁ _ _ _).trans
    (congrArg (eval · P) (funext (Sum.rec (fun _ => aeval_X _ _) fun _ => aeval_X _ _)))
  obtain ⟨H, scaled_pairing_coeff_square_bound⟩ := lift p'
  rw [← scaled_pairing_coeff_square_bound] at p' v
  have d : minpoly (MvPolynomial (Fin r) Alg_100) f ∣ optionEquivLeft Alg_100 _ H := minpoly.isIntegrallyClosed_dvd (i f) (by
    have := (eval_frobenius_scaling ξ (fun o : Option _ => o.elim f x) H).symm.trans ((congrArg (aeval · _)
      (funext (Option.rec rfl fun _ => rfl))).trans ((v _).trans e))
    refine Eq.trans ?_ ((map_eq_zero_iff _ G).1 this)
    exact RingHom.congr_fun (ringHom_ext (f := (Polynomial.eval₂RingHom (aeval (R := Alg_100) x).toRingHom f).comp
      (optionEquivLeft Alg_100 (Fin r)).toRingEquiv.toRingHom) (g := (aeval (R := Alg_100) fun o : Option _ => o.elim f x).toRingHom)
      (by simp) (Option.rec (by simp) (by simp))) H)
  obtain ⟨Q, complex_auxiliary_function_1⟩ := (optionEquivLeft Alg_100 (Fin r)).surjective (minpoly (MvPolynomial (Fin r) Alg_100) f)
  have s : ZeroFreePolydisc (A 8 R) Q := projective_bound_of_coeff_le (hol_100 (extend_rational_matrix_algebra def_100) (n1.trans (le_growth_of_le 1 _)) p' (fun z => e' (by rw [← v, z, map_zero]))
    (_root_.map_dvd _ ((map_dvd_iff (optionEquivLeft Alg_100 (Fin r))).1 (complex_auxiliary_function_1 ▸ d))) (by
      rw [coeff_map, ← optionEquivLeft_coeff_coeff Alg_100 Q _ 0, complex_auxiliary_function_1, (minpoly.monic (i f)).coeff_natDegree]; simp))
  refine ⟨_, minpoly.monic (i f), minpoly.irreducible (i f), ?_, fun j => ?_, minpoly.aeval _ f⟩ <;> rw [← complex_auxiliary_function_1]
  · exact (natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans s.1)
  · exact ⟨(totalDegree_coeff_optionEquivLeft_le _ _ Q j).trans s.1, fun μ => (optionEquivLeft_coeff_coeff Alg_100 Q j μ).symm ▸ s.2 _⟩
variable (b : ContainsSpecialLinear_1 R) (n : Fintype.card m.κ ≤ R) (hV : bounded_automorphy_condition R (· ∈ range (smul_mixed_monomial_inl m)))
include b n hV
theorem exists_monic_irreducible_degree_bound (l : r ≤ R) (N : IsBoundedIndependentPresentation m R π x) (f : T.R) {ξ} (G : GeneralPosition_1 ξ) (h : ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) Alg_100), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, ZeroFreePolydisc (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[Alg_100] T.R) f = 0 := by
  have i := aeval_integral_of_coordinates_integral N.ind N.int
  have ex : ∀ y, (fun b => T.ev y (x b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ smul_mixed_monomial_inl m y := fun y => by rw [N.eq]; exact mixed_monomial_mul_vec m π y
  obtain ⟨P, p, e, t⟩ := h ()
  obtain ⟨c1, c2⟩ := valuation_bound_mapped_linear_sum b n hV l (g := fun a => ev a P) (fun _ => ⟨P, p, fun _ => rfl⟩) N.sz
  exact exists_map_of_cone_preserving b l N.ind i f G ((box_parametrization_principle.polynomial_methods_valuation_extension_principle _ _ _ (extend_rational_matrix_algebra b) c2 (bound_of_contains_special_linear b _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
      ⟨_, ⟨ξ, rfl⟩, ex ξ, e, t⟩).2 (by
    obtain ⟨o, -, -, def_101⟩ := K.R.opt P
    obtain ⟨ρ, ist_100⟩ : ∃ ρ : (m.κ → ℂ) → Polynomial ℂ, ∀ w t, (ρ w).eval t = ev (w, t) P := ⟨_, fun w t => ((Polynomial.eval_map _ _).trans
      (def_101 ℂ w t)).trans (congrArg (eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))⟩
    refine (((Finite.pi' fun j => exi_113 (i (m.z j)) fun b => T.ev ξ (x b)).biUnion fun w _ => (ρ w).roots.finite_toSet).subset ?_).countable
    rintro c ⟨_, ⟨y, rfl⟩, u, v, s, v'⟩
    exact mem_biUnion (x := smul_mixed_monomial_inl m y) (fun j => ⟨y, (ex y).trans u.symm, rfl⟩) ((Polynomial.mem_roots fun z =>
      v' (by rw [← ist_100, z, Polynomial.eval_zero])).2 ((ist_100 _ _).trans v)))).1
theorem exists_bounded_independent_presentation : ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _), T.n + 1 ≤ R ∧ IsBoundedIndependentPresentation m (A 6 R) π x := by
  have specialize_integer_variables : ∀ {r} (π : Fin r → m.κ → ℤ), (fun b => ∑ i, π b i • m.z i) = (of π).map (Int.cast : ℤ → T.R) *ᵥ m.z := fun π =>
    funext fun b => Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _
  obtain ⟨r, π, s, a, c⟩ := exists_nonzero_polynomial_small_degree (k := Alg_100) (n := A 5 R) m.z fun r l π h => by
    obtain ⟨c1, c2⟩ := is_term_conditional_prod b n hV (l.trans n)
    have I := ((eval_eq_zero_of_mapped_theta_vanishing _ _ _ _ ((of π).map Int.cast) (extend_rational_matrix_algebra b) c2 ((Fintype.card_fin r).trans_le ((l.trans n).trans (le_growth_of_le 1 R))) c1).2 _
      (mem_insert _ _)).1
    rw [specialize_integer_variables] at h ⊢
    by_contra z
    refine h (algebraicIndependent_iff.2 fun P u => (map_eq_zero_iff _ (map_injective _ (algebraMap Alg_100 ℂ).injective)).1
      ((I.trans (Ideal.span_eq_bot.2 fun g v => by_contra fun symmetric_shear_conjugation => z ((van_200 T.ev T.ind symmetric_shear_conjugation fun y =>
        v.1 _ ⟨_, ⟨y, rfl⟩, mixed_monomial_mul_vec m _ y⟩).imp fun _ w => ⟨w.1, w.2.1.trans v.2, w.2.2⟩))).le ?_))
    rintro w ⟨_, ⟨y, rfl⟩, e⟩
    rw [show w = _ from e.trans (mixed_monomial_mul_vec m (of π) y).symm, eval_frobenius_scaling, u, map_zero]
  obtain ⟨π₀, h⟩ := homogeneous_ideal_dependence m
  obtain ⟨-, a₀, c₀⟩ := h _ rfl
  obtain rfl : r = T.n + 1 := le_antisymm (elliptic_relation_descent a fun _ => (is_integral_of_generators m c₀ _).isAlgebraic) (elliptic_relation_descent a₀ fun _ => (is_integral_of_generators m c _).isAlgebraic)
  have auxiliary_height_bound : ContainsSpecialLinear_1 (A 5 R) := extend_rational_matrix_algebra b
  have : ScaleDominates (det_102 auxiliary_height_bound) (Fintype.card m.κ) 0 := ⟨n.trans (le_growth_of_le 5 R)⟩
  refine ⟨of π, _, le_trans (elliptic_relation_descent (x := m.z ∘ (Fintype.equivFin _).symm) a fun _ => ?_) n,
    fun i j => (s i j).trans (Int.ofNat_le.2 (bound_of_contains_special_linear auxiliary_height_bound _)), specialize_integer_variables π, a, c⟩
  rw [EquivLike.range_comp]
  exact (integral_of_homogeneous_factorization m _).isAlgebraic
omit b n hV
variable {F : ℕ → ℕ} (g : GradedFractionGenerators F)
include g
theorem polynomial_condition_of_iteration : integral_polynomial_condition_10 (PolynomialMethods.mem_succ_of_bounded_iteration F) := fun _ _ R h _ _ _ l N f _ G t => (exists_monic_irreducible_degree_bound h.1 h.2.1 h.2.2.2.2.2 l N f G t).imp fun _ u =>
  ⟨u.1, u.2.1, u.2.2.1.trans (generated_subring_le g (by omega) R), fun i => closed_projective_embedding_mono (u.2.2.2.1 i) (generated_subring_le g (by omega) R), u.2.2.2.2⟩
theorem integral_property_of_iteration (transfer_invariant_valuation_predicate : graded_vanishing_filtration_bound_1 F) : integral_generators_polynomial_condition (PolynomialMethods.mem_succ_of_bounded_iteration F) := fun T m R ⟨b, n, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, hV⟩ x f s a c t => by
  obtain ⟨ξ, G⟩ := gen m
  have u : ∀ R, R ≤ F R := fun R => (le_growth_of_le 9 R).trans (g.le R)
  have : ScaleDominates (det_102 b) T.n 0 := ⟨mul_106⟩
  have l : Fintype.card (Option (Fin (T.n + 1))) ≤ F R := (bound_of_contains_special_linear b _).trans (generated_subring_le g (n := 1) (by omega) R)
  have h := transfer_invariant_valuation_predicate T m _ ⟨b.trans (u R), n.trans (u R), shifted_commutator_sandwich_eq_zero.trans (u R), mul_106.trans (u R), ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans (u R), K.P.expression_bound_condition_mono hV (u R)⟩ _
    (fun o : Option _ => o.elim f x) l fun o => (show lowering_eq_inv_smul_raising m R (o.elim f x) from o.rec t s).imp fun _ q =>
      ⟨q.1, q.2.1.trans (u R), fun i => (q.2.2.1 i).imp fun _ p => ⟨closed_projective_embedding_mono p.1 (u R), p.2⟩, q.2.2.2⟩
  have blm_100 : ContainsSpecialLinear_1 (F (F R)) := (b.trans (u R)).trans (u _)
  have exists_square_decomposition_of_quartic : T.n + 1 ≤ F (F R) := ((Nat.le_succ _).trans (by simpa using l)).trans (u _)
  have i := aeval_integral_of_coordinates_integral a c
  obtain ⟨c1, c2⟩ := incompatible_normalized_graphs blm_100 ((n.trans (u R)).trans (u _)) exists_square_decomposition_of_quartic h
  have e := (generated_subring_le g (j := 8) (n := 97) (by omega) (F (F R))).trans_eq (Function.iterate_add_apply F 97 2 R).symm
  exact (exists_map_of_cone_preserving blm_100 exists_square_decomposition_of_quartic a i f G ((box_parametrization_principle.polynomial_methods_valuation_extension_principle _ _ _ (extend_rational_matrix_algebra blm_100) c2 (bound_of_contains_special_linear blm_100 _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
    ⟨_, ⟨ξ, rfl⟩, rfl, fun _ => rfl⟩).2 (by
      refine (exi_113 (i f) fun b => T.ev ξ (x b)).countable.mono ?_
      rintro _ ⟨_, ⟨y, rfl⟩, v, w⟩
      exact ⟨y, funext w, v.symm⟩)).1).imp fun _ q => ⟨q.1, q.2.1, q.2.2.1.trans e, fun i => closed_projective_embedding_mono (q.2.2.2.1 i) e, q.2.2.2.2⟩
theorem minpoly_condition_succ : bounded_minpoly_derivative_multiplier (PolynomialMethods.mem_succ_of_bounded_iteration F) := fun T m R ⟨b, n, _, _, _, hV⟩ => by
  classical
  obtain ⟨π, x, l, N⟩ := exists_bounded_independent_presentation b n hV
  obtain ⟨ξ, G⟩ := gen m
  have := IsIntegrallyClosed.of_equiv N.ind.aevalEquiv.toRingEquiv
  have := charZero_of_injective_algebraMap (algebraMap Alg_100 (adjoin Alg_100 (range x))).injective
  have u := le_growth_of_le 6 R
  obtain ⟨s, h⟩ := exists_primitive_residue_multiple (n := A 14 R) m.z N.int fun i => by
    obtain ⟨Q, bracket_quadratic_form_le, -, definable_formula_exists_arrays, -, eva_104⟩ := exists_monic_irreducible_degree_bound (extend_rational_matrix_algebra b) (n.trans u) (K.P.expression_bound_condition_mono hV u) (l.trans u) N (m.z i) G (projector_data_of_eval_ratio (R := A 5 R) (extend_rational_matrix_algebra b)
      (n.trans (le_growth_of_le 5 R)) (zero_free_polydisc_variable (K.P.exists_rescaled_parameter_bounds (extend_rational_matrix_algebra b)) i) (zero_free_polydisc_const (exists_int_eq_coordinate (c := 1) (Int.ofNat_le.2 (K.P.exists_rescaled_parameter_bounds (k := 1) (extend_rational_matrix_algebra b))) (K.P.exists_rescaled_parameter_bounds (extend_rational_matrix_algebra b))))
      (by simp) (by simp [smul_mixed_monomial_inl]))
    refine ⟨_, (bracket_quadratic_form_le.map N.ind.aevalEquiv.toRingEquiv.toRingHom).ne_zero, Polynomial.natDegree_map_le.trans definable_formula_exists_arrays,
      (Polynomial.eval₂_map _ _ _).trans (Eq.trans ?_ eva_104)⟩
    exact congrArg (Q.eval₂ · _) (RingHom.ext N.ind.algebraMap_aevalEquiv)
  have auxiliary_height_bound : ContainsSpecialLinear_1 (A 14 R) := extend_rational_matrix_algebra b
  have : ScaleDominates (det_102 auxiliary_height_bound) (Fintype.card m.κ) 0 := ⟨n.trans (le_growth_of_le 14 R)⟩
  exact ⟨π, x, s, ⟨fun i j => (N.sz i j).trans (Int.ofNat_le.2 (generated_subring_le g (by omega) R)), N.eq, N.ind, N.int⟩, fun i =>
    ⟨(h i).1.trans (Int.ofNat_le.2 ((bound_of_contains_special_linear auxiliary_height_bound _).trans (weighted_polynomial_submodule_of_lattice_pairs.trans_le (generated_subring_le g (by omega) R)))), (h i).2⟩⟩
theorem valuation_extension_of_iteration : subst_hom_valuation_extension (PolynomialMethods.mem_succ_of_bounded_iteration F) := fun T m R M => by
  obtain ⟨π, x, s, ⟨p, rfl, a, c⟩, h⟩ := minpoly_condition_succ g T m R M
  obtain ⟨b, n, -, -, -, hV⟩ := M
  obtain ⟨c1, c2⟩ := adjoin_right_coordinate_eq_one b n hV
  obtain ⟨ξ, G⟩ := gen m
  refine ⟨le_antisymm (fun P u => K.R.mem_span_of_map_mem_span (L := ℂ) ((((eval_eq_zero_of_mapped_theta_vanishing _ _ _ _ () (extend_rational_matrix_algebra b) (Nat.zero_le _) (n.trans (le_growth_of_le 1 R)) c1).2 _
    (mem_insert _ _)).2 nofun).trans_le (Ideal.span_mono fun f v => ?_) ?_)) (Ideal.span_le.2 fun _ => And.right), ⟨ξ, G⟩, ?_, π, s,
      fun i => ⟨(h i).1, fun j => p j i⟩, a, fun i => ⟨c i, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := lift v.2
    exact ⟨f, ⟨closed_projective_embedding_mono (projective_bound_of_coeff_le v.2) (weighted_polynomial_submodule_of_lattice_pairs.trans_le (generated_subring_le g (by omega) R)), finite_place_approximation fun y => (eval_frobenius_scaling y _ f).symm.trans (v.1 _ ⟨y, rfl⟩)⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact (eval_frobenius_scaling y _ P).trans ((congrArg _ u).trans (map_zero _))
  · obtain ⟨_, ⟨y, rfl⟩, t⟩ := (box_parametrization_principle.polynomial_methods_valuation_extension_principle _ _ _ (extend_rational_matrix_algebra b) (Nat.zero_le _) c2 _ c1 () () _ ⟨ξ, rfl⟩).1
    exact ⟨y, fun j => is_dependent_over_set_mono_1 (small b c2 t j) (generated_subring_le g (by omega) R)⟩
  have k := (h i).2
  have := IsIntegrallyClosed.of_equiv a.aevalEquiv.toRingEquiv
  have i' := is_integral_of_generators m c
  generalize π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at *
  generalize ∑ i, s i • m.z i = y at *
  have := charZero_of_injective_algebraMap (algebraMap Alg_100 (adjoin Alg_100 (range x))).injective
  obtain ⟨t, t1, d, d0, e⟩ := (i' _).isAlgebraic.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero fun z =>
    (Polynomial.degree_derivative_lt (minpoly.ne_zero (i' y))).not_ge (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero
      (fun w => (minpoly.natDegree_pos (i' y)).ne' (Polynomial.natDegree_eq_zero_of_derivative_eq_zero w)) z))
  refine ⟨d.1, d.2, fun z => d0 (Subtype.ext z), ?_⟩
  rw [← union_singleton, Algebra.adjoin_union_eq_adjoin_adjoin, ← show _ = d.1 from e, mul_right_comm]
  exact mul_mem k (adjoin_le (singleton_subset_iff.2 (Polynomial.aeval_mem_adjoin_singleton _ y)) t1)

end PolynomialMethods.M.ValuedSubfields_1
