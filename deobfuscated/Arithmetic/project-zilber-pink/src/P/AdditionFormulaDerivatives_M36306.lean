import P.IsIntegralOfPrimeLocalTests_M50720
import P.PolynomialSpecializationOfIntegralHypo_M77511

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PolynomialMethods.analytic_descent_1
open MvPolynomial SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 finite_scale_index.H finite_scale_index.H.ValuedFieldIntegration
open PolynomialMatrix_4 hiding closed_projective_embedding_mono
open SiegelGeometry.scalar_extension_condition_1 hiding Int_100 rational_polynomial_eval rational_eval_eq_aeval rational_eval_mem
attribute [local irreducible] PolynomialMatrix_4.E

theorem exists_bounded_projective_presentation : ∀ (m k : ℕ) (S : Fin m → ℂ) (P : ℕ), PolynomialMatrix_4.ContainsSpecialLinear_1 P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
    (T : Fin r → L) (ξ : Fin m → L) (ev : divisor_section_space_1 T →+* ℂ) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ E ((k + m + 2) * m) P ∧
      ProjectiveImageCriterion S X (E k X) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := polynomial_specialization_of_integral_hypotheses level_subgroup.analytic_composition_bound box_parametrization_principle.finite_polynomial_system_estimate ApproximateDerivation_1.lie_residual_commutes box_parametrization_principle.valuation_absolute_value_estimate
  intro m
  induction m with
  | zero =>
    intro k S P hP
    obtain ⟨L, _, _, _, T, ev, M⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top ApproximateDerivation_1.lie_residual_commutes S (Z := E k P) (show 2 ≤ P by have := assemble_block_matrix hP; omega) fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, le_expansion _ _, M⟩
  | succ m ih =>
    intro k S P hP
    by_cases h : Indep S (E k P)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top ApproximateDerivation_1.lie_residual_commutes S (show 2 ≤ P by have := assemble_block_matrix hP; omega) h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, le_expansion _ _, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, pair_eq_code_of_equality⟩ := h
    obtain ⟨S', st⟩ := st m ℂ S f _ pair_eq_code_of_equality hf e0
    obtain ⟨r, X, L, _, _, _, T, coordinate_values, ev, N, matrix_map_mul_1, homogeneous_component_function, MatrixNorm_1, M⟩ := ih (k + 1) S' (E 1 (E k P)) ((hP.E k).E 1)
    have hX := ((hP.E k).E 1).mono homogeneous_component_function
    obtain ⟨h_loc_5076, ξ, N', M'⟩ := st _ L T coordinate_values ev N X _ (by have := assemble_block_matrix hX; omega) (le_trans (map_bilinear_expression (hP.E k)) homogeneous_component_function) M
    have residue_coordinate_1 : e ≤ X := b₀.trans (le_trans (by norm_num) hX)
    have l : X ^ e ≤ E 1 X := map_bilinear_expression hX
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, ((le_expansion k P).trans (le_expansion 1 _)).trans (homogeneous_component_function.trans h_loc_5076),
      l.trans ((bound_mono_right 1 MatrixNorm_1).trans ?_), {M' with indep := indep_mono M'.indep ((bound_mono_right k l).trans_eq (exp_iterate_add _ _ _))}⟩
    simp only [exp_iterate_add]
    exact exp_bound_mono (by nlinarith) P

variable {σ L : Type} [Field L] {T : σ → L} {X Y : ℕ} {z : L}
theorem is_dependent_over_set_mono_1 (h : is_dependent_over_set X z) (l : X ≤ Y) : is_dependent_over_set Y z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem exists_bounded_integral_multiple_2 (T : σ → L) (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) (h : is_dependent_over_set X z) : ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ X ∧ WeightedIrreducibilityBounds T (c * z) (E 1 X) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  replace h : ∀ k, (P.coeff k).natAbs ≤ X := fun k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k))
  have := lead (T := T) (a := z) hX (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => by
    rw [Polynomial.coeff_map]; exact zero_free_of_affine_coefficients (h k)) (by
    rw [Polynomial.eval₂_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  rw [Polynomial.leadingCoeff_map_of_injective (C_injective _ _), eq_intCast, map_intCast] at this
  exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 P0, h _, this⟩
theorem zero_free_polydisc_monomial_1 {μ : σ →₀ ℕ} (h : μ.sum (fun _ e => e) ≤ Y) : IntegralSpecialization_1.ZeroFreePolydisc (monomial μ (1 : ℤ)) Y := fun t ρ u v => by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (v i) _)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact (pow_le_pow_right₀ u h).trans (le_mul_of_one_le_left (by positivity) (one_le_two_pow_1 _))
variable [CharZero L] [IsAlgClosed L]
theorem exists_algebraic_preimage (j : L →+* ℂ) {z : ℂ} (h : is_dependent_over_set X z) : ∃ y, j y = z ∧ is_dependent_over_set X y ∧ IsAlgebraic ℚ y := by
  obtain ⟨P, P0, d, h, e⟩ := h
  obtain ⟨y, rfl⟩ := (IsAlgClosed.splits (P.map (Int.castRingHom L))).mem_range_of_isRoot
    ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0) (show ((P.map (Int.castRingHom L)).map j).IsRoot z by
      rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  have : Polynomial.aeval y P = 0 := j.injective (by rw [map_zero, ← e]; exact (Polynomial.aeval_algHom_apply j.toIntAlgHom y P).symm)
  exact ⟨y, rfl, ⟨P, P0, d, h, this⟩, IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, P0, this⟩⟩
theorem exists_natural_matrix_embedding {n : ℕ} {T : Fin n → L} (hT : IsTranscendenceBasis ℚ T) (pt : divisor_section_space_1 T →+* ℂ) :
    ∃ j : L →+* ℂ, ∀ a, IsAlgebraic ℚ a → j a = val pt a := by
  obtain ⟨t, ht⟩ := (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := exists_map_of_aeval_eq_zero_iff hT (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have := U.lie_102 hT
  let B := (algebraicClosure ℚ L).toSubfield
  have hB : ∀ a : B, B.subtype a ∈ divisor_section_space_1 T := fun a => mem_iff_forall_valuation_subrings.2 fun O _ q =>
    (is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap ℚ L)).1 (mem_algebraicClosure_iff.1 a.2).isIntegral O q
  let e := RingEquiv.ofBijective _ (j.comp B.subtype).rangeRestrictField_bijective
  obtain ⟨s, hs⟩ := (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 (j.comp B.subtype).fieldRange (Set.countable_range (j.comp B.subtype)).to_subtype).1
    ((pt.comp (B.subtype.codRestrict _ hB)).comp e.symm.toRingHom)
  exact ⟨s.toRingHom.comp j, fun a h => (hs (e ⟨a, mem_algebraicClosure_iff.2 h⟩)).trans
    ((congrArg (pt.comp (B.subtype.codRestrict _ hB)) (e.symm_apply_apply _)).trans
      (val_of_cross_mul pt (hB ⟨a, mem_algebraicClosure_iff.2 h⟩)).symm)⟩

section
variable {n Z : ℕ} {T : Fin n → L} {ev : divisor_section_space_1 T →+* ℂ}
theorem prime_ideal_dimension_comparison (int_109 : PolynomialMatrix_4.ContainsSpecialLinear_1 Z) (ind : Indep (fun j => val ev (T j)) (E 1 Z)) (a : L) (h : WeightedIrreducibilityBounds T a Z) (z : val ev a = 0) : a = 0 :=
  by_contra fun a0 => by
    obtain ⟨F, fixed_subfield, constraint_indicator_product, joint_observable_filtration⟩ := galois_prime_set_estimate (T := T) int_109 {a} (le_trans (by simp) (assemble_block_matrix int_109)) (by simpa using h)
    exact fixed_subfield (ind F constraint_indicator_product (by rw [← place_aeval ev (coordinate_mem_generated T), ← div_mul_cancel₀ (aeval T F) a0]; exact
      (residue_congr_mul ev (mem_field_of_mem_valuation_set (joint_observable_filtration   a (Finset.mem_singleton_self a)).mem_of_automorphic_norm_identity) (mem_field_of_mem_valuation_set h.mem_of_automorphic_norm_identity)).trans (by rw [z, mul_zero])))
theorem addition_formula_derivatives (int_109 : PolynomialMatrix_4.ContainsSpecialLinear_1 Z) (gp : ∀ a, WeightedIrreducibilityBounds T a (E 1 Z) → val ev a = 0 → a = 0) {τ : Type} [Fintype τ] {w : τ → L} {ν : ℕ}
    {f : MvPolynomial τ ℤ} (a : Fintype.card τ ≤ Z) (b : 0 < ν) (c : ν ≤ Z) (d : ∀ i, WeightedIrreducibilityBounds T (ν * w i) Z) (g : IntegralSpecialization_1.ZeroFreePolydisc f Z)
    (z : aeval (fun i => val ev (w i)) f = 0) : aeval w f = 0 := by
  have q : ∀ i, w i ∈ divisor_section_space_1 T := fun i => mem_section_of_nat_mul_mem b (mem_field_of_mem_valuation_set (d i).mem_of_automorphic_norm_identity)
  exact (mul_eq_zero.1 (gp _ (scale_dominates_trace_sum_mul _ τ L T w _ _ ν int_109 a b c d (mem_ideal_span_iff_polynomial_lift int_109 g)) (by
    rw [residue_congr_mul ev (pow_mem (natCast_mem _ _) _) (aeval_mem_of_integral_coeffs _ q f), place_aeval ev q, z, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 b.ne'))
theorem generated_sup_and_bound {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ X) : P.support.card ≤ (X + 1) ^ Fintype.card κ := by
  classical
  exact (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (X + 1)) (fun μ : κ →₀ ℕ => (μ : κ → ℕ))
    (fun μ m => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans
      ((degreeOf_le_totalDegree P i).trans h)))) fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem factorial_multiple_bound (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) {N : ℕ} (is_compatible_lie_extension : 0 < N) (denominator_ne_zero_and_spec : N * X.factorial ≤ E 1 X) (h : is_dependent_over_set X z) :
    WeightedIrreducibilityBounds T ((N * X.factorial : ℕ) * z) (E 1 (E 1 (E 1 X))) := by
  obtain ⟨c, c0, c1, c2⟩ := exists_bounded_integral_multiple_2 T hX h
  obtain ⟨d, hd⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1).mul_left N))
  have := c2.polynomial_expression_bound_map_of_monomials (hX.E 1) c2 d 0 (le_trans (Nat.le_of_dvd (mul_pos is_compatible_lie_extension X.factorial_pos)
    (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 (Dvd.intro_left c hd.symm)))) denominator_ne_zero_and_spec) (Nat.zero_le _)
  rwa [Int.cast_zero, zero_mul, sub_zero, ← mul_assoc, ← Int.cast_mul, mul_comm d, ← hd, Int.cast_natCast] at this
theorem weighted_bounds_of_iterated_estimate (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) {κ : Type} [Fintype κ] (total_degree_X_and_coeff_le_one : Fintype.card κ ≤ X) {ξ : κ → L} {N : ℕ} (is_compatible_lie_extension : 0 < N) (exists_symplectic_action_with_shift : N ≤ X)
    (int : ∀ i, WeightedIrreducibilityBounds T (N * ξ i) X) (gp : ∀ a, WeightedIrreducibilityBounds T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) {j : L →+* ℂ}
    (hj : ∀ a, IsAlgebraic ℚ a → j a = val ev a) {P : MvPolynomial κ ℂ} (hP : ZeroFreePolydisc X P) (z : eval (fun i => val ev (ξ i)) P = 0) :
    eval (fun i => j (ξ i)) P = 0 := by
  have denominator_ne_zero_and_spec : N * X.factorial ≤ E 1 X := map_bilinear_expression hX
  have f1 : X.factorial ≤ E 1 X := map_bilinear_expression hX
  have c1 : Fintype.card κ + (X + 1) ^ Fintype.card κ ≤ E 1 X := map_bilinear_expression hX
  have l1 := le_expansion 1 X
  have c2 : E 1 X + (1 + X) ≤ E 1 (E 1 X) := map_bilinear_expression (hX.E 1)
  have exi_119 := le_expansion 1 (E 1 (E 1 X))
  have cs := generated_sup_and_bound hP.1
  choose y mixed_anticommutator_eq_scaled_delta y2 h_le_4472 using fun μ => exists_algebraic_preimage j (hP.2 μ)
  obtain ⟨f, f2, v⟩ : ∃ f : MvPolynomial (κ ⊕ P.support) ℤ, IntegralSpecialization_1.ZeroFreePolydisc f (E 1 X + (1 + X)) ∧ ∀ φ : L → ℂ, (∀ μ, φ (y μ) = P.coeff μ) →
      aeval (fun i => φ (Sum.elim ξ (fun μ : P.support => y μ.1) i)) f = eval (fun i => φ (ξ i)) P :=
    ⟨∑ μ : P.support, MvPolynomial.X (.inr μ) * rename .inl (monomial μ.1 (1 : ℤ)), monomial_sum_bound (fun μ _ =>
      zero_free_polydisc_mul_1 (zero_free_polydisc_variable _) (zero_free_polydisc_rename_2 _ (zero_free_polydisc_monomial_1 ((le_totalDegree μ.2).trans hP.1)))) (by
        rw [Finset.card_univ, Fintype.card_coe]; exact le_trans (by omega) Nat.lt_two_pow_self.le), fun φ h => by
      rw [eval_eq, map_sum, ← Finset.sum_coe_sort P.support]
      exact Finset.sum_congr rfl fun μ _ => by simp [aeval_rename, aeval_monomial, h, Finsupp.prod]⟩
  have := addition_formula_derivatives (((hX.E 1).E 1).E 1) gp (w := Sum.elim ξ fun μ : P.support => y μ.1) (f := f)
    (by rw [Fintype.card_sum, Fintype.card_coe]; omega) (mul_pos is_compatible_lie_extension X.factorial_pos) (by omega) (Sum.forall.2 ⟨fun i => by
      rw [Nat.cast_mul, mul_right_comm]
      exact (((int i).up 1).mul (hX.E 1) (weighted_irreducibility_of_special_linear (hX.E 1) f1)).up 1, fun μ => factorial_multiple_bound hX is_compatible_lie_extension denominator_ne_zero_and_spec (y2 μ)⟩) (closed_projective_embedding_mono f2 (c2.trans exi_119))
    ((v _ fun μ => (hj _ (h_le_4472 μ)).symm.trans (mixed_anticommutator_eq_scaled_delta μ)).trans z)
  rw [← v j mixed_anticommutator_eq_scaled_delta, ← PolynomialValuations.map_aeval_of_commuting_algebra_maps, this, map_zero]
end

theorem exists_int_eq_coordinate {c : ℤ} (h : |c| ≤ 1) (l : 1 ≤ Y) : is_dependent_over_set Y (c : ℂ) := is_dependent_over_set_mono_1 ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c,
  (Polynomial.natDegree_X_sub_C c).le, fun i => by
    rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, h, -eq_intCast], by simp⟩ l
theorem zero_free_polydisc_rename_1 {τ : Type} {e : σ → τ} (inj : Function.Injective e) {P : MvPolynomial σ ℂ} (h : ZeroFreePolydisc Y P) (l : 1 ≤ Y) : ZeroFreePolydisc Y (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases q : ∃ u, Finsupp.mapDomain e u = m
    · obtain ⟨u, rfl⟩ := q
      rw [coeff_rename_mapDomain e inj]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u hu => (q ⟨u, hu⟩).elim]
      simpa using exists_int_eq_coordinate (c := 0) (by simp) l⟩
variable {D : finite_scale_index.IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {R Z : ℕ}
theorem level_complexity_condition.mono {m c c' : ℕ} (h : level_complexity_condition 𝒞 ζ m c) (l : c ≤ c') : level_complexity_condition 𝒞 ζ m c' := fun p Y Λ y x a c₀ b => (h p Y Λ y x a c₀ b).imp
  fun _ h => ⟨h.1, h.2.1.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) l)), h.2.2⟩
theorem theta_coordinate_injection_bound (h : FiniteReductionBounds 𝒞 ζ R) (l : R ≤ Y) {κ : Type} {s : κ → ℂ} {G : ConvexEquivariantParametrization κ} {pt} (g : BoundedSpecialization s G pt Y Z) {e : Option (Fin (𝒞.r 3)) → κ}
    (inj : Function.Injective e) {x c₀} (hx : x ∈ D.X) (x0 : 𝒞.θ 3 x c₀ ≠ 0) (hs : ∀ o, s (e o) = o.elim ζ (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (𝒞.θ 3) c₀ x)) :
    ∃ p ∈ D.X, 𝒞.θ 3 p c₀ ≠ 0 ∧ ∀ o, G.j (G.ξ (e o)) = o.elim ζ (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (𝒞.θ 3) c₀ p) := by
  classical
  obtain ⟨-, r, z, h⟩ := h
  obtain ⟨𝓟, p1, p2⟩ := h c₀
  have AnalyticPolynomials_1 : 1 ≤ Y := by omega
  obtain ⟨U, u, t0⟩ := (𝒞.base 3 three_pos dvd_rfl).1.model.exists_bounded_eliminant_of_invariant_family x hx
  have t : ∀ c ∈ U, SiegelGeometry.F.exists_intermediate_field_with_indep_generators (𝒞.θ 3) c₀ x c ≠ 0 := fun c m => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 c m) x0
  obtain ⟨p, a, b, d⟩ := (p2 (fun c => G.j (G.ξ (e (some c)))) ⟨U, u, Finset.prod_ne_zero_iff.2 fun c m q => t c m
    ((hs (some c)).symm.trans (by rw [← g.ev, (map_eq_zero G.j).1 q, place_val_zero]))⟩).1 fun P m => (eval_rename (e ∘ some) (fun i => G.j (G.ξ i)) P).symm.trans
      (g.alg _ (zero_free_polydisc_rename_1 (inj.comp (Option.some_injective _)) ⟨(p1 P m).1.trans l, fun μ => is_dependent_over_set_mono_1 ((p1 P m).2 μ) l⟩ AnalyticPolynomials_1) (by
        rw [eval_rename, show s ∘ e ∘ some = _ from _root_.funext fun c => hs (some c)]
        exact (p2 _ ⟨U, u, Finset.prod_ne_zero_iff.2 t⟩).2 ⟨x, hx, x0, rfl⟩ P m))
  refine ⟨p, a, b, Option.forall.2 ⟨?_, fun c => (congrFun d c).symm⟩⟩
  have := g.alg (C ζ - MvPolynomial.X (e none)) ⟨(totalDegree_sub _ _).trans (by simpa using AnalyticPolynomials_1), fun m => by
    rw [coeff_sub, coeff_C, MvPolynomial.X, coeff_monomial]
    split_ifs with a b
    · exact absurd (b.trans a.symm) (by simp)
    · simpa using is_dependent_over_set_mono_1 z l
    · simpa using exists_int_eq_coordinate (c := -1) (by simp) AnalyticPolynomials_1
    · simpa using exists_int_eq_coordinate (c := 0) (by simp) AnalyticPolynomials_1⟩ (by simp [hs])
  rw [map_sub, eval_C, eval_X, sub_eq_zero] at this
  exact this.symm

end PolynomialMethods.analytic_descent_1
