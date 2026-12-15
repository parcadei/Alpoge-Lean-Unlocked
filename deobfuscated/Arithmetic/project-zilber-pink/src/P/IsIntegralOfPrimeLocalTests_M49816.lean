import P.ExistsCommonAlgebraicGermScaling_M80438
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsPolynomialOfUnitDerivative_M11057

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.AnalyticPolynomialMaps_1
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators Matrix MvPolynomial AckermannBounds_1 K
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials)
open K.P (le_expanded_bound_of_level_le exists_rescaled_parameter_bounds)
open scoped Classical
variable {R R' : ℕ} {κ κ' ρ ρ' Φ Φ' : Type}

def Bou_100 (ι : Φ → ρ → κ) (w : κ → ℂ) (p : ρ → ℂ) : Prop := ∀ f k l, w (ι f k) * p l = w (ι f l) * p k
theorem arithmetic_projector_data_mono {α β : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] {a : α} {b : β} (h : ArithmeticProjectorData ℂ R a b) (l : R ≤ R') : ArithmeticProjectorData ℂ R' a b :=
  fun j => (h j).imp fun _ h => ⟨closed_projective_embedding_mono h.1 l, h.2⟩

theorem bound_mono_index {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem projector_data_apply {α : Type} [WeightedAutomorphyFactor ℂ α] [Fintype κ] {a : α} {w : κ → ℂ} (h : ArithmeticProjectorData ℂ R a w) (i : κ) : ArithmeticProjectorData ℂ R a (w i) := fun _ => h (i, ())
theorem arithmetic_projector_pair {α : Type} [WeightedAutomorphyFactor ℂ α] [Fintype κ] {a : α} {u v : κ → ℂ} (h : ∀ i, ArithmeticProjectorData ℂ R a (u i)) (h' : ∀ i, ArithmeticProjectorData ℂ R a (v i)) :
    ArithmeticProjectorData ℂ R a fun i => (u i, v i) := by
  rintro ⟨i, _ | _⟩
  exacts [h i (), h' i ()]

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem valuation_specialization [Fintype κ] [Fintype κ'] {F : ℕ → ℕ} (r1 : parametrization_local_valuation_hypothesis F) (b : ContainsSpecialLinear_1 R) (l : A 1 R ≤ R') {n k : ℕ} (n1 : Fintype.card κ ≤ R)
    (power_growth_estimate_of_le_pow : Fintype.card κ' ≤ R) (polynomial_bound_by_sixth_power : n ≤ R) (eight_mul_sq_le_add_three_cube : k ≤ R) {P : MvPolynomial κ ℂ} {P' : MvPolynomial κ' ℂ} (p : ZeroFreePolydisc R P) (p' : ZeroFreePolydisc R P')
    {w : κ → ℂ} {w' : κ' → ℂ} {δ c : ℂ} (h : ArithmeticProjectorData ℂ R' w w') (h' : ArithmeticProjectorData ℂ R' w δ) (i : κ) (j : κ') (z : eval w' P' * w i ^ (k * (n + 1)) ≠ 0)
    (e : c * (eval w' P' * w i ^ (k * (n + 1))) = δ * eval w P * w' j) : ArithmeticProjectorData ℂ (F R') w c := by
  have : ScaleDominates (det_102 b) (Fintype.card κ) 0 := ⟨n1⟩
  have : ScaleDominates (det_102 b) (Fintype.card κ') 0 := ⟨power_growth_estimate_of_le_pow⟩
  have : ScaleDominates (det_102 b) n 0 := ⟨polynomial_bound_by_sixth_power⟩
  have : ScaleDominates (det_102 b) k 0 := ⟨eight_mul_sq_le_add_three_cube⟩
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 b) p
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 b) p'
  have q : GeneratedDegreeBound ℂ ((det_102 b).arithmetic_function_family_of_intertwining 50) fun a : ((κ → ℂ) × (κ' → ℂ) × ℂ) × ℂ => a.2 * (eval a.1.2.1 P' * a.1.1 i ^ (k * (n + 1))) -
      a.1.2.2 * eval a.1.1 P * a.1.2.1 j := exi_101 (det_102 b) 50
  exact r1 _ ((κ' → ℂ) × ℂ) _ (le_trans b ((le_expanded_bound_of_level_le 1 R).trans l)) ((bound_of_contains_special_linear b _).trans l) ((bound_of_contains_special_linear b _).trans l) w (w', δ) c (Sum.rec h h')
    (projector_data_of_specialized_root (K.P.mono q ((special_linear_bound_aux b 50).trans l)) (sub_eq_zero.2 e) ⟨c + 1, by simpa only [← e, add_mul, one_mul, add_sub_cancel_left] using z⟩)

section
variable [Fintype κ] [Fintype κ'] [Fintype ρ] [Fintype ρ'] {G : (ρ → ℂ) × (ρ' → ℂ) → Prop} {Y : (κ' → ℂ) → Prop} {ι' : Φ' → ρ' → κ'}
  {l : κ'} {w' : κ' → ℂ} (b : ContainsSpecialLinear_1 R) (power_growth_estimate_of_le_pow : Fintype.card κ' ≤ R) (polynomial_bound_by_sixth_power : Fintype.card ρ ≤ R) (eight_mul_sq_le_add_three_cube : Fintype.card ρ' ≤ R) (g : bounded_automorphy_condition R G) (y : bounded_automorphy_condition R Y)
include b power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube g y

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem addition_formula_derivatives (n1 : Fintype.card κ ≤ R) {ι : Φ → ρ → κ} {w : κ → ℂ} (h : Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ Bou_100 ι w p.1 ∧ Bou_100 ι' w' p.2)
    (c : {w' | Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ Bou_100 ι w p.1 ∧ Bou_100 ι' w' p.2}.Countable) : ArithmeticProjectorData ℂ (A 3 R) w w' := by
  have : ScaleDominates (det_102 b) (Fintype.card κ) 0 := ⟨n1⟩
  have : ScaleDominates (det_102 b) (Fintype.card κ') 0 := ⟨power_growth_estimate_of_le_pow⟩
  have : ScaleDominates (det_102 b) (Fintype.card ρ) 0 := ⟨polynomial_bound_by_sixth_power⟩
  have : ScaleDominates (det_102 b) (Fintype.card ρ') 0 := ⟨eight_mul_sq_le_add_three_cube⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 b) g).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 b) y).comp
  have d : bounded_automorphy_condition (A 1 R) fun q : (κ → ℂ) × (κ' → ℂ) => Y q.2 ∧ q.2 l = 1 ∧ ∃ p, G p ∧ Bou_100 ι q.1 p.1 ∧ Bou_100 ι' q.2 p.2 := by
    unfold Bou_100
    exact bounded_relation_estimate b
  exact ((box_parametrization_principle.polynomial_methods_valuation_extension_principle _ _ (A 1 R) (le_trans b (le_expanded_bound_of_level_le 1 R)) (bound_of_contains_special_linear b _) (bound_of_contains_special_linear b _) _ d () w w' h).2 c).1

theorem algebraic_of_unique_normalization {θ : ρ' → ℂ} (symmetric_shear_conjugation : ∃ p, G (p, θ)) (g1 : ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • θ) (h : Y w' ∧ w' l = 1 ∧ Bou_100 ι' w' θ)
    (u : ∀ w (s : ℂ), s ≠ 0 → Y w → w l = 1 → Bou_100 ι' w (s • θ) → w = w') : dependent_automorphy_entries ℂ (A 4 R) w' := by
  have : ScaleDominates (det_102 b) (Fintype.card κ') 0 := ⟨power_growth_estimate_of_le_pow⟩
  obtain ⟨p, symmetric_shear_conjugation⟩ := symmetric_shear_conjugation
  refine box_parametrization_principle.weighted_vanishing_transfer.1 (Empty → ℂ) _ (A 3 R) (le_trans b (le_expanded_bound_of_level_le 3 R)) ((bound_of_contains_special_linear b _).trans (bound_mono_index (by omega) R))
    ((bound_of_contains_special_linear b _).trans (bound_mono_index (by omega) R)) 0 w' (fun j => j.1.elim) (addition_formula_derivatives b power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube g y (ι' := ι') (l := l) (Φ := Empty)
      (ι := fun f _ => f) (by simp) ⟨h.1, h.2.1, _, symmetric_shear_conjugation, fun f => f.elim, h.2.2⟩ ((Set.countable_singleton w').mono ?_))
  rintro w ⟨a, a', p, k, -, r⟩
  obtain ⟨s, s0, e⟩ := g1 p k
  exact u w s s0 a a' (e ▸ r)
end

section
variable {T : CompatibleLevelOperators} {m m' : T.PadicComplexRealization} {f : T.R}
theorem integer_exponent_data_mono (h : integer_exponent_data m R) (l : R ≤ R') : integer_exponent_data m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, P.expression_bound_condition_mono h.2.2.2.2.2 l⟩
theorem period_bound_mono (h : entrywise_finite_place_sum m R) (l : R ≤ R') : entrywise_finite_place_sum m R' := ⟨integer_exponent_data_mono h.1 l, fun I => (h.2 I).imp fun _ k => ⟨closed_projective_embedding_mono k.1 l, k.2⟩⟩
theorem lowering_condition_mono (h : lowering_eq_inv_smul_raising m R f) (l : R ≤ R') : lowering_eq_inv_smul_raising m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨closed_projective_embedding_mono k.1 l, k.2⟩, h.2.2.2⟩
theorem eval_inv_action (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.eval_smul_transform g⁻¹ f, inv_smul_smul]
theorem mixed_coordinate_smul (m : T.PadicComplexRealization) (t : ℂˣ) (x : T.X) (i : m.κ) : smul_mixed_monomial_inl m (t • x) i = t * smul_mixed_monomial_inl m x i := (m.map_zeta_ratio_inv_action i t x).trans (by rw [pow_one, smul_mixed_monomial_inl])
theorem res_100 (m : T.PadicComplexRealization) (x : T.X) : ∃ I, smul_mixed_monomial_inl m x (I 0) ≠ 0 ∧ T.ev x (m.J I) ≠ 0 :=
  (m.scalar_eq_zero_of_tangent_relation x).imp fun _ h => mul_ne_zero_iff.1 ((map_mul (T.ev x) _ _).symm.trans_ne h.1)
theorem isi_100 {x : T.X} {l : m.κ} (h : smul_mixed_monomial_inl m x l ≠ 0) : smul_mixed_monomial_inl m ((Units.mk0 _ h)⁻¹ • x) = fun i => smul_mixed_monomial_inl m x i / smul_mixed_monomial_inl m x l :=
  funext fun i => by rw [mixed_coordinate_smul, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
theorem normalized_monomial_smul {x : T.X} {l : m.κ} (t : ℂˣ) (h : smul_mixed_monomial_inl m x l = 1) : smul_mixed_monomial_inl m x = fun i => smul_mixed_monomial_inl m (t • x) i / smul_mixed_monomial_inl m (t • x) l :=
  funext fun i => by rw [mixed_coordinate_smul, mixed_coordinate_smul, h, mul_div_mul_left _ _ t.ne_zero, div_one]
theorem eval_specialization_eq_eval_1 (h : GermExpressionBound m R f) : ∃ P : MvPolynomial m.κ ℂ, ZeroFreePolydisc R P ∧ ∀ x, T.ev x f = eval (smul_mixed_monomial_inl m x) P := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨map (algebraMap Alg_100 ℂ) P, ⟨le_trans (Finset.sup_mono (support_map_subset _ P)) p.1, fun μ => ?_⟩, fun x => ?_⟩
  · rw [coeff_map]; exact K.P.dependent_map _ (p.2 μ)
  · rw [eval_map, ← aeval_def]; exact comp_aeval_apply _ _ P
theorem mem_of_iterate_smul_relation {x x' : T.X} (h : smul_mixed_monomial_inl m x' = smul_mixed_monomial_inl m x) : ∃ γ : T.G, x' = γ • x :=
  (m.sep m.Γ m.op.1 le_rfl x x' fun f k => Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x') (T.ev x))
    (by rintro _ ⟨i, rfl⟩; exact congrFun h i) ((m.full f).1 k)).imp fun _ h => h.2

theorem exists_bounded_monomial_representation {θ : T.X → ρ → ℂ} {a : ℕ} (e : m.κ ≃ (Fin (a + 1) → ρ)) (h : ∀ x, ∃ s : ℂ, ∀ i, smul_mixed_monomial_inl m x i = s * ∏ j, θ x (e i j)) :
    ∃ ι : (Fin a → ρ) → ρ → m.κ, (∀ x, Bou_100 ι (smul_mixed_monomial_inl m x) (θ x)) ∧
      ∀ x x' (s : ℂ), s ≠ 0 → Bou_100 ι (smul_mixed_monomial_inl m x) (s • θ x') → ∃ t : ℂˣ, smul_mixed_monomial_inl m (t • x) = smul_mixed_monomial_inl m x' := by
  choose s h using h
  refine ⟨fun f k => e.symm (Fin.cons k f), fun x f k l => ?_, fun x x' c c0 r => ?_⟩
  · simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  obtain ⟨I, i0, -⟩ := res_100 m x
  obtain ⟨I', ist_101, -⟩ := res_100 m x'
  simp only [h x, Fin.prod_univ_succ, mul_ne_zero_iff] at i0
  obtain ⟨s0, t0, p0⟩ := i0
  have k : ∀ k, θ x' k = θ x' (e (I 0) 0) / θ x (e (I 0) 0) * θ x k := fun k => by
    have := r (fun j => e (I 0) j.succ) k (e (I 0) 0)
    simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at this
    rw [div_mul_eq_mul_div, eq_div_iff t0]
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero s0 p0) c0) (by linear_combination -this)
  generalize θ x' (e (I 0) 0) / θ x (e (I 0) 0) = μ at k
  have q : ∀ i, smul_mixed_monomial_inl m x' i = s x' * μ ^ (a + 1) / s x * smul_mixed_monomial_inl m x i := fun i => by
    simp only [h, k, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  exact ⟨.mk0 _ (left_ne_zero_of_mul (q _ ▸ ist_101)), funext fun i => (mixed_coordinate_smul ..).trans (q i).symm⟩

variable {F : ℕ → ℕ} (g : GradedFractionGenerators F)
include g
theorem estimate_of_bounded_index (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (bound_mono_index h x).trans (g.le x)
theorem projection_sum_smul_eq_self (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ mem_succ_of_bounded_iteration F R := Function.monotone_iterate_of_id_le (estimate_of_bounded_index g 0) h R

theorem eval_weighted_homogeneous_scale (r1 : parametrization_local_valuation_hypothesis F) (de : coordinate_ratio_analyticity_and_matrix_ode F) (can : T.measure_compatibility) (h : entrywise_finite_place_sum m R) (h' : entrywise_finite_place_sum m' R) {ξ : T.X} (ge : GeneralPosition_1 ξ) (γ : T.G)
    (definable_coordinate_bounds : ∀ l, smul_mixed_monomial_inl m' (γ • ξ) l ≠ 0 → ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) fun i => smul_mixed_monomial_inl m' (γ • ξ) i / smul_mixed_monomial_inl m' (γ • ξ) l) (j : m'.κ) :
    ArithmeticProjectorData ℂ (F (F (F R))) (smul_mixed_monomial_inl m ξ) (smul_mixed_monomial_inl m' (γ • ξ) j) := by
  have b := h.1.1
  obtain ⟨I, i0, eventually_eq_of_equal_invariants⟩ := res_100 m ξ
  obtain ⟨I', ist_101, derivation_coordinate_eq_sum⟩ := res_100 m' (γ • ξ)
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f :=
    ⟨IsFractionRing.lift (g := (T.ev ξ : T.R →+* ℂ)) ge, IsFractionRing.lift_algebraMap _⟩
  have matrix_lattice_of_coprime_level : ∀ f, T.ext (T.ρ γ⁻¹).toRingEquiv (T.ι f) = T.ι (T.ρ γ⁻¹ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
  choose t ht using fun b : Fin T.n => (T.mem_range_iff_exists_quotient _).2 ⟨1, _, _, m.map_zeta_ratio_inv_action (I b.succ), m.map_zeta_ratio_inv_action (I 0), rfl⟩
  choose t' ht' using fun b : Fin T.n => (T.mem_range_iff_exists_quotient _).2 ⟨1, _, _, m'.map_zeta_ratio_inv_action (I' b.succ), m'.map_zeta_ratio_inv_action (I' 0), rfl⟩
  choose u hu using fun b : Fin T.n => show T.ι (T.ρ γ⁻¹ _) / T.ι (T.ρ γ⁻¹ _) ∈ T.φ.range from
    (T.mem_range_iff_exists_quotient _).2 ⟨1, _, _, (can γ⁻¹).2.1 _ _ (m'.map_zeta_ratio_inv_action (I' b.succ)), (can γ⁻¹).2.1 _ _ (m'.map_zeta_ratio_inv_action (I' 0)), rfl⟩
  have e1 : T.ev ξ (m.J I) = smul_mixed_monomial_inl m ξ (I 0) ^ (T.k * (T.n + 1)) * e (T.compact_chart_density_gluing t) := by
    rw [← he, m.jac I t ht, map_mul, map_pow, he, smul_mixed_monomial_inl]
  have e2 : T.ev (γ • ξ) (m'.J I') = smul_mixed_monomial_inl m' (γ • ξ) (I' 0) ^ (T.k * (T.n + 1)) * e (T.compact_chart_density_gluing u) := by
    rw [← eval_inv_action, ← he, ← matrix_lattice_of_coprime_level, m'.jac I' t' ht', (can γ⁻¹).2.2 t' u fun b => by rw [hu, ht', map_div₀, matrix_lattice_of_coprime_level, matrix_lattice_of_coprime_level], map_mul, map_pow, matrix_lattice_of_coprime_level,
      map_mul, map_pow, he, eval_inv_action, smul_mixed_monomial_inl]
  obtain ⟨P, p1, p2⟩ := eval_specialization_eq_eval_1 (h.2 I)
  obtain ⟨P', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := eval_specialization_eq_eval_1 (h'.2 I')
  have spe_100 := (definable_formula_exists_arrays _).symm.trans (IntegralValuations.P.transpose_mul_symplectic_form I' (Units.mk0 _ ist_101)⁻¹ (γ • ξ))
  rw [isi_100 ist_101, Units.val_inv_eq_inv_val, Units.val_mk0] at spe_100
  have l1 : R ≤ F R := estimate_of_bounded_index g 0 R
  have exists_square_decomposition_of_quartic : F R ≤ F (F R) := estimate_of_bounded_index g 0 _
  have d := de T m (F R) (integer_exponent_data_mono h.1 l1) ξ e t u ge he (arithmetic_projector_pair
    (fun b' => arithmetic_projector_data_mono (projector_data_of_eval_ratio b h.1.2.1 (zero_free_polydisc_variable (exists_rescaled_parameter_bounds b) (I b'.succ)) (zero_free_polydisc_variable (exists_rescaled_parameter_bounds b) (I 0))
      (by rwa [eval_X]) (by rw [eval_X, eval_X, ht, map_div₀, he, he]; exact div_mul_cancel₀ _ i0)) (estimate_of_bounded_index g 1 R))
    fun b' => by rw [hu, map_div₀, he, he, eval_inv_action, eval_inv_action]; exact projector_data_apply (arithmetic_projector_data_mono (definable_coordinate_bounds _ ist_101) l1) (I' b'.succ))
  have v0 : e (T.compact_chart_density_gluing t) ≠ 0 := right_ne_zero_of_mul (e1 ▸ eventually_eq_of_equal_invariants)
  refine valuation_specialization r1 b ((estimate_of_bounded_index g 1 R).trans exists_square_decomposition_of_quartic) h.1.2.1 h'.1.2.1 h.1.2.2.2.1 h.1.2.2.2.2.1 p1 bracket_quadratic_form_le (arithmetic_projector_data_mono (definable_coordinate_bounds _ ist_101) (l1.trans exists_square_decomposition_of_quartic)) d (I 0) j
    (mul_ne_zero (spe_100.trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero ist_101)) derivation_coordinate_eq_sum)) (pow_ne_zero _ i0)) ?_
  simp only [spe_100, ← p2, e1, e2, map_div₀, pow_succ _ (T.k * _), inv_pow]
  field_simp
end

section
variable {D D' D'' : IsHypersurfacePresentation} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D''.n) (Fin D'.n) ℚ}
theorem action_iff_mul_action (y : complex_coordinate_condition D.n ℝ) : trdeg_of_independent_coordinate_polynomials (β * α) y = trdeg_of_independent_coordinate_polynomials β (trdeg_of_independent_coordinate_polynomials α y) := by
  rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem trace_one_ne_zero_of_finite_extension (y : complex_coordinate_condition D.n ℝ) : trdeg_of_independent_coordinate_polynomials (D' := D) 1 y = y := by simp [trdeg_of_independent_coordinate_polynomials]
theorem homogenize_mul_2 (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun x => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y k => Set.mem_of_eq_of_mem (action_iff_mul_action y) (h'.2 _ (h.2 y k))⟩
theorem exists_map_of_cone_preserving (h : D.Hom D' α) : ThetaOrbitSeparation D D' α 0 := by
  refine ⟨h.1, ⟨by ext i j; simp [ad, Matrix.mul_apply], le_bot_iff.1 (Submodule.span_le.2 ?_)⟩, fun y k => Set.mem_of_eq_of_mem (add_zero _) (h.2 y k)⟩
  rintro _ ⟨x, -, y, h, rfl⟩
  have k : ∀ x, ∀ z ∈ (⊥ : RootCorootAxioms D'.n), ad D'.L ℚ x *ᵥ z ∈ (⊥ : RootCorootAxioms D'.n) := fun x z u => by
    rw [(Submodule.mem_bot ℚ).1 u, mulVec_zero]; exact zero_mem _
  exact k x y ((show D'.subobject_of_weighted_submodule 0 ≤ ⊥ from sInf_le ⟨fun x _ => k x, zero_mem _⟩) h)
theorem exists_theta_mem_mul_with_smul_identity {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) {d : ℕ} (h : WeightedPullbackData D D' d α) {y : complex_coordinate_condition D'.n ℝ} (k : y ∈ D'.X) : ∃ x, trdeg_of_independent_coordinate_polynomials α (o.pr x) = y := by
  obtain ⟨-, -, β, evr_100, -, blm_100, -⟩ := h
  obtain ⟨x, e⟩ := o.im.1.ge (evr_100.2 y k)
  exact ⟨x, by rw [e]; exact (action_iff_mul_action y).symm.trans (blm_100 ▸ trace_one_ne_zero_of_finite_extension y)⟩
theorem projection_smul_1 {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
end

abbrev padic_field_derivation : IsHypersurfacePresentation := ⟨0, ⟨0, (·.elim0), (·.elim0)⟩, 0, Subsingleton.elim _ _, (congrArg PosDef (Matrix.ext (·.elim0))).mp PosDef.one⟩
theorem height_growth_of_special_linear (b : ContainsSpecialLinear_1 R) : HeightGrowthBounds padic_field_derivation R := ⟨b, ⟨Nat.zero_le _, (·.elim0)⟩, (·.1.elim0)⟩

variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance}
theorem field_range_le_of_ratios_generate (N : ExplicitInequalities_1 F S) {D : IsHypersurfacePresentation} {M : ℕ} {y : complex_coordinate_condition D.n ℝ} (s : HeightGrowthBounds D R) (l : Ari_100 M R) (c : D.complex_matrix_function_condition y) (a : dependent_automorphy_entries ℝ R y) :
    ∃ G : (Fin ((S.C padic_field_derivation).r M) → ℂ) × (Fin ((S.C D).r M) → ℂ) → Prop, bounded_automorphy_condition (F R) G ∧ (∃ p, G (p, (S.C D).θ M y)) ∧
      ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • (S.C D).θ M y := by
  have e : ∀ u : complex_coordinate_condition padic_field_derivation.n ℝ, exists_positive_trace_ratio (0 : Matrix (Fin D.n) (Fin padic_field_derivation.n) ℚ) *ᵥ u + y = y := fun u => by simp [exists_positive_trace_ratio]
  refine ⟨_, N.transfer_invariant_valuation_predicate padic_field_derivation D 0 y M M R (height_growth_of_special_linear s.1) s l l (fun _ j => j.elim0) a ⟨fun _ => Matrix.ext fun _ j => j.elim0,
    ⟨Matrix.ext fun _ j => j.elim0, c.2⟩, fun u _ => Set.mem_of_eq_of_mem (e u) c.1⟩,
    ⟨_, _, mem_connectedComponentIn padic_field_derivation.mem, 1, 1, one_ne_zero, one_ne_zero, by simp only [e, one_smul]; rfl⟩, ?_⟩
  rintro _ ⟨u, -, -, s, -, s0, rfl⟩
  exact ⟨s, s0, by simp only [e]⟩

theorem integral_polynomial_of_iteration (g : GradedFractionGenerators F) (N : ExplicitInequalities_1 F S) : theta_ratio_dependence (mem_succ_of_bounded_iteration F) S := fun D M R y s l c a i j => by
  have b : ContainsSpecialLinear_1 (F R) := le_trans s.1 (estimate_of_bounded_index g 0 R)
  obtain z | z := eq_or_ne ((S.C D).θ M y j) 0
  · rw [z, div_zero]; exact zero_is_dependent ((exists_rescaled_parameter_bounds b).trans (projection_sum_smul_eq_self g 1))
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := field_range_le_of_ratios_generate N s l c a
  have n := (Fintype.card_fin _).trans_le (N.nm D M R s l).r
  refine is_dependent_over_set_mono_1 (algebraic_of_unique_normalization b n ((Fintype.card_fin _).trans_le (N.nm padic_field_derivation M R (height_growth_of_special_linear s.1) l).r) n g1 (Y := fun _ => True) (fun _ _ _ _ _ => id)
    (ι' := fun (_ : Unit) k => k) (l := j) (w' := fun i => (S.C D).θ M y i / (S.C D).θ M y j) g2 lift_compatibility_of_intertwining
    ⟨trivial, div_self z, fun _ k l => by ring⟩ (fun w t t0 _ tez_100 r => funext fun k => ?_) (i, ())) ((estimate_of_bounded_index g 4 _).trans (projection_sum_smul_eq_self g 2))
  have := r () k j
  simp only [tez_100, Pi.smul_apply, smul_eq_mul] at this
  exact eq_div_of_mul_eq z (mul_left_cancel₀ t0 (by linear_combination this))

theorem galois_compatibility_of_surjective_hom (g : GradedFractionGenerators F) (N : ExplicitInequalities_1 F S) (r1 : parametrization_local_valuation_hypothesis F) (no : subst_hom_valuation_extension F) (en : local_field_valuation_condition_2 F) (de : coordinate_ratio_analyticity_and_matrix_ode F) : differential_integrality_condition_3 (mem_succ_of_bounded_iteration F) S := by
  intro R T D D' o α M m h
  obtain ⟨-, s', lv, ms, d, hk⟩ := h.sz
  obtain ⟨a, e, v, -⟩ := h.is.exists_veronese_factorization
  obtain ⟨ι, v1, v2⟩ := exists_bounded_monomial_representation (θ := fun x => (S.C D').θ M (trdeg_of_independent_coordinate_polynomials α (o.pr x))) e v
  have l1 : R ≤ F R := estimate_of_bounded_index g 0 R
  have b : ContainsSpecialLinear_1 (F R) := le_trans s'.1 l1
  have n := (Fintype.card_fin _).trans_le (N.nm D' M R s' lv).r
  refine ⟨fun D'' β M' m' γ η h' sq eq j => ?_, fun y c al => ?_⟩
  · obtain ⟨-, s'', polynomial_model_element, ms', d', hk'⟩ := h'.sz
    obtain ⟨a', e', v', -⟩ := h'.is.exists_veronese_factorization
    obtain ⟨ι', tez_100, twm_100⟩ := exists_bounded_monomial_representation (θ := fun x => (S.C D'').θ M' (trdeg_of_independent_coordinate_polynomials β (o.pr x))) e' v'
    obtain ⟨ξ, ge⟩ := (no T m R ms.1).2.1
    have ho : D'.Hom D'' η := by
      obtain ⟨-, -, α', evr_100, -, blm_100, -⟩ := hk
      obtain ⟨_, -, k, -⟩ := (o.inj.2 _).1 ⟨γ, rfl⟩
      have := homogenize_mul_2 evr_100 (eq ▸ homogenize_mul_2 k hk'.2.1)
      rwa [Matrix.mul_assoc, blm_100, Matrix.mul_one] at this
    have mv : ∀ x, exists_positive_trace_ratio η *ᵥ trdeg_of_independent_coordinate_polynomials α (o.pr x) + 0 = trdeg_of_independent_coordinate_polynomials β (o.pr (γ • x)) := fun x => by
      rw [add_zero, o.eqv, ← action_iff_mul_action, ← eq, action_iff_mul_action]; rfl
    have : Countable T.G := o.inj.1.countable (β := Fin D.n → Fin D.n → ℚ)
    have exists_square_decomposition_of_quartic : ∀ j, R ≤ F^[j] R := fun j => Function.id_le_iterate_of_id_le (estimate_of_bounded_index g 0) j R
    refine lowering_condition_mono ((en T m (F^[5] R) (integer_exponent_data_mono ms.1 (exists_square_decomposition_of_quartic 5)) _).1 ξ ge ?_) (projection_sum_smul_eq_self g 6)
    rw [eval_inv_action]
    refine eval_weighted_homogeneous_scale g r1 de o.can.1 (period_bound_mono ms (exists_square_decomposition_of_quartic 2)) (period_bound_mono ms' (exists_square_decomposition_of_quartic 2)) ge γ (fun l analytic_at_of_local_condition => arithmetic_projector_data_mono
      (addition_formula_derivatives b (ms'.1.2.1.trans l1) n ((Fintype.card_fin _).trans_le (N.nm D'' M' R s'' polynomial_model_element).r)
        (N.transfer_invariant_valuation_predicate D' D'' η 0 M M' R s' s'' lv polynomial_model_element sq (fun _ => zero_is_dependent (exists_rescaled_parameter_bounds s'.1)) (exists_map_of_cone_preserving ho)) (integer_exponent_data_mono ms'.1 l1).2.2.2.2.2 (ι' := ι') (l := l)
        (ms.1.2.1.trans l1) (ι := ι) ⟨⟨_, isi_100 analytic_at_of_local_condition⟩, div_self analytic_at_of_local_condition, _, ⟨_, hk.2.1.2 _ (o.im.1.le ⟨ξ, rfl⟩), 1, 1, one_ne_zero, one_ne_zero, rfl⟩,
          ?_, ?_⟩ ((Set.countable_range fun (δ : T.G) i => smul_mixed_monomial_inl m' (γ • δ • ξ) i / smul_mixed_monomial_inl m' (γ • δ • ξ) l).mono ?_)) (estimate_of_bounded_index g 3 _)) j
    · simp only [one_smul]
      exact v1 ξ
    · have := tez_100 ((Units.mk0 _ analytic_at_of_local_condition)⁻¹ • γ • ξ)
      rw [isi_100 analytic_at_of_local_condition, projection_smul_1, ← mv] at this
      simp only [one_smul]
      exact this
    · rintro _ ⟨⟨x', rfl⟩, x1, _, ⟨y, hy, s, s', s0, s1, rfl⟩, k, k'⟩
      obtain ⟨x, rfl⟩ := exists_theta_mem_mul_with_smul_identity o hk hy
      simp only [mv] at k'
      obtain ⟨t, ht⟩ := v2 ξ x s s0 k
      obtain ⟨t', ht'⟩ := twm_100 x' _ s' s1 k'
      obtain ⟨δ, rfl⟩ := mem_of_iterate_smul_relation ht.symm
      refine ⟨δ, ((normalized_monomial_smul t' x1).trans (funext fun i => ?_)).symm⟩
      rw [ht', T.adjoint_commutator_estimate, T.adjoint_commutator_estimate, mixed_coordinate_smul, mixed_coordinate_smul, mul_div_mul_left _ _ t.ne_zero]
  · obtain ⟨x, rfl⟩ := exists_theta_mem_mul_with_smul_identity o hk c.1
    obtain ⟨I, i0, -⟩ := res_100 m x
    obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := field_range_le_of_ratios_generate N s' lv c al
    refine ⟨(Units.mk0 _ i0)⁻¹ • x, by rw [projection_smul_1], fun j => is_dependent_over_set_mono_1 (algebraic_of_unique_normalization b (ms.1.2.1.trans l1)
      ((Fintype.card_fin _).trans_le (N.nm padic_field_derivation M R (height_growth_of_special_linear s'.1) lv).r) n g1 (integer_exponent_data_mono ms.1 l1).2.2.2.2.2 (ι' := ι) (l := I 0) g2 lift_compatibility_of_intertwining
      ⟨⟨_, rfl⟩, (congrFun (isi_100 i0) _).trans (div_self i0), by simpa only [projection_smul_1] using v1 ((Units.mk0 _ i0)⁻¹ • x)⟩ ?_ j)
      ((estimate_of_bounded_index g 4 _).trans (projection_sum_smul_eq_self g 2))⟩
    rintro _ s s0 ⟨x', rfl⟩ x1 k
    obtain ⟨t, ht⟩ := v2 x' x s s0 k
    rw [isi_100 i0, normalized_monomial_smul t x1, ht]

end PolynomialMethods.M.AnalyticPolynomialMaps_1
