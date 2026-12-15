import P.HomogeneousSystemOfIntegralExtension_M25250
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.DominatesAckermann
open MvPolynomial IntermediateField E291425 Matrix AlgebraicCoordinates_1.admissible_local_sections AlgebraicCoordinates_1.W
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators trdeg_of_independent_coordinate_polynomials eval_eq_zero_of_mapped_theta_vanishing)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition polynomial_system_over_subfield Lift TorusCoordinateRealization polynomial_descent_of_iterate continuous_differential_condition)
noncomputable section
variable {κ Ω W L σ : Type} [Field κ] [Field Ω] [Field W] [Field L] [Algebra κ Ω] [Algebra κ W] [Algebra κ L]

theorem homogeneous_triple_comparison [IsAlgClosed κ] [CharZero κ] [Algebra Ω W] [IsScalarTower κ Ω W] {f : DifferentialLieComparison κ 2} {l m : ℕ} {ι : Fin 3 → GeneratedDegreeBound Ω 1}
    (hm : ∀ i, (ι i).IsHomogeneous m) (m0 : 0 < m) {w : Fin 2 → W} (hw : AlgebraicIndependent Ω w) {Ψ : W →ₐ[κ] W}
    (hx : Ψ ∘ field_range_le_of_ratios_generate ι w = (f.pow l).cont_diff_at_complex_linear_apply (field_range_le_of_ratios_generate ι w)) {ψ : DifferentialLieComparison κ 1} {c : W} (hψ : ψ.cont_diff_at_complex_linear_apply w = c • Ψ ∘ w) (analytic_at_of_local_condition : 0 < l) (d2 : 2 ≤ ψ.d)
    (base : ∀ y : Fin 3 → κ, Base (field_range_le_of_ratios_generate ι w) (w 0 / w 1) ((f.pow l).cont_diff_at_complex_linear_apply y) → Base (field_range_le_of_ratios_generate ι w) (w 0 / w 1) y) :
    ∃ R, InvariantPolynomialCorrespondence f l ψ R ∧ (∀ s : Fin 2 → Ω, IsSymplecticLatticeComparison R (field_range_le_of_ratios_generate ι s) s) ∧ ∀ y : Fin 3 → κ, (∀ s, IsSymplecticLatticeComparison R y s) → Base (field_range_le_of_ratios_generate ι w) (w 0 / w 1) y := by
  obtain ⟨R, r1, r2⟩ := exists_finite_bihomogeneous_relations (κ := κ) (field_range_le_of_ratios_generate ι w) w
  have tez_100 := hw.ne_zero 1
  have sp : ∀ P : MvPolynomial polynomial_jacobian_condition_1 κ, aeval (Sum.elim (field_range_le_of_ratios_generate ι w) w) P = 0 → ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra κ L]
      [IsScalarTower κ Ω L] (s : Fin 2 → L), aeval (Sum.elim (field_range_le_of_ratios_generate ι s) s) P = 0 := fun P h => by
    have e : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra κ L] [IsScalarTower κ Ω L] (s : Fin 2 → L),
        aeval s (aeval (Sum.elim ι X) P : GeneratedDegreeBound Ω 1) = aeval (Sum.elim (field_range_le_of_ratios_generate ι s) s) P := fun L _ _ _ _ s =>
      (comp_aeval_apply _ ((aeval s : GeneratedDegreeBound Ω 1 →ₐ[Ω] L).restrictScalars κ) P).trans (congrArg (aeval · P)
        (_root_.funext fun o => by cases o; exacts [rfl, aeval_X _ _]))
    intro L _ _ _ _ s
    rw [← e, hw.eq_zero_of_aeval_eq_zero _ ((e W w).trans h), map_zero]
  have al : ∀ (P : MvPolynomial polynomial_jacobian_condition_1 κ) (y : Fin 3 → κ), (∀ s : Fin 2 → κ, aeval (Sum.elim y s) P = 0) ↔
      aeval (Sum.elim (fun i => algebraMap κ W (y i)) w) P = 0 := fun P y => by
    have e : ∀ (L : Type) [Field L] [Algebra κ L] (s : Fin 2 → L), aeval s (aeval (Sum.elim (fun i => C (y i)) X) P :
        MvPolynomial (Fin 2) κ) = aeval (Sum.elim (fun i => algebraMap κ L (y i)) s) P := fun L _ _ s =>
      (comp_aeval_apply _ _ P).trans (congrArg (aeval · P) (_root_.funext fun o => by cases o; exacts [aeval_C _ _, aeval_X _ _]))
    refine ⟨fun h => ?_, fun h s => (e κ s).symm.trans ?_⟩
    · rw [← e, frobenius_lift_approximation (RingHom.id κ) fun s => (e κ s).trans (h s), map_zero]
    · rw [(hw.restrictScalars (algebraMap κ Ω).injective).eq_zero_of_aeval_eq_zero _ ((e W w).trans h), map_zero]
  have evr_100 : ∀ y : Fin 3 → κ, (∀ s, IsSymplecticLatticeComparison R y s) → Base (field_range_le_of_ratios_generate ι w) (w 0 / w 1) y := fun y h P hP => by
    obtain ⟨P', p⟩ := exists_common_denominator (Ω := κ) (σ := polynomial_jacobian_condition_1) (fun o : Option (Fin 3) => o.elim (X (.inr 0)) fun i => X (.inl i))
      (fun o => o.elim (X (.inr 1)) fun _ => 1) P
    have p' : ∀ (y : Fin 3 → W) (b : W), b ≠ 0 → (aeval (Sum.elim y (b • w)) P' = 0 ↔
        aeval (fun o : Option (Fin 3) => o.elim (w 0 / w 1) y) P = 0) := fun y b z =>
      (p W _ fun o => by cases o <;> simp [z, tez_100]).trans (Eq.congr_left (congrArg (aeval · P)
        (_root_.funext fun o => by cases o <;> simp [mul_div_mul_left _ _ z])))
    have p1 := fun y => p' y 1 one_ne_zero
    simp only [one_smul] at p1
    refine (p1 _).1 ((al P' y).1 fun s => r2 P' (fun a b => ?_) y s (h s))
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : κ) m0
    have := sp P' ((p1 _).2 hP) W (algebraMap κ W c • w)
    rw [show field_range_le_of_ratios_generate ι (algebraMap κ W c • w) = algebraMap κ W c ^ m • field_range_le_of_ratios_generate ι w from _root_.funext fun i => aeval_smul_of_homogeneous_3 (hm i) _ _,
      ← map_pow, hc] at this
    exact (p' _ _ ((_root_.map_ne_zero _).2 b.ne_zero)).2 ((p' _ _ ((_root_.map_ne_zero _).2 fun z => a.ne_zero (by
      rw [← hc, z, zero_pow m0.ne']))).1 this)
  have blm_100 : ∀ y : Fin 3 → κ, Base (field_range_le_of_ratios_generate ι w) (w 0 / w 1) y → ∀ s, IsSymplecticLatticeComparison R y s := fun y h s P hP => by
    obtain ⟨⟨e, he⟩, h0⟩ := r1 P hP
    have k : ∀ y : Fin 3 → W, aeval (Sum.elim y w) P = w 1 ^ e.2 * aeval (fun o : Option (Fin 3) => o.elim (w 0 / w 1) y)
        (aeval (Sum.elim (fun i => X (some i)) ![X none, 1]) P : MvPolynomial (Option (Fin 3)) κ) := fun y => by
      have := aeval_bihomogeneous_smul_2 he 1 (w 1) y ![w 0 / w 1, 1]
      rw [one_smul, one_pow, one_mul, show w 1 • ![w 0 / w 1, 1] = w from _root_.funext (Fin.forall_fin_two.2
        ⟨mul_div_cancel₀ _ tez_100, mul_one _⟩)] at this
      rw [this, comp_aeval_apply]
      exact congrArg (fun z => _ * aeval z P) (_root_.funext (Sum.forall.2 ⟨fun i => by simp,
        Fin.forall_fin_two.2 ⟨by simp, by simp⟩⟩))
    refine (al P y).2 ?_ s
    rw [k, h _ ((mul_eq_zero.1 ((k _).symm.trans h0)).resolve_left (pow_ne_zero _ tez_100)), mul_zero]
  refine ⟨R, ⟨⟨analytic_at_of_local_condition, d2⟩, fun P h => (r1 P h).1, fun y s z P hP => ?_, fun y h => blm_100 y (base y (evr_100 _ h))⟩,
    fun s P hP => sp P (r1 P hP).2 Ω s, evr_100⟩
  obtain ⟨⟨e, he⟩, h0⟩ := r1 P hP
  have k : ∀ (L : Type) [Field L] [Algebra κ L] (y : Fin 3 → L) (s : Fin 2 → L), aeval (Sum.elim y s) (aeval (Sum.elim
      (fun i => rename .inl ((f.pow l).F i)) fun i => rename .inr (ψ.F i)) P : MvPolynomial polynomial_jacobian_condition_1 κ) =
      aeval (Sum.elim ((f.pow l).cont_diff_at_complex_linear_apply y) (ψ.cont_diff_at_complex_linear_apply s)) P := fun L _ _ y s =>
    (comp_aeval_apply _ _ P).trans (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> exact aeval_rename _ _ _))
  refine (k κ y s).symm.trans (r2 _ (fun a b => ?_) y s z)
  rw [k, DifferentialLieComparison.eval_homogeneous_smul, DifferentialLieComparison.eval_homogeneous_smul, ← hx, hψ, smul_smul, aeval_bihomogeneous_smul_2 he, ← Sum.comp_elim]
  exact mul_eq_zero_of_right _ ((comp_aeval_apply _ Ψ P).symm.trans ((congrArg Ψ h0).trans (map_zero Ψ)))

theorem not_forall_base_of_transcendental [Infinite κ] {x : Fin 3 → W} {u : W} (t : Transcendental κ u) (a : u ∈ is_algebraic_of_mem_adjoin_1 κ (Set.range x)) :
    ¬ ∀ y : Fin 3 → κ, Base x u y := fun h =>
  (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun P hP => frobenius_lift_approximation (RingHom.id κ) fun z => by
    obtain ⟨p, hp⟩ := exists_univariate_specialization P (z ∘ some)
    obtain rfl := transcendental_iff.1 t p ((hp W u).trans (h _ P hP))
    exact Eq.trans (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> rfl)) ((hp κ (z none)).symm.trans (map_zero _)))).2
    (isAlgebraic_adjoin_iff.1 (mem_closure_iff_is_algebraic.1 a))

theorem base_iff_eval_zero (j : L →ₐ[κ] W) {x : Fin 3 → L} {u : L} {y : Fin 3 → κ} : Base (j ∘ x) (j u) y ↔ Base x u y := by
  have e : ∀ (x : Fin 3 → L) (P : MvPolynomial (Option (Fin 3)) κ), aeval (fun o : Option (Fin 3) => o.elim (j u) fun i => j (x i)) P
      = 0 ↔ aeval (fun o : Option (Fin 3) => o.elim u x) P = 0 := fun x P => (Eq.congr_left ((comp_aeval_apply _ j P).trans
    (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> rfl))).symm).trans (map_eq_zero j)
  refine forall_congr' fun P => imp_congr (e x P) ?_
  rw [← e]
  simp only [AlgHom.commutes]

theorem adjoint_positivity_criterion (j : L →ₐ[κ] W) {kt : Subfield κ} {v : σ → L} (h : TorusCoordinateRealization kt fun i => j (v i)) : TorusCoordinateRealization kt v := fun P Q a b =>
  h P Q ((comp_aeval_apply _ j P).symm.trans ((map_eq_zero j).2 a))
    ((comp_aeval_apply _ j Q).symm.trans_ne ((_root_.map_ne_zero j).2 b))

theorem saturation_of_divisor_data (j : L →ₐ[κ] W) {s : Set L} {a : L} : j a ∈ is_algebraic_of_mem_adjoin_1 κ (j '' s) ↔ a ∈ is_algebraic_of_mem_adjoin_1 κ s := by
  rw [mem_closure_iff_is_algebraic, mem_closure_iff_is_algebraic, ← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq (equivMap _ j) j j.injective (by ext; rfl)

theorem image_frame_representatives (j : L →ₐ[κ] W) (x : σ → L) : j '' exists_intermediate_field_with_indep_generators x = exists_intermediate_field_with_indep_generators (j ∘ x) := Set.ext fun _ =>
  ⟨fun ⟨_, ⟨i, k, e⟩, h⟩ => ⟨i, k, h.symm.trans (e ▸ map_div₀ j _ _)⟩, fun ⟨i, k, e⟩ => ⟨_, ⟨i, k, rfl⟩, e ▸ map_div₀ j _ _⟩⟩

theorem aeval_mem_of_integral_coeffs {K : IntermediateField κ W} {y : σ → W} (h : ∀ i, y i ∈ K) (P : MvPolynomial σ κ) : aeval y P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact K.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (h i)

theorem normalize_by_first_coordinate {x : Fin 3 → W} (h : x 0 ≠ 0) : x = x 0 • fun i => x i / x 0 :=
  _root_.funext fun _ => (mul_div_cancel₀ _ h).symm

theorem image_frame_subset_adjoin_frame (G : DifferentialLieComparison κ 2) {x : Fin 3 → W} (h : x 0 ≠ 0) : exists_intermediate_field_with_indep_generators (G.cont_diff_at_complex_linear_apply x) ⊆ is_algebraic_of_mem_adjoin_1 κ (exists_intermediate_field_with_indep_generators x) := by
  rintro _ ⟨i, j, rfl⟩
  have m := aeval_mem_of_integral_coeffs fun i => subset_adjoin κ (exists_intermediate_field_with_indep_generators x) ⟨i, 0, rfl⟩
  rw [(congrArg G.cont_diff_at_complex_linear_apply (normalize_by_first_coordinate h)).trans (G.eval_homogeneous_smul _ _)]
  exact is_closed_adjoint_algebra (Set.mem_of_eq_of_mem (mul_div_mul_left _ _ (pow_ne_zero _ h)) (div_mem (m _) (m _)))

theorem real_parameter_estimate (x : σ → W) : exists_intermediate_field_with_indep_generators x ⊆ is_algebraic_of_mem_adjoin_1 κ (Set.range x) := fun _ ⟨i, j, e⟩ =>
  e ▸ is_closed_adjoint_algebra (div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))

theorem exists_algebraically_closed_lift [IsAlgClosed W] (G : DifferentialLieComparison κ 2) {x : Fin 3 → W} (ind : AlgebraicIndependent κ x) {Ψ : W →ₐ[κ] W}
    (hx : Ψ ∘ x = G.cont_diff_at_complex_linear_apply x) : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra κ L) (j : L →ₐ[κ] W)
      (x' : Fin 3 → L) (φ : L →ₐ[κ] L), j ∘ x' = x ∧ Lift G.F x' φ ∧ (∀ a, j (φ a) = Ψ (j a)) ∧
        is_algebraic_of_mem_adjoin_1 κ (Set.range x) ⊆ Set.range j := by
  obtain ⟨L, c, hL⟩ : ∃ L : IntermediateField κ W, IsAlgClosed L ∧ ∀ a, a ∈ L ↔ a ∈ is_algebraic_of_mem_adjoin_1 κ (Set.range x) :=
    ⟨(algebraicClosure (adjoin κ (Set.range x)) W).restrictScalars κ,
      (algebraicClosure.isAlgClosure (adjoin κ (Set.range x)) W).isAlgClosed, fun _ => mem_algebraicClosure_iff.trans mem_closure_iff_is_algebraic.symm⟩
  obtain ⟨x, rfl⟩ : ∃ x' : Fin 3 → L, L.val ∘ x' = x := ⟨fun i => ⟨x i, (hL _).2 (mem_period_sub_iff _ ⟨i, rfl⟩)⟩, rfl⟩
  refine ⟨L, _, c, _, L.val, x, (Ψ.comp L.val).codRestrict L.toSubalgebra fun a => (hL _).2 (quadratic_form_sub_le ?_
    ((saturation_of_divisor_data Ψ).2 ((hL _).1 a.2))), rfl, ⟨ind.of_comp _, fun a => mem_closure_iff_is_algebraic.1 ((saturation_of_divisor_data L.val).1 ?_), fun i => Subtype.ext
      ((congrFun hx i).trans (comp_aeval_apply _ L.val _).symm)⟩, fun _ => rfl, fun a h => ⟨⟨a, (hL a).2 h⟩, rfl⟩⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact is_closed_adjoint_algebra (Set.mem_of_eq_of_mem (congrFun hx i) (aeval_mem_of_integral_coeffs (fun i => subset_adjoin _ _ (Set.mem_range_self i)) _))
  · rw [← Set.range_comp]
    exact (hL _).1 a.2

variable [IsAlgClosed Ω] {k₀ : Subfield Ω}

theorem ofl_100 (h : filtered_span_condition k₀) : IsAlgClosed k₀ := .of_exists_root _ fun p m i => by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p (Polynomial.degree_pos_of_irreducible i).ne'
  exact ⟨⟨x, h x ⟨p, m.ne_zero, hx⟩⟩, (algebraMap k₀ Ω).injective
    ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _).symm.trans (hx.trans (map_zero _).symm))⟩

omit [IsAlgClosed Ω] in
theorem eventually_plane_integral_estimate [IsAlgClosed k₀] (Φ : DifferentialLieComparison Ω 1) (h : ∀ i, GeneratedFunctionAlgebra k₀ (Φ.F i)) : ∃ Φ', Φ = local_number_field_estimate k₀.subtype Φ' := by
  choose G hG using fun i => (mem_range_map_iff_coeffs_subset (f := k₀.subtype) (x := Φ.F i)).2 fun c m =>
    let ⟨α, _, y⟩ := mem_coeffs_iff.1 m; ⟨⟨_, h i α⟩, y.symm⟩
  exact ⟨⟨G, Φ.d, Φ.d_pos, fun i => .of_map k₀.subtype.injective (hG i ▸ Φ.hom i), fun s e => _root_.funext fun j =>
    Subtype.ext (congrFun (Φ.common_zero_eq_zero (k₀.subtype ∘ s) fun i => by rw [← hG, eval_frobenius_scaling, e, map_zero]) j)⟩,
    DifferentialLieComparison.differential_lie_comparison_ext (_root_.funext fun i => (hG i).symm) rfl⟩

theorem transcendental_div_of_algebraic_independent [Algebra Ω W] {w : Fin 2 → W} (hw : AlgebraicIndependent Ω w) : Transcendental Ω (w 0 / w 1) := fun h => by
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible h.isIntegral))
  have := congrArg (eval ![1, 0]) (hw.eq_zero_of_aeval_eq_zero (X 0 - C r * X 1) (by
    rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, hr, div_mul_cancel₀ _ (hw.ne_zero 1), sub_self]))
  simp at this

end
end AlgebraicCoordinates_1.DominatesAckermann
