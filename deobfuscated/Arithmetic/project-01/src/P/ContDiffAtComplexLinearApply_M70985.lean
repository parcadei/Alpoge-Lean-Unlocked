import P.FieldRangeLeOfRatiosGenerate_M73263
import P.ExistsRightInverseMinorBound_M08591
import P.RankLeCardOfMinor_M66688
import P.Closed_M70029
import P.ExistsMaximalIdealOfValuation_M55674
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.W
open MvPolynomial IntermediateField E291425 AlgebraicCoordinates_1.admissible_local_sections
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators trdeg_of_independent_coordinate_polynomials eval_eq_zero_of_mapped_theta_vanishing)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

abbrev is_algebraic_of_mem_adjoin_1 (κ : Type) [Field κ] [Algebra κ Ω] (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid κ Ω).closure s
theorem mem_closure_iff_is_algebraic {s : Set Ω} {a : Ω} : a ∈ is_algebraic_of_mem_adjoin_1 κ s ↔ IsAlgebraic (adjoin κ s) a := by
  rw [isAlgebraic_adjoin_iff, is_algebraic_of_mem_adjoin_1, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem quadratic_form_sub_le {s t : Set Ω} (h : s ⊆ is_algebraic_of_mem_adjoin_1 κ t) : is_algebraic_of_mem_adjoin_1 κ s ⊆ is_algebraic_of_mem_adjoin_1 κ t := Matroid.closure_subset_closure_of_subset_closure h
theorem is_closed_adjoint_algebra {s : Set Ω} {a : Ω} (h : a ∈ adjoin κ s) : a ∈ is_algebraic_of_mem_adjoin_1 κ s := mem_closure_iff_is_algebraic.2 (isAlgebraic_algebraMap (⟨a, h⟩ : adjoin κ s))
theorem mem_period_sub_iff (s : Set Ω) : s ⊆ is_algebraic_of_mem_adjoin_1 κ s := fun _ h => is_closed_adjoint_algebra (subset_adjoin _ _ h)
theorem mem_closure_empty_iff_algebraic {a : Ω} : a ∈ is_algebraic_of_mem_adjoin_1 κ ∅ ↔ IsAlgebraic κ a := by
  rw [mem_closure_iff_is_algebraic, adjoin_empty]
  exact ⟨fun h => h.restrictScalars κ, fun h => h.tower_top _⟩
theorem exists_rescaled_parameter_bounds {a b c d e : Ω} (hc : c ∉ is_algebraic_of_mem_adjoin_1 κ ∅) (hd : d ∉ is_algebraic_of_mem_adjoin_1 κ {c}) (h : {e, d, c} ⊆ is_algebraic_of_mem_adjoin_1 κ {a, b}) : e ∈ is_algebraic_of_mem_adjoin_1 κ {d, c} :=
  by_contra fun n => by
    have := ((Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)).trans ((Matroid.eRk_le_encard _ _).trans
      (Set.encard_insert_le _ _))
    rw [Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, n⟩, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hd⟩,
      ← insert_empty_eq c, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hc⟩, Matroid.eRk_empty, Set.encard_singleton] at this
    exact absurd this (by decide)
theorem trace_one_ne_zero_of_finite_extension {s : Set Ω} : trdeg_of_independent_coordinate_polynomials κ s = 1 ↔ ∃ u ∈ adjoin κ s, Transcendental κ u ∧ s ⊆ is_algebraic_of_mem_adjoin_1 κ {u} := by
  have k : ∀ u a : adjoin κ s, IsAlgebraic (Algebra.adjoin κ (Set.range fun _ : Unit => u)) a ↔ a.1 ∈ is_algebraic_of_mem_adjoin_1 κ {u.1} := fun u a => by
    have e := (Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective
    rw [mem_closure_iff_is_algebraic, isAlgebraic_adjoin_iff, Set.range_const, show Algebra.adjoin κ {u.1} = (Algebra.adjoin κ {u}).map (adjoin κ s).val by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl]
    exact (isAlgebraic_ringHom_iff_of_comp_eq ((Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective)
      (adjoin κ s).val Subtype.val_injective (by ext; rfl)).symm
  have t : ∀ u : adjoin κ s, AlgebraicIndependent κ (fun _ : Unit => u) ↔ Transcendental κ u.1 := fun u =>
    algebraicIndependent_unique_type_iff.trans (transcendental_algebraMap_iff (A := Ω) Subtype.val_injective).symm
  constructor
  · intro h
    obtain ⟨ι, v, wed_100⟩ := exists_isTranscendenceBasis' κ (adjoin κ s)
    obtain ⟨e⟩ := Cardinal.eq.1 ((wed_100.cardinalMk_eq_trdeg.trans h).trans Cardinal.mk_unit.symm)
    have w := (isTranscendenceBasis_equiv e.symm).2 wed_100
    exact ⟨_, (v (e.symm ())).2, (t _).1 w.1, fun a ha => (k _ ⟨a, subset_adjoin _ _ ha⟩).1 (w.isAlgebraic.isAlgebraic _)⟩
  · rintro ⟨u, hu, h1, h2⟩
    exact ((((t ⟨u, hu⟩).2 h1).isTranscendenceBasis_iff_isAlgebraic.2
      ⟨fun a => (k _ a).2 (quadratic_form_sub_le h2 (is_closed_adjoint_algebra a.2))⟩).cardinalMk_eq_trdeg).symm.trans Cardinal.mk_unit

theorem conj [IsAlgClosed Ω] {a b : Ω} (h : ∀ p : Polynomial κ, Polynomial.aeval a p = 0 ↔ Polynomial.aeval b p = 0) :
    ∃ σ : Ω ≃ₐ[κ] Ω, σ a = b := by
  have e : ∀ (c : Ω) (P : MvPolynomial Unit κ), aeval (fun _ => c) P = Polynomial.aeval c (aeval (fun _ => Polynomial.X) P) :=
    fun c P => by rw [comp_aeval_apply]; simp
  exact (ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap (y := fun _ : Unit => a) (y' := fun _ => b) (Ideal.ext fun P => by
    simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, e, h])).imp fun σ h => congrFun h ()
theorem is_algebraic_of_finite_orbit [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : (Set.range fun σ : Ω ≃ₐ[κ] Ω => σ a).Finite) : IsAlgebraic κ a :=
  by_contra fun n => Set.infinite_range_of_injective (f := fun c : κ => a + algebraMap κ Ω c)
    (fun _ _ e => (algebraMap κ Ω).injective (add_left_cancel e)) (h.subset (by
      rintro _ ⟨c, rfl⟩
      have m : Transcendental κ (a + algebraMap κ Ω c) := fun e => n (by simpa using e.sub (isAlgebraic_algebraMap c))
      exact conj fun p => ⟨fun e => by simp [_root_.transcendental_iff.1 n p e], fun e => by simp [_root_.transcendental_iff.1 m p e]⟩))
theorem exists_base_coordinates_of_galois_stable_line [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : ∀ σ : Ω ≃ₐ[κ] Ω, σ a = a) : a ∈ (algebraMap κ Ω).range := by
  classical
  have i := (is_algebraic_of_finite_orbit ((Set.finite_singleton a).subset (by rintro _ ⟨σ, rfl⟩; exact h σ))).isIntegral
  refine minpoly.natDegree_eq_one_iff.1 (le_antisymm ?_ (minpoly.natDegree_pos i))
  rw [← Polynomial.card_rootSet_eq_natDegree (K := Ω) (minpoly.irreducible i).separable (IsAlgClosed.splits _)]
  have k : ∀ b : (minpoly κ a).rootSet Ω, b.1 = a := fun b => by
    have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible i) (Polynomial.aeval_eq_zero_of_mem_rootSet b.2) (minpoly.monic i)
    obtain ⟨σ, hσ⟩ := conj (κ := κ) (a := a) (b := b) fun p => by rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← e]
    exact hσ.symm.trans (h σ)
  exact Fintype.card_le_one_iff.2 fun b c => Subtype.ext ((k b).trans (k c).symm)

variable (κ) in
def SignedConeAction (x : Fin 3 → Ω) : Prop := ∀ A : GeneratedDegreeBound κ 2, CommonFormallyEtaleHypersurfaceChart A → aeval x A ≠ 0
variable {x y : Fin 3 → Ω} {f : DifferentialLieComparison κ 2} {q q' A : GeneratedDegreeBound Ω 2} {b : ℕ}
theorem SignedConeAction.independent_restrictions_of_family (h : AlgebraicIndependent κ x) : SignedConeAction κ x := fun _ a => (map_ne_zero_iff _ h).2 a.1
theorem SignedConeAction.eval_ne_zero_iff_eventually (h : SignedConeAction κ x) (i) : x i ≠ 0 := by simpa using h _ (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (isHomogeneous_X κ i) (X_ne_zero i)).1
theorem SignedConeAction.smul (h : SignedConeAction κ x) {c : Ω} (hc : c ≠ 0) : SignedConeAction κ (c • x) := fun A a => by
  rw [aeval_smul_of_homogeneous_3 a.2]; exact mul_ne_zero (pow_ne_zero _ hc) (h A a)
theorem frame_subset_closure_ratios (h : x 0 ≠ 0) : exists_intermediate_field_with_indep_generators x ⊆ is_algebraic_of_mem_adjoin_1 κ {x 1 / x 0, x 2 / x 0} := by
  have m : ∀ i, x i / x 0 ∈ adjoin κ {x 1 / x 0, x 2 / x 0} := fun i => by
    fin_cases i
    · exact (div_self h).symm ▸ one_mem _
    · exact subset_adjoin _ _ (.inl rfl)
    · exact subset_adjoin _ _ (.inr rfl)
  rintro _ ⟨i, j, rfl⟩
  exact is_closed_adjoint_algebra (div_div_div_cancel_right₀ h (x i) (x j) ▸ div_mem (m i) (m j))
theorem SignedConeAction.not_subset_singleton_lift (h : SignedConeAction κ x) (u : Ω) : ¬ exists_intermediate_field_with_indep_generators x ⊆ is_algebraic_of_mem_adjoin_1 κ {u} := fun c => by
  have ind : AlgebraicIndependent κ fun i : Fin 2 => x i.succ / x 0 := algebraicIndependent_iff.2 fun P e => by
    obtain ⟨G, g1, g2⟩ := exists_homogeneous_extension_1 (rename Fin.succ P) 0 le_rfl
    have symmetric_shear_conjugation : G = 0 := by_contra fun n => h.smul (inv_ne_zero (h.eval_ne_zero_iff_eventually 0)) G (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous g1 n).1 (by
      rw [g2 _ _ (inv_mul_cancel₀ (h.eval_ne_zero_iff_eventually 0)), aeval_rename, ← e]
      exact congrArg (aeval · P) (funext fun i => (div_eq_inv_mul _ _).symm))
    have := g2 _ (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) rfl
    rwa [symmetric_shear_conjugation, map_zero, aeval_rename, show (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) ∘ Fin.succ = X from rfl,
      aeval_X_left_apply, eq_comm] at this
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range
    (by rintro _ ⟨i, rfl⟩; exact c ⟨_, _, rfl⟩)).trans ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))
  rw [ind.injective.encard_range, Set.encard_singleton] at this
  simp at this
theorem base_change_of_compatible_maps {Ω' σ : Type} [Field Ω'] (j : Ω →+* Ω') {A : MvPolynomial σ Ω} (h : CommonFormallyEtaleHypersurfaceChart A) :
    CommonFormallyEtaleHypersurfaceChart (MvPolynomial.map j A) ∧ (MvPolynomial.map j A).totalDegree = A.totalDegree :=
  CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (h.2.map j) ((map_ne_zero_iff _ (map_injective j j.injective)).2 h.1)
abbrev exists_map_of_cone_preserving (σ : Ω →ₐ[κ] Ω) : GeneratedDegreeBound Ω 2 →+* GeneratedDegreeBound Ω 2 := MvPolynomial.map (σ : Ω →+* Ω)
theorem cone_map_up (σ : Ω →ₐ[κ] Ω) (f : DifferentialLieComparison κ 2) (r : GeneratedDegreeBound Ω 2) : exists_map_of_cone_preserving σ (up Ω f r) = up Ω f (exists_map_of_cone_preserving σ r) := by
  simp only [up, map_bind₁, MvPolynomial.map_map, AlgHom.comp_algebraMap]
theorem prime_map_of_bijective {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : Prime q) : Prime (exists_map_of_cone_preserving σ q) :=
  (MulEquiv.prime_iff (mapEquiv _ (RingEquiv.ofBijective (σ : Ω →+* Ω) hσ))).2 h
theorem mem_open_of_bijective_reindex {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : point_lies_in_open f b q) : point_lies_in_open f b (exists_map_of_cone_preserving σ q) :=
  ⟨prime_map_of_bijective hσ h.1, (base_change_of_compatible_maps _ h.2.1).1, fun i => (h.2.2 i).elim fun r ⟨a, c, d⟩ =>
    ⟨_, (base_change_of_compatible_maps _ a).1, (base_change_of_compatible_maps _ a).2.trans_le c, cone_map_up σ _ r ▸ _root_.map_dvd (exists_map_of_cone_preserving σ) d⟩⟩
theorem linear_projection_smul_map (h : Associated q q') (α β) : q'.coeff α / q'.coeff β = q.coeff α / q.coeff β := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨c, hc, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [e, mul_comm, coeff_C_mul, coeff_C_mul, mul_div_mul_left _ _ hc.ne_zero]
theorem exists_scalar_multiple_of_fixed (σ : Ω →ₐ[κ] Ω) (h0 : q ≠ 0) (h : ∀ c ∈ eval_two_relation_of_algebraic_coefficients q, σ c = c) : ∃ c, c ≠ 0 ∧ exists_map_of_cone_preserving σ q = C c * q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h0
  have n := (_root_.map_ne_zero σ).2 hβ
  refine ⟨σ (q.coeff β) / q.coeff β, div_ne_zero n hβ, MvPolynomial.ext _ _ fun α => ?_⟩
  have := h _ ⟨α, β, rfl⟩
  rw [map_div₀, div_eq_iff n] at this
  rw [coeff_map, coeff_C_mul]
  exact this.trans (by ring)
variable (κ) in
def HasBoundedRelationComplexity (s : Set Ω) (A : GeneratedDegreeBound Ω 2) : Prop := ∀ σ : Ω →ₐ[κ] Ω, (∀ a ∈ s, σ a = a) → ∃ c, c ≠ 0 ∧ exists_map_of_cone_preserving σ A = C c * A
theorem bounded_complexity_of_subset {s : Set Ω} (h0 : q ≠ 0) (h : eval_two_relation_of_algebraic_coefficients q ⊆ s) : HasBoundedRelationComplexity κ s q := fun σ e => exists_scalar_multiple_of_fixed σ h0 fun c hc => e c (h hc)
theorem eval_map_generated (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → Ω) (q : GeneratedDegreeBound Ω 2) : eval (σ ∘ y) (exists_map_of_cone_preserving σ q) = σ (eval y q) :=
  (map_eval (σ : Ω →+* Ω) y q).symm

variable [IsAlgClosed κ]
variable (Ω) in
def eval_eq_zero_of_aeval_eq_zero_of_indep {N : ℕ} (f : DifferentialLieComparison κ N) : DifferentialLieComparison Ω N where
  F i := MvPolynomial.map (algebraMap κ Ω) (f.F i)
  d := f.d
  d_pos := f.d_pos
  hom i := (f.hom i).map (algebraMap κ Ω)
  common_zero_eq_zero y h := by_contra fun c => f.linear_apply_ne_zero c (funext fun i => by rw [DifferentialLieComparison.cont_diff_at_complex_linear_apply, aeval_def, ← eval_map, h, Pi.zero_apply])
theorem restriction_apply (f : DifferentialLieComparison κ 2) (y : Fin 3 → Ω) : (eval_eq_zero_of_aeval_eq_zero_of_indep Ω f).cont_diff_at_complex_linear_apply y = f.cont_diff_at_complex_linear_apply y := funext fun i => aeval_map_algebraMap Ω y (f.F i)
theorem map_section_polynomial (f : DifferentialLieComparison κ 2) : (eval_eq_zero_of_aeval_eq_zero_of_indep Ω f).exists_section_derivative_matrix = MvPolynomial.map (algebraMap κ Ω) f.exists_section_derivative_matrix := by
  rw [DifferentialLieComparison.exists_section_derivative_matrix, DifferentialLieComparison.exists_section_derivative_matrix, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem aeval_map_subtype_rename (f : DifferentialLieComparison κ 2) (y : Fin 3 → Ω) (r : GeneratedDegreeBound Ω 2) : eval y (up Ω f r) = eval (f.cont_diff_at_complex_linear_apply y) r :=
  ((eval_eq_zero_of_aeval_eq_zero_of_indep Ω f).aeval_pull y r).trans (by rw [restriction_apply]; rfl)
theorem up_comp (f g : DifferentialLieComparison κ 2) (r : GeneratedDegreeBound Ω 2) : up Ω (f.differential_lie_comparison g) r = up Ω f (up Ω g r) :=
  (congrArg (bind₁ · r) (funext fun _ => map_bind₁ _ _ _)).trans ((eval_eq_zero_of_aeval_eq_zero_of_indep Ω f).pull_comp (eval_eq_zero_of_aeval_eq_zero_of_indep Ω g) r)
omit [IsAlgClosed κ] in
theorem up_zero (f : DifferentialLieComparison κ 2) (r : GeneratedDegreeBound Ω 2) : up Ω (f.pow 0) r = r := by simp [up, DifferentialLieComparison.pow, DifferentialLieComparison.tendsto_of_flat_valuation_transfer]
theorem SignedConeAction.cont_diff_at_complex_linear_apply (h : SignedConeAction κ x) (f : DifferentialLieComparison κ 2) : SignedConeAction κ (f.cont_diff_at_complex_linear_apply x) := fun A a => f.aeval_pull x A ▸ h _ (f.singular_etale_pull_degree a).1
theorem SignedConeAction.signed_cone_action_of_map (h : SignedConeAction κ (f.cont_diff_at_complex_linear_apply x)) : SignedConeAction κ x := fun A a e => by
  obtain ⟨U, u, V, d⟩ := f.rank_preserving_evaluation_transfer a
  exact h U u (by rw [← f.aeval_pull, d, map_mul, e, zero_mul])
variable [CharZero κ]
theorem SignedConeAction.exists_section_derivative_matrix (h : SignedConeAction κ x) (f : DifferentialLieComparison κ 2) : eval x (eval_eq_zero_of_aeval_eq_zero_of_indep Ω f).exists_section_derivative_matrix ≠ 0 := by
  rw [map_section_polynomial, eval_map]
  exact h _ (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous f.section_derivative_matrix_homogeneous f.section_derivative_matrix_ne_zero).1
variable [IsAlgClosed Ω]
omit [IsAlgClosed κ] in
theorem adjoint_commutator_estimate (s : Set Ω) (h : CommonFormallyEtaleHypersurfaceChart q) (hA : CommonFormallyEtaleHypersurfaceChart A) (c : IsRelPrime q A) (hs : HasBoundedRelationComplexity κ s q) (hs' : HasBoundedRelationComplexity κ s A)
    (e : eval y q = 0) (e' : eval y A = 0) : exists_intermediate_field_with_indep_generators y ⊆ is_algebraic_of_mem_adjoin_1 κ s := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  rintro _ ⟨i, j, rfl⟩
  by_cases n : y j = 0
  · exact is_closed_adjoint_algebra (by rw [n, div_zero]; exact zero_mem _)
  refine mem_closure_iff_is_algebraic.2 (is_algebraic_of_finite_orbit (((coprime_quadrics_chart_intersection h hA c j).image (· i)).subset ?_))
  rintro _ ⟨σ, rfl⟩
  have k : ∀ G : GeneratedDegreeBound Ω 2, CommonFormallyEtaleHypersurfaceChart G → HasBoundedRelationComplexity κ s G → eval y G = 0 →
      eval ((σ.restrictScalars κ).toAlgHom ∘ ((y j)⁻¹ • y)) G = 0 := fun G g a e => by
    obtain ⟨c, c0, d⟩ := a (σ.restrictScalars κ).toAlgHom fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
    have := eval_map_generated (σ.restrictScalars κ).toAlgHom ((y j)⁻¹ • y) G
    rw [d, map_mul, eval_C, show eval ((y j)⁻¹ • y) G = 0 from (aeval_smul_of_homogeneous_3 g.2 _ _).trans (mul_eq_zero_of_right _ e),
      map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left c0
  exact ⟨_, ⟨by simp [n], k q h hs e, k A hA hs' e'⟩,
    by simp [div_eq_inv_mul]⟩

theorem exists_common_multiple_of_cone_action (d2 : 2 ≤ f.d) (b : ℕ) (h : SignedConeAction κ x) : ∃ G : GeneratedDegreeBound Ω 2, G ≠ 0 ∧ ∀ q, point_lies_in_open f b q → eval x q = 0 → q ∣ G := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨g, hg⟩ : ∃ g, g = f.pow (b * b * b) := ⟨_, rfl⟩
  have fin : {z : Fin 3 → Ω | g.cont_diff_at_complex_linear_apply z = g.cont_diff_at_complex_linear_apply x}.Finite := by
    choose p p1 p2 using fun i => g.pull_is_integral (X i)
    refine (Set.Finite.pi' fun i => ((p i).map (aeval (g.cont_diff_at_complex_linear_apply x)).toRingHom).roots.finite_toSet).subset fun z hz i =>
      (Polynomial.mem_roots ((p1 i).map _).ne_zero).2 ?_
    have := congrArg (aeval z).toRingHom (p2 i)
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← hz, ← this]
    congr 1
    · exact RingHom.ext fun A => (g.aeval_pull z A).symm
    · exact (aeval_X _ _).symm
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 3 → Ω), ∀ z, z ∈ S ↔ ∃ w, g.cont_diff_at_complex_linear_apply w = g.cont_diff_at_complex_linear_apply x ∧ (w 0)⁻¹ • w = z :=
    ⟨(fin.image _).toFinset, fun z => Set.Finite.mem_toFinset _⟩
  have function_subring_on : ∀ w, g.cont_diff_at_complex_linear_apply w = g.cont_diff_at_complex_linear_apply x → SignedConeAction κ w := fun w e => .signed_cone_action_of_map (f := g) (e ▸ h.cont_diff_at_complex_linear_apply g)
  have key : ∀ q, point_lies_in_open f b q → eval x q = 0 → ∀ q', point_lies_in_open f b q' → (∀ z ∈ S, eval z q = 0 → eval z q' = 0) → q ∣ q' := by
    intro q m e q' m' sub
    have dg : ∀ q : GeneratedDegreeBound Ω 2, point_lies_in_open f b q → q.totalDegree ≤ b := fun q m => (m.2.2 0).elim fun r ⟨a, c, d⟩ =>
      (totalDegree_le_of_dvd_of_isDomain (up_zero f r ▸ d) a.1).trans c
    obtain ⟨P', a'⟩ := C.specialize_of_kernel_inclusion m.2.1 m.1
    obtain ⟨r, r1, r2, add_le_mul_add_div⟩ := m.2.2 (b * b * b)
    obtain ⟨H, h1, h2, h3⟩ := trdeg_quotient_succ_le_of_lt ((eval_eq_zero_of_aeval_eq_zero_of_indep Ω g).cont_diff_at_complex_linear_apply P'.y) r r1.1 (((eval_eq_zero_of_aeval_eq_zero_of_indep Ω g).aeval_pull _ _).symm.trans
      ((P'.laurent_aeval_eq_zero_iff ((eval_eq_zero_of_aeval_eq_zero_of_indep Ω g).is_homogeneous_pull r1.2)).2 (a'.dvd.trans (hg ▸ add_le_mul_add_div))))
    obtain ⟨P, a⟩ := C.specialize_of_kernel_inclusion (r1.integral_condition_of_dvd h2) h1
    obtain ⟨o⟩ := C.meromorphic_coordinate_criterion (eval_eq_zero_of_aeval_eq_zero_of_indep Ω g) (P' := P') (P := P) (((P'.laurent_aeval_eq_zero_iff ((eval_eq_zero_of_aeval_eq_zero_of_indep Ω g).is_homogeneous_pull
      (r1.integral_condition_of_dvd h2).2)).1 (((eval_eq_zero_of_aeval_eq_zero_of_indep Ω g).aeval_pull _ _).trans h3)).trans (_root_.map_dvd _ a.symm.dvd))
    have z0 : ∀ {G G' : GeneratedDegreeBound Ω 2} {z}, G ∣ G' → eval z G = 0 → eval z G' = 0 := fun d e =>
      zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval _) d)
    obtain ⟨v, wed_100⟩ := P'.coprime_curve_degree_criterion (fun c => h.eval_ne_zero_iff_eventually 0 (congrFun c 0)) (z0 a'.symm.dvd e)
    have le := o.rank_le_card_of_minor (exists_residue_specialization o.φ v) (S.filter fun z => eval z q = 0) fun w hw => by
      obtain ⟨z, hz⟩ := w.exists_center_of_proper_1 P'.witt_lift_y_ne_zero
      obtain ⟨c, hc⟩ := (hw ▸ o.exists_balanced_affine_rescaling hz).plane_interpolation_bound (o.exists_balanced_affine_rescaling wed_100)
      obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c g.d_pos
      rw [restriction_apply, restriction_apply, ← g.eval_homogeneous_smul] at hc
      have p := function_subring_on _ hc.symm
      have n := inv_ne_zero (p.eval_ne_zero_iff_eventually 0)
      have ce : w.valuation_tuple_compatibility P'.y (((t • z) 0)⁻¹ • t • z) := by
        obtain ⟨-, c, hc⟩ := hz
        refine ⟨fun e => (p.smul n).eval_ne_zero_iff_eventually 0 (congrFun e 0), (((t • z) 0)⁻¹ * t) • c, fun i => ?_⟩
        convert (hc i).smul (((t • z) 0)⁻¹ * t) using 1
        simp [Algebra.smul_def, mul_sub, mul_assoc]
      refine ⟨_, Finset.mem_filter.2 ⟨(hS _).2 ⟨_, hc.symm, rfl⟩, (ce.pullback_place_iff m.2.1.2).1 ((Place_1.pullback_place_iff m.2.1.2).2 ?_)⟩, ce,
        (p.smul n).exists_section_derivative_matrix g⟩
      rw [(P'.laurent_aeval_eq_zero_iff m.2.1.2).2 a'.dvd]
      exact w.local_rank_bound_of_over _
    have e1 := o.rank_mul_le_3
    have e2 : P.e ≤ b := (totalDegree_le_of_dvd_of_isDomain (a.dvd.trans h2) r1.1).trans r2
    have spe_100 : P'.e ≤ b := (totalDegree_le_of_dvd_of_isDomain a'.dvd m.1.ne_zero).trans (dg q m)
    have finite_prime_condition_of_max_valuation_diff : b * b * b < (eval_eq_zero_of_aeval_eq_zero_of_indep Ω g).d := by rw [hg]; exact (Nat.lt_pow_self d2).trans_eq (f.iterate_degree _).symm
    have one : ∀ z : S.filter fun z => eval z q = 0, z.1 0 = 1 := fun z => by
      obtain ⟨w, a, c⟩ := (hS _).1 (Finset.mem_filter.1 z.2).1
      exact c ▸ inv_mul_cancel₀ ((function_subring_on w a).eval_ne_zero_iff_eventually 0)
    refine a'.symm.dvd.trans (P'.projective_vanishing_of_card m'.2.1.2 Finset.univ (fun z : S.filter fun z => eval z q = 0 => z.1) ?_
      (fun z c => one_ne_zero ((one z).symm.trans (congrFun c 0))) (fun i j n c e => n (Subtype.ext ?_))
      (fun z _ => z0 a'.symm.dvd (Finset.mem_filter.1 z.2).2) fun z _ => (Finset.mem_filter.1 z.2).elim (sub _))
    · rw [Finset.card_univ, Fintype.card_coe]
      refine (Nat.mul_le_mul (dg q' m') spe_100).trans_lt (lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (a := b) ?_) le)
      exact finite_prime_condition_of_max_valuation_diff.trans_le ((Nat.le_mul_of_pos_right _ P'.ramification_index_pos).trans (e1.ge.trans (Nat.mul_le_mul_left _ e2)))
    · rw [e, show c = 1 by simpa [one] using (congrFun e 0).symm, one_smul]
  have ch : ∀ Z : Finset (Fin 3 → Ω), ∃ G : GeneratedDegreeBound Ω 2, G ≠ 0 ∧ ∀ q, point_lies_in_open f b q → eval x q = 0 →
      (S.filter fun z => eval z q = 0) = Z → q ∣ G := fun Z => by
    by_cases e : ∃ q', point_lies_in_open f b q' ∧ (S.filter fun z => eval z q' = 0) = Z
    · obtain ⟨q', m', e⟩ := e
      exact ⟨q', m'.1.ne_zero, fun q m a c => key q m a q' m' fun z hz d =>
        (Finset.mem_filter.1 ((c.trans e.symm).subset (Finset.mem_filter.2 ⟨hz, d⟩))).2⟩
    · exact ⟨1, one_ne_zero, fun q m _ c => absurd ⟨q, m, c⟩ e⟩
  choose G g1 g2 using ch
  exact ⟨∏ Z ∈ S.powerset, G Z, Finset.prod_ne_zero_iff.2 fun Z _ => g1 Z, fun q m a => (g2 _ q m a rfl).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powerset.2 (Finset.filter_subset _ _)))⟩

theorem polynomial_extension_criterion_holds : polynomial_extension_criterion := fun _ _ _ _ _ _ _ _ _ d b _ h => exists_common_multiple_of_cone_action d b (.independent_restrictions_of_family h)

end
end AlgebraicCoordinates_1.W
