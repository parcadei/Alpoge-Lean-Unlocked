import P.ExistsCompatibleLevelOperators_M83538
import P.AlgebraicRelationOfCofiniteSpecializat_M58679

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace finite_scale_index.IntegralExtensions.OrthogonalIdempotentDecomposition
open Matrix MvPolynomial integral_matrix_polynomial_bound IsLocalRing
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (w : PadicComplexValuation p)

abbrev definable_coordinate_bounds (y : complex_coordinate_condition D.n ℝ) (i j : Fin (C.r 3)) : ℂ := C.θ 3 y j / C.θ 3 y i
def U (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : complex_coordinate_condition D.n ℝ) : Prop := ∃ i, ScaledLaurentMonomialData w C i y ∧ w.V.valuation (aeval (definable_coordinate_bounds C y i) h) = 1
def WittCoordinateLift (y : complex_coordinate_condition D.n ℝ) (v : Fin (C.r 3) → ℂ) : Prop := y ∈ D.X ∧ SiegelGeometry.HomogeneousEliminationData v (C.θ 3 y)
variable {C w}
theorem reduction_eq_one_iff (z : w.V) : w.V.valuation z = 1 ↔ residue w.V z ≠ 0 :=
  (w.V.valuation_eq_one_iff z).symm.trans (residue_ne_zero_iff_isUnit z).symm
theorem submodule_bound_of_compatible_valuations (z : w.V) : w.V.valuation z < 1 ↔ residue w.V z = 0 :=
  (w.V.valuation_lt_one_iff z).symm.trans (residue_eq_zero_iff z).symm
theorem exists_symplectic_change_of_basis : residue w.V p = 0 := (submodule_bound_of_compatible_valuations _).1 w.lt
theorem coordinate_condition_iff_valuation_one {y : complex_coordinate_condition D.n ℝ} {i : Fin (C.r 3)} (c : ScaledLaurentMonomialData w C i y) {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) :
    U C w h y ↔ w.V.valuation (aeval (definable_coordinate_bounds C y i) h) = 1 := by
  refine ⟨fun ⟨i', c', e⟩ => ?_, fun e => ⟨i, c, e⟩⟩
  have a : definable_coordinate_bounds C y i = fun j => definable_coordinate_bounds C y i i' * definable_coordinate_bounds C y i' j := funext fun j => by
    have := c'.2.1
    simp only [definable_coordinate_bounds]; field_simp
  have b : w.V.valuation (definable_coordinate_bounds C y i i') = 1 := (w.V.valuation_eq_one_iff ⟨_, c.2.2.1 i'⟩).1
    (IsUnit.of_mul_eq_one ⟨_, c'.2.2.1 i⟩ (Subtype.ext ((congrFun a i).symm.trans (div_self c.2.1))))
  rw [a, scalar_of_preserves_annihilator hh, map_mul, map_pow, b, e, one_pow, one_mul]
theorem affine_coordinate_relation_1 {y : complex_coordinate_condition D.n ℝ} {i : Fin (C.r 3)} (u : U C w (X i) y) : ScaledLaurentMonomialData w C i y := by
  obtain ⟨i', ⟨hy, n, m, T, hT, t⟩, e⟩ := u
  rw [aeval_X] at e
  have a : ∀ j, w.V.valuation (definable_coordinate_bounds C y i j) = w.V.valuation (definable_coordinate_bounds C y i' j) := fun j => by
    rw [← div_one (w.V.valuation (definable_coordinate_bounds C y i' j)), ← e, ← map_div₀, div_div_div_cancel_right₀ n]
  refine ⟨hy, fun z => ?_, fun j => ?_, T, hT, fun j hj => (a j).trans (t j hj)⟩
  · simp [definable_coordinate_bounds, z] at e
  · rw [← w.V.valuation_le_one_iff, a, w.V.valuation_le_one_iff]; exact m j
theorem mem_of_differential_valuation {y : complex_coordinate_condition D.n ℝ} {i : Fin (C.r 3)} (c : ScaledLaurentMonomialData w C i y) : U C w (X i) y := ⟨i, c, by simp [definable_coordinate_bounds, c.2.1]⟩
theorem germ_expression_bound_refl {y : complex_coordinate_condition D.n ℝ} (c : admissible_real_coordinates w C y) : GermExpressionBound w C 3 0 y y := c.imp fun _ c => ⟨c, c, fun _ _ _ => by simp⟩
theorem WittCoordinateLift.reindex_bounded_family {y : complex_coordinate_condition D.n ℝ} {i : Fin (C.r 3)} (h : y ∈ D.X) (n : C.θ 3 y i ≠ 0) : WittCoordinateLift C y (definable_coordinate_bounds C y i) :=
  ⟨h, _, n, funext fun _ => (mul_div_cancel₀ _ n).symm⟩
theorem WittCoordinateLift.cont_diff_at_smul_fderiv_apply {y : complex_coordinate_condition D.n ℝ} {v v'} {c : ℂ} (h : WittCoordinateLift C y v) (e : ∀ j, v j = c * v' j) : WittCoordinateLift C y v' := by
  obtain ⟨h, t, n, q⟩ := h
  have q' : C.θ 3 y = (t * c) • v' := funext fun j => by simp [q, e, mul_assoc]
  exact ⟨h, t * c, fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y h (by rw [q', z, zero_smul]), q'⟩
theorem WittCoordinateLift.norm_kronecker_eq_mul {y y' : complex_coordinate_condition D.n ℝ} {v} (h : WittCoordinateLift C y v) (h' : WittCoordinateLift C y' v) : ∃ γ ∈ D.norm_kronecker_eq_mul 3, y' = arithmeticAction_1 γ y := by
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨h', t', n', q'⟩ := h'
  exact ((C.base 3 three_pos dvd_rfl).1.sep y h y' h').1 ⟨t' / t, div_ne_zero n' n, by rw [q, q', smul_smul, div_mul_cancel₀ _ n]⟩
theorem WittCoordinateLift.arithmeticAction_1 {y : complex_coordinate_condition D.n ℝ} {v} (h : WittCoordinateLift C y v) {γ} (g : γ ∈ D.norm_kronecker_eq_mul 3) : WittCoordinateLift C (arithmeticAction_1 γ y) v := by
  have m := (C.wf _ _ _ _ ((C.one y h.1 _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)).2.1
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨t', n', q'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h _ m).2 ⟨γ, g, rfl⟩
  exact ⟨m, t' * t, mul_ne_zero n' n, by rw [q', q, smul_smul]⟩
theorem WittCoordinateLift.sum_abs_log_finite_places_le {y y' : complex_coordinate_condition D.n ℝ} {v v'} (h : WittCoordinateLift C y v) (h' : WittCoordinateLift C y' v') {τ : ℂ ≃+* ℂ} (z : τ (C.ζ 3) = C.ζ 3)
    (e : ∀ j, τ (v j) = v' j) : ∃ u, C.GaloisLevelCompatibility τ y y' u := by
  obtain ⟨a, b⟩ := C.ex 3 τ three_pos dvd_rfl z
  obtain ⟨y₁, u, m, c⟩ := a y h.1
  obtain ⟨-, h₁, t₁⟩ := b y y₁ u m c
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨γ, g, rfl⟩ := (WittCoordinateLift.cont_diff_at_smul_fderiv_apply (C := C) (c := τ t) ⟨h₁, t₁⟩ fun j => by simp [q, e]).norm_kronecker_eq_mul h'
  exact ⟨_, C.mul _ _ _ _ _ _ _ m ((C.one y₁ h₁ _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)⟩
theorem WittCoordinateLift.hol_100 {y : complex_coordinate_condition D.n ℝ} {v} (h : WittCoordinateLift C y v) (i j) : definable_coordinate_bounds C y i j = v j / v i := by
  obtain ⟨-, t, n, q⟩ := h
  simp [definable_coordinate_bounds, q, mul_div_mul_left _ _ n]
variable {s : ValuativeRankOneBounds} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem evaluation_implies_chart_coordinates {g : IntegerRingDomain C s K N} {x : g.R →+* ℂ} {y : complex_coordinate_condition D.n ℝ} {E} (o : g.power_series_evaluation_condition x y E) :
    y ∈ D.X ∧ C.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = definable_coordinate_bounds C y g.i j := by
  obtain ⟨hy, -, e, -⟩ := g.fr x y E o
  have n : C.θ 3 y g.i ≠ 0 := fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y hy (funext fun j => by
    rw [← e, z, mul_zero]; rfl)
  exact ⟨hy, n, fun j => eq_div_of_mul_eq n (e j)⟩
theorem exists_generic_point_of_irreducible {g : IntegerRingDomain C s K N} {x : g.R →+* ℂ} {y : complex_coordinate_condition D.n ℝ} {E} (o : g.power_series_evaluation_condition x y E) : WittCoordinateLift C y fun j => x (g.f j) :=
  (funext (evaluation_implies_chart_coordinates o).2.2).symm ▸ WittCoordinateLift.reindex_bounded_family (evaluation_implies_chart_coordinates o).1 (evaluation_implies_chart_coordinates o).2.1
theorem differential_valuations_of_series_eval {g : IntegerRingDomain C s K N} {x : g.R →+* w.V} {y : complex_coordinate_condition D.n ℝ} {E} (o : g.power_series_evaluation_condition (w.V.subtype.comp x) y E) : ScaledLaurentMonomialData w C g.i y := by
  obtain ⟨hy, n, e⟩ := evaluation_implies_chart_coordinates o
  obtain ⟨T, hT, t⟩ := g.exists_bounded_eliminant_of_invariant_family
  exact ⟨hy, n, fun j => (congrArg (· ∈ w.V) (e j)).mp (x (g.f j)).2, T, hT, fun j hj =>
    (congrArg w.V.valuation (e j)).symm.trans ((w.V.valuation_eq_one_iff _).1 ((t j hj).map x))⟩
variable [hp : Fact p.Prime]
abbrev quadratic_form_eq_neg_trace (p : ℕ) (R : Type) [CommRing R] : R →+* R ⧸ Ideal.span {(p : R)} := Ideal.Quotient.mk _
omit hp in
theorem period_domain_galois_compatibility {R : Type} [CommRing R] {r : R} : quadratic_form_eq_neg_trace p R r = 0 ↔ (p : R) ∣ r :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
def map_mod_principal (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (x : R →+* S) : R ⧸ Ideal.span {(p : R)} →+* S ⧸ Ideal.span {(p : S)} :=
  Ideal.Quotient.lift _ ((quadratic_form_eq_neg_trace p S).comp x) fun r hr => period_domain_galois_compatibility.2 (by simpa using map_dvd x (Ideal.mem_span_singleton.1 hr))
theorem val {a : AnalyticLocalSection w C s 3} {i f} (c : SmoothCoordinateFrame a i f) {x y E} (o : a.power_series_evaluation_condition x y E) (h : MvPolynomial (Fin (C.r 3)) ℤ) :
    (x (aeval f h) : ℂ) = aeval (definable_coordinate_bounds C y i) h :=
  (bounded_projection_integer_matrix (w.V.subtype.comp x) f h).trans (congrArg (aeval · h) (funext (c x y E o).2))
def LocalAutomorphismCompatibility (c a : AnalyticLocalSection w C s 3) (η : a.R →+* c.R) : Prop := ∀ x y E, c.power_series_evaluation_condition x y E → ∃ E', a.power_series_evaluation_condition (x.comp η) y E'
def local_section_compatible (a : AnalyticLocalSection w C s 3) (g : IntegerRingDomain C s K N) (j : g.R →+* a.R) : Prop :=
  ∀ x y E, a.power_series_evaluation_condition x y E → ∃ E', g.power_series_evaluation_condition (w.V.subtype.comp (x.comp j)) y E'
theorem local_section_compatible.scalar_tower_polynomial_comparison {a : AnalyticLocalSection w C s 3} {g : IntegerRingDomain C s K N} {j : g.R →+* a.R} (h : local_section_compatible a g j) : SmoothCoordinateFrame a g.i fun l => j (g.f l) :=
  fun x y E o => (h x y E o).elim fun _ o => ⟨differential_valuations_of_series_eval o, (evaluation_implies_chart_coordinates o).2.2⟩
theorem LocalAutomorphismCompatibility.scalar_tower_polynomial_comparison {c a : AnalyticLocalSection w C s 3} {η} (h : LocalAutomorphismCompatibility c a η) {i f} (k : SmoothCoordinateFrame a i f) : SmoothCoordinateFrame c i fun l => η (f l) :=
  fun x y E o => (h x y E o).elim fun _ o => k _ _ _ o
theorem exists_finite_valuation_cover_2 {a : AnalyticLocalSection w C s 3} {i f} (c : SmoothCoordinateFrame a i f) {x y E} (o : a.power_series_evaluation_condition x y E) : WittCoordinateLift C y fun j => x (f j) :=
  (funext (c x y E o).2).symm ▸ WittCoordinateLift.reindex_bounded_family (c x y E o).1.1 (c x y E o).1.2.1
structure GradedAnalyticSystem (𝒢 : Set (IntegerRingDomain C s K N)) (𝔱 : RootCorootAxioms D.n) (𝒜 : Set (AnalyticLocalSection w C s 3)) : Prop where
  all : ∀ a ∈ 𝒜, ∀ x, ∃ y E, a.power_series_evaluation_condition x y E
  dom : ∀ a ∈ 𝒜, IsDomain (a.R ⧸ Ideal.span {(p : a.R)})
  scalar_tower_polynomial_comparison : ∀ a ∈ 𝒜, ∃ i f, SmoothCoordinateFrame a i f
  eta : ∀ a ∈ 𝒜, ∀ i f, SmoothCoordinateFrame a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => quadratic_form_eq_neg_trace p a.R (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => quadratic_form_eq_neg_trace p a.R (f j)))).subtype.Etale
  fin : ∃ 𝓕 ⊆ 𝒜, 𝓕.Finite ∧ ∀ y, admissible_real_coordinates w C y → ∃ a ∈ 𝓕, ∃ x E, a.power_series_evaluation_condition x y E
  analytic_matrix_criterion_1 : ∀ y, admissible_real_coordinates w C y → ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ j x E, local_section_compatible a g j ∧ a.power_series_evaluation_condition x y E
  linear_dependence_of_minpoly_degree_bound : ∀ k h h', h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y, U C w h y) → (∃ y, U C w h' y) → ∃ y, U C w (h * h') y
  red : ∀ y y' i, ScaledLaurentMonomialData w C i y → ScaledLaurentMonomialData w C i y' → (∀ j, w.V.valuation (definable_coordinate_bounds C y i j - definable_coordinate_bounds C y' i j) < 1) → GermExpressionBound w C 3 0 y y'
  meet : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, ∀ x x' y E E', a.power_series_evaluation_condition x y E → b.power_series_evaluation_condition x' y E' → ∃ c ∈ 𝒜, ∃ η η', LocalAutomorphismCompatibility c a η ∧ LocalAutomorphismCompatibility c b η'
  ord : ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ ι φ δ j, local_section_compatible a g ι ∧ Lift a φ ∧ WeightedPullbackData D D (p ^ j) δ ∧ (∀ t ∈ 𝔱, δ *ᵥ t = t) ∧
    ∀ x y E, a.power_series_evaluation_condition x y E → ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ E', a.power_series_evaluation_condition (x.comp φ) (trdeg_of_independent_coordinate_polynomials δ (arithmeticAction_1 γ y)) E'
  uniform_points_of_dehomogenization_2 : ∀ a ∈ 𝒜, ∀ x : a.R →+* ResidueField w.V, ∃ x' : a.R →+* w.V, (residue w.V).comp x' = x
variable {𝒢 : Set (IntegerRingDomain C s K N)} {𝔱 : RootCorootAxioms D.n} {𝒜 : Set (AnalyticLocalSection w C s 3)} (A : GradedAnalyticSystem 𝒢 𝔱 𝒜) {a : AnalyticLocalSection w C s 3} (ha : a ∈ 𝒜)
include A ha
theorem GradedAnalyticSystem.torsion_vanishing_of_degree_bound {r : a.R} (n : ¬ (p : a.R) ∣ r) : ∃ x y E, a.power_series_evaluation_condition x y E ∧ w.V.valuation (x r) = 1 := by
  haveI := A.dom a ha
  haveI := exists_countable_algebraic_closure w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), exists_symplectic_change_of_basis])
  obtain ⟨f, e, -⟩ := a.exists_unique_adic_variable_lift
  obtain ⟨ψ, h⟩ := field_range_le_of_ratios_generate e (ResidueField w.V) (mt period_domain_galois_compatibility.1 n)
  obtain ⟨x, hx⟩ := A.uniform_points_of_dehomogenization_2 a ha (ψ.comp (quadratic_form_eq_neg_trace p a.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  exact ⟨x, y, E, o, (reduction_eq_one_iff _).2 (DFunLike.congr_fun hx r ▸ h)⟩
variable {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R} (c : SmoothCoordinateFrame a i f)
include c
theorem GradedAnalyticSystem.tendsto_of_flat_valuation_transfer : quadratic_form_eq_neg_trace p a.R (f i) = 1 := by
  rw [← sub_eq_zero, ← map_one (quadratic_form_eq_neg_trace p a.R), ← map_sub, period_domain_galois_compatibility]
  by_contra n
  obtain ⟨x, y, E, o, e⟩ := A.torsion_vanishing_of_degree_bound ha n
  have : x (f i) = 1 := Subtype.ext (((c x y E o).2 i).trans (div_self (c x y E o).1.2.1))
  simp [this] at e
theorem GradedAnalyticSystem.fg_adjoin_and_is_transcendence_basis {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : ¬ ∃ y, U C w h y) : (p : a.R) ∣ aeval f h := by_contra fun m => by
  obtain ⟨x, y, E, o, e⟩ := A.torsion_vanishing_of_degree_bound ha m
  exact n ⟨y, i, (c x y E o).1, val c o h ▸ e⟩
theorem GradedAnalyticSystem.eval_eq_zero_of_mapped_theta_vanishing {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) : (p : a.R) ∣ aeval f h ↔ ¬ ∃ y, U C w h y := by
  refine ⟨fun d ⟨y₀, u₀⟩ => ?_, A.fg_adjoin_and_is_transcendence_basis ha c⟩
  obtain ⟨𝓕, exists_subst_hom_preserving_constant, group_action_of_lie_data, commuting_span_involution_bound⟩ := A.fin
  let J := fun (b : AnalyticLocalSection w C s 3) (h : MvPolynomial (Fin (C.r 3)) ℤ) => ∃ i f, SmoothCoordinateFrame b i f ∧ (p : b.R) ∣ aeval f h
  have key : ∀ b ∈ 𝒜, J b h ∨ ∃ k h, IsHomogeneous h k ∧ J b h ∧ ∃ y, U C w h y := fun b hb => by
    refine or_iff_not_imp_right.2 fun n => ?_
    obtain ⟨i', f', c'⟩ := A.scalar_tower_polynomial_comparison b hb
    haveI := A.dom a ha
    haveI := A.dom b hb
    obtain ⟨_, e, -⟩ := a.exists_unique_adic_variable_lift
    obtain ⟨_, e', -⟩ := b.exists_unique_adic_variable_lift
    refine ⟨i', f', c', period_domain_galois_compatibility.1 ((bounded_projection_integer_matrix _ _ _).trans (dim e e' (algebraic_of_etale_generators (A.eta a ha i f c)) (A.tendsto_of_flat_valuation_transfer ha c) (fun k P hP z => ?_) hh
      ((bounded_projection_integer_matrix _ _ _).symm.trans (period_domain_galois_compatibility.2 d))))⟩
    exact (bounded_projection_integer_matrix _ _ _).symm.trans (period_domain_galois_compatibility.2 (A.fg_adjoin_and_is_transcendence_basis ha c fun u => n ⟨k, P, hP, ⟨i', f', c', period_domain_galois_compatibility.1 ((bounded_projection_integer_matrix _ _ _).trans z)⟩, u⟩))
  have : ∃ k h, IsHomogeneous h k ∧ (∀ b ∈ 𝓕, J b h) ∧ ∃ y, U C w h y := by
    clear commuting_span_involution_bound
    induction 𝓕, group_action_of_lie_data using Set.Finite.induction_on with
    | empty => exact ⟨k, h, hh, fun _ => False.elim, y₀, u₀⟩
    | @insert b 𝓕 _ _ ih =>
      obtain ⟨k₁, h₁, a₁, b₁, y₁, i₁, c₁, u₁⟩ := ih ((Set.subset_insert _ _).trans exists_subst_hom_preserving_constant)
      obtain ⟨k₂, h₂, a₂, b₂, y₂, i₂, c₂, finite_index_system_data⟩ := (key b (exists_subst_hom_preserving_constant (Set.mem_insert _ _))).elim (fun j => ⟨k, h, hh, j, y₀, u₀⟩) id
      have t₁ := a₁.mul (isHomogeneous_X_pow (R := ℤ) i₁ k₂)
      have t₂ := (isHomogeneous_X_pow (R := ℤ) i₂ k₁).mul a₂
      refine ⟨_, _, t₁.mul t₂, fun b' hb' => ?_, A.linear_dependence_of_minpoly_degree_bound _ _ _ t₁ t₂ ⟨y₁, i₁, c₁, by simp [definable_coordinate_bounds, c₁.2.1, u₁]⟩
        ⟨y₂, i₂, c₂, by simp [definable_coordinate_bounds, c₂.2.1, finite_index_system_data]⟩⟩
      rcases hb' with rfl | hb'
      · obtain ⟨i, f, c, d⟩ := b₂
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_left _).mul_left _⟩
      · obtain ⟨i, f, c, d⟩ := b₁ b' hb'
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_right _).mul_right _⟩
  obtain ⟨k, h, hh, j, y, u⟩ := this
  obtain ⟨b, hb, x, E, o⟩ := commuting_span_involution_bound y (u.imp fun _ => And.left)
  obtain ⟨i, f, c, r, d⟩ := j b hb
  have := (coordinate_condition_iff_valuation_one (c x y E o).1 hh).1 u
  rw [← val c o, reduction_eq_one_iff, d, map_mul, map_natCast, map_mul, exists_symplectic_change_of_basis, zero_mul] at this
  exact this rfl
theorem GradedAnalyticSystem.exists_base_coordinates_of_galois_stable_line {x y E} (o : a.power_series_evaluation_condition x y E) (σ : w.V →+* w.V) (n : ∀ z : w.V, w.V.valuation (z - σ z : ℂ) < 1)
    (e : ∀ j, σ (x (f j)) = x (f j)) : σ.comp x = x := by
  obtain ⟨y', E', o'⟩ := A.all a ha (σ.comp x)
  obtain ⟨γ, g, q⟩ := (exists_finite_valuation_cover_2 c o').norm_kronecker_eq_mul (v := fun j => σ (x (f j))) (by simpa only [e] using exists_finite_valuation_cover_2 c o)
  refine ((a.scaled_ball_mean_le_integral x y E o y).1 (germ_expression_bound_refl (a.fr x y E o).1)).unique ⟨⟨E' * γ⁻¹.1.map (Int.castRingHom ℂ),
    ((a.fr _ _ _ o').2.2 _ _).2 ⟨γ, g, q, ?_⟩⟩, fun _ => n _⟩ ⟨⟨E, o⟩, fun _ => by simp⟩
  show E' * γ⁻¹.1.map (Int.castRingHom ℂ) * γ.1.map (Int.castRingHom ℂ) = E'
  rw [Matrix.mul_assoc, ← Matrix.map_mul, γ.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
omit c
theorem GradedAnalyticSystem.prime_pow_dvd_of_all_evaluations (k : ℕ) {r : a.R} (h : ∀ x : a.R →+* w.V, (p : w.V) ^ k ∣ x r) : (p : a.R) ^ k ∣ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ := ih fun x => (pow_dvd_pow _ k.le_succ).trans (h x)
    refine pow_succ (p : a.R) k ▸ mul_dvd_mul_left _ (by_contra fun n => ?_)
    obtain ⟨x, -, -, -, e⟩ := A.torsion_vanishing_of_degree_bound ha n
    have := h x
    rw [map_mul, map_pow, map_natCast, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at this
    obtain ⟨z, q⟩ := this
    rw [reduction_eq_one_iff, q, map_mul, exists_symplectic_change_of_basis, zero_mul] at e
    exact e rfl
theorem GradedAnalyticSystem.exists_unique_adic_variable_lift {b : AnalyticLocalSection w C s 3} (hb : b ∈ 𝒜) {η} (h : LocalAutomorphismCompatibility b a η) : (map_mod_principal p η).Etale := by
  obtain ⟨i, f, c⟩ := A.scalar_tower_polynomial_comparison a ha
  refine etale_specialization_of_relations _ (subring_eq_of_generators (A.eta a ha i f c)) (subring_eq_of_generators (A.eta b hb i _ (h.scalar_tower_polynomial_comparison c))) fun P e => ?_
  obtain ⟨k, Q, hh, t⟩ := hom i P
  rw [← t _ _ (A.tendsto_of_flat_valuation_transfer ha c), ← bounded_projection_integer_matrix] at e ⊢
  exact period_domain_galois_compatibility.2 ((A.eval_eq_zero_of_mapped_theta_vanishing ha c hh).2 ((A.eval_eq_zero_of_mapped_theta_vanishing hb (h.scalar_tower_polynomial_comparison c) hh).1 (bounded_projection_integer_matrix η f Q ▸ period_domain_galois_compatibility.1 e)))
theorem GradedAnalyticSystem.adjoint_commutator_estimate {b : AnalyticLocalSection w C s 3} (hb : b ∈ 𝒜) : ∃ c ∈ 𝒜, ∃ η η', LocalAutomorphismCompatibility c a η ∧ LocalAutomorphismCompatibility c b η' := by
  obtain ⟨i, f, c⟩ := A.scalar_tower_polynomial_comparison a ha
  obtain ⟨i', f', c'⟩ := A.scalar_tower_polynomial_comparison b hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := exists_countable_algebraic_closure w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), exists_symplectic_change_of_basis])
  let k := AlgebraicClosure (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
  obtain ⟨ψ, weighted_polynomial_degree⟩ : ∃ ψ : (a.R ⧸ Ideal.span {(p : a.R)}) →+* k, Function.Injective ψ := ⟨(algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).comp
    (algebraMap _ _), fun _ _ h => IsFractionRing.injective (a.R ⧸ Ideal.span {(p : a.R)}) (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
      ((algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).injective h)⟩
  have key : ∀ n (h : MvPolynomial _ ℤ), h.IsHomogeneous n →
      (aeval (fun j => quadratic_form_eq_neg_trace p b.R (f' j)) h = 0 ↔ aeval (fun j => ψ (quadratic_form_eq_neg_trace p a.R (f j))) h = 0) := fun n h hh => by
    rw [← bounded_projection_integer_matrix, ← bounded_projection_integer_matrix ψ, ← bounded_projection_integer_matrix, map_eq_zero_iff _ weighted_polynomial_degree, period_domain_galois_compatibility, period_domain_galois_compatibility, A.eval_eq_zero_of_mapped_theta_vanishing ha c hh, A.eval_eq_zero_of_mapped_theta_vanishing hb c' hh]
  have n : ψ (quadratic_form_eq_neg_trace p a.R (f i')) ≠ 0 := by simpa [A.tendsto_of_flat_valuation_transfer hb c'] using key 1 _ (isHomogeneous_X ℤ i')
  obtain ⟨ψ', e⟩ := ext (algebraic_of_etale_generators (A.eta b hb i' f' c')) (fun j => (ψ (quadratic_form_eq_neg_trace p a.R (f i')))⁻¹ * ψ (quadratic_form_eq_neg_trace p a.R (f j))) fun P => by
    obtain ⟨k, h, hh, t⟩ := hom i' P
    rw [← t _ _ (A.tendsto_of_flat_valuation_transfer hb c'), ← t _ (fun j => (ψ (quadratic_form_eq_neg_trace p a.R (f i')))⁻¹ * ψ (quadratic_form_eq_neg_trace p a.R (f j))) (inv_mul_cancel₀ n), scalar_of_preserves_annihilator hh,
      key k h hh, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero n))]
  obtain ⟨_, exists_unique_adic_variable_lift, -⟩ := a.exists_unique_adic_variable_lift
  obtain ⟨_, et', -⟩ := b.exists_unique_adic_variable_lift
  obtain ⟨χ, χ', r⟩ := countable_field_growth_estimate exists_unique_adic_variable_lift et' ψ ψ' (ResidueField w.V)
  obtain ⟨x, hx⟩ := A.uniform_points_of_dehomogenization_2 a ha (χ.comp (quadratic_form_eq_neg_trace p a.R))
  obtain ⟨x', hx'⟩ := A.uniform_points_of_dehomogenization_2 b hb (χ'.comp (quadratic_form_eq_neg_trace p b.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  obtain ⟨y', E', o'⟩ := A.all b hb x'
  have r' : ∀ l, residue w.V (x (f l)) = residue w.V (x (f i')) * residue w.V (x' (f' l)) := fun l =>
    (DFunLike.congr_fun hx _).trans ((r _ _ _ (by rw [e, mul_inv_cancel_left₀ n])).trans
      (congrArg₂ _ (DFunLike.congr_fun hx _).symm (DFunLike.congr_fun hx' _).symm))
  have n' : residue w.V (x (f i')) ≠ 0 := left_ne_zero_of_mul (r' i ▸ (DFunLike.congr_fun hx (f i)).trans_ne (by
    rw [RingHom.comp_apply, A.tendsto_of_flat_valuation_transfer ha c, map_one]; exact one_ne_zero))
  have ch : ScaledLaurentMonomialData w C i' y := affine_coordinate_relation_1 ⟨i, (c x y E o).1, by rw [← val c o, aeval_X]; exact (reduction_eq_one_iff _).2 n'⟩
  obtain ⟨x'', ⟨⟨E'', h_arg_10390⟩, -⟩, -⟩ := (b.scaled_ball_mean_le_integral x' y' E' o' y).1 (A.red y' y i' (c' x' y' E' o').1 ch fun j => by
    have := (submodule_bound_of_compatible_valuations (x' (f' j) - ⟨_, ch.2.2.1 j⟩)).2 (by
      rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ n' ?_
      rw [← r', ← map_mul]
      refine congrArg _ (Subtype.ext ?_)
      have := ch.2.1
      rw [MulMemClass.coe_mul, (c x y E o).2, (c x y E o).2]; field_simp)
    rwa [AddSubgroupClass.coe_sub, (c' x' y' E' o').2] at this)
  exact A.meet a ha b hb x x'' y E E'' o h_arg_10390
theorem GradedAnalyticSystem.aeval_preserves_congruence (exists_polynomial_split_frame : RankedValueSpace.polynomial_valuation_condition_13) {b : AnalyticLocalSection w C s 3} (hb : b ∈ 𝒜) {i f i' f'} (c : SmoothCoordinateFrame a i f) (c' : SmoothCoordinateFrame b i' f') {W k : Type}
    [CommRing W] [Field k] [IsAlgClosed k] (bounded_weighted_family_estimate : IsAdicComplete (Ideal.span {(p : W)}) W) (e : (W ⧸ Ideal.span {(p : W)}) ≃+* k)
    (x : a.R →+* W) (weighted_polynomial_degree : ∀ r, (p : W) ∣ x r → (p : a.R) ∣ r) :
    ∃ x' : b.R →+* W, (∀ r, (p : W) ∣ x' r → (p : b.R) ∣ r) ∧ ∀ l, x (f l) = x (f i') * x' (f' l) := by
  obtain ⟨d, hd, η, η', v, v'⟩ := A.adjoint_commutator_estimate ha hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := A.dom d hd
  obtain ⟨ψ, q, h_arg_10294⟩ := exists_endomorphism_of_transcendence_basis (A.exists_unique_adic_variable_lift ha hd v) (e.toRingHom.comp (map_mod_principal p x)) (e.injective.comp ((injective_iff_map_eq_zero _).2 fun r h => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact period_domain_galois_compatibility.2 (weighted_polynomial_degree r (period_domain_galois_compatibility.1 h))))
  have q' : ∀ r, quadratic_form_eq_neg_trace p W (x r) = e.symm (ψ (quadratic_form_eq_neg_trace p d.R (η r))) := fun r => e.eq_symm_apply.2 (DFunLike.congr_fun q (quadratic_form_eq_neg_trace p a.R r)).symm
  obtain ⟨φ, exists_unique_adic_variable_lift, exists_common_period_mod_ideal⟩ := a.exists_unique_adic_variable_lift
  obtain ⟨ζ, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, -⟩ := exists_polynomial_split_frame p _ d.R (fun i => η (a.t i)) ⟨d.aeval_mem_span_of_quotient_span, d.tendsto_of_completion_fixed⟩ ⟨_, etale_comp_3 exists_unique_adic_variable_lift (A.exists_unique_adic_variable_lift ha hd v), fun i => congrArg _ (exists_common_period_mod_ideal i)⟩
    W _ bounded_weighted_family_estimate (Ideal.mem_span_singleton_self _) ((e.symm.toRingHom.comp ψ).comp (quadratic_form_eq_neg_trace p d.R)) (fun i => x (a.t i)) fun i => q' _
  obtain rfl : ζ.comp η = x := (exists_polynomial_split_frame p _ a.R a.t ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ a.exists_unique_adic_variable_lift W _ bounded_weighted_family_estimate (Ideal.mem_span_singleton_self _) ((quadratic_form_eq_neg_trace p W).comp x)
    (fun i => x (a.t i)) fun _ => rfl).unique ⟨RingHom.ext fun r => (DFunLike.congr_fun map_zeta_ratio_inv_action (η r)).trans (q' r).symm, determinant_product_equations_of_fintype⟩ ⟨rfl, fun _ => rfl⟩
  refine ⟨ζ.comp η', fun r h => period_domain_galois_compatibility.1 (injective_of_etale_domains (A.exists_unique_adic_variable_lift hb hd v') (h_arg_10294 (e.symm.injective ?_))), fun l => ?_⟩
  · rw [map_zero, map_zero, map_zero]
    exact (DFunLike.congr_fun map_zeta_ratio_inv_action (η' r)).symm.trans (period_domain_galois_compatibility.2 h)
  · refine (congrArg ζ (sub_eq_zero.1 ((power_series_map_of_derivations.1 d.tendsto_of_completion_fixed).1 _ fun n => A.prime_pow_dvd_of_all_evaluations hd n fun ξ => ?_))).trans (map_mul _ _ _)
    obtain ⟨y, E, o⟩ := A.all d hd ξ
    have := (v'.scalar_tower_polynomial_comparison c' ξ y E o).1.2.1
    rw [sub_zero, map_sub, map_mul, show ξ (η (f l)) = ξ (η (f i')) * ξ (η' (f' l)) from Subtype.ext (by
      rw [MulMemClass.coe_mul, (v.scalar_tower_polynomial_comparison c ξ y E o).2, (v.scalar_tower_polynomial_comparison c ξ y E o).2, (v'.scalar_tower_polynomial_comparison c' ξ y E o).2]; field_simp), sub_self]
    exact dvd_zero _
omit A ha hp in
theorem trdeg_of_surjective_eval_with_relation (y : complex_coordinate_condition D.n ℝ) : trdeg_of_independent_coordinate_polynomials (D := D) (D' := D) 1 y = y := by
  rw [trdeg_of_independent_coordinate_polynomials, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
omit A ha in
theorem analytic_estimate_of_homogeneous_cone (exists_polynomial_split_frame : RankedValueSpace.polynomial_valuation_condition_13) (e : RankedValueSpace.RationalMatrixAlgebraConditions D C p)
    (uniform_points_of_dehomogenization_2 : ∀ a ∈ e.𝒜 3, ∀ x : a.R →+* ResidueField e.w.V, ∃ x' : a.R →+* e.w.V, (residue e.w.V).comp x' = x) :
    GradedAnalyticSystem e.𝒢 e.𝔱 (e.𝒜 3) := by
  have exists_invariant_of_bounded_degree : ∀ {c a : AnalyticLocalSection e.w C e.s 3} {η g}, Over c a η g 1 → LocalAutomorphismCompatibility c a η := fun h x y E o =>
    let ⟨_, E', _, o', _⟩ := h.2.2.2 x y E o; ⟨E', trdeg_of_surjective_eval_with_relation y ▸ o'⟩
  have un : ∀ {h y}, PeriodIsogenyData e.w C (map (algebraMap ℤ _) h) y ↔ U C e.w h y := fun {h y} =>
    exists_congr fun i => and_congr_right fun _ => by rw [aeval_map_algebraMap]
  have ws : ∀ {h}, (∃ y, U C e.w h y) → ∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀, PeriodIsogenyData e.w C (map (algebraMap ℤ _) h) y := fun ⟨y, u⟩ =>
    ⟨y, ⟨u.elim fun _ c => c.1.1, (Pi.basisFun ℝ _).sum_repr (y - D.y₀) ▸ sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by simp [cartier_operator_of_perfect_field, Pi.single_apply, apply_ite]⟩)⟩, un.2 u⟩
  have admissible_polynomial_family_estimate : ∀ y, admissible_real_coordinates e.w C y → ∃ a ∈ e.𝒜 3, ∃ g ∈ e.𝒢, ∃ j x E, local_section_compatible a g j ∧ a.power_series_evaluation_condition x y E := fun y h => by
    obtain ⟨g, hg, x, E, o, m⟩ := e.matrix_specialization_of_nonzero_coord.2.2.2.local_orbit_comparison p hp.out e.fix.1 e.w y h
    obtain ⟨a, ha, j, x', q, -, -, on⟩ := e.integral_matrix_bound_data.analytic_matrix_criterion_1 g hg (x.codRestrict e.w.V m) y E o
    exact ⟨a, ha, g, hg, j, x', E, fun x y E o => ⟨E, (on x y E).1 o⟩, (on x' y E).2 (q.symm ▸ o)⟩
  refine ⟨e.integral_matrix_bound_data.all, fun a h => (e.integral_matrix_bound_data.phi _ a h).1, fun a h => (e.integral_matrix_bound_data.fn _ a h).imp fun _ => Exists.imp fun _ => And.left,
    e.integral_matrix_bound_data.eta _, e.integral_matrix_bound_data.fin 1 (Nat.coprime_one_left p), admissible_polynomial_family_estimate, fun k h h' a b c d => ?_,
    fun y y' i a b c => (e.weighted_monomial_mem.red y y').2 ⟨i, a, b, c⟩, fun a ha b hb x x' y E E' o o' => ?_, ?_, uniform_points_of_dehomogenization_2⟩
  · obtain ⟨_, α, -, -, -, -, u⟩ := e.weighted_monomial_mem.dense.1 k _ _ (a.map _) (b.map _) (ws c) (ws d)
    exact ⟨_, un.1 (by rwa [_root_.map_mul])⟩
  · obtain ⟨c, hc, η, η', _, _, _, v, v', -⟩ := e.integral_matrix_bound_data.meet _ a ha b hb x x' y E E' o o'
    exact ⟨c, hc, η, η', exists_invariant_of_bounded_degree v, exists_invariant_of_bounded_degree v'⟩
  obtain ⟨k, h, -, ⟨i, ch, -⟩, -⟩ := e.weighted_monomial_mem.symplectic_phase_eq.2
  obtain ⟨a, ha, g, hg, j, x, E, exists_uniform_exponent_for_matrix_coefficients, on⟩ := admissible_polynomial_family_estimate D.y₀ ⟨i, ch⟩
  haveI := (e.integral_matrix_bound_data.phi _ a ha).1
  haveI : CharP (a.R ⧸ Ideal.span {(p : a.R)}) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (quadratic_form_eq_neg_trace p a.R), period_domain_galois_compatibility])
  obtain ⟨φ, ⟨q, -⟩, -⟩ := exists_polynomial_split_frame p _ a.R a.t ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ a.exists_unique_adic_variable_lift a.R _ a.tendsto_of_completion_fixed (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => a.t i ^ p) fun i => by simp [frobenius_def]
  have affine_lie_morphism_of_torsion_fixed : Lift a φ := fun f => Ideal.Quotient.eq.1 (by simpa [frobenius_def] using DFunLike.congr_fun q f)
  have h1 : D.Hom D 1 := ⟨fun x => by simp, fun y hy => (congrArg (· ∈ D.X) (trdeg_of_surjective_eval_with_relation y)).mpr hy⟩
  have hk : WeightedPullbackData D D 1 1 := by
    refine ⟨one_pos, h1, 1, h1, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp
  obtain ⟨b, hb, η, c, x', φ', v, -, -, l', fl⟩ := e.integral_matrix_bound_data.can _ a ha φ x _ E affine_lie_morphism_of_torsion_fixed on
    (e.integral_matrix_bound_data.hs _ a ha φ 1 1 x E affine_lie_morphism_of_torsion_fixed (Nat.coprime_one_left p) hk ((trdeg_of_surjective_eval_with_relation _).symm ▸ on))
  obtain ⟨⟨n, hn⟩, t, -⟩ := e.weighted_monomial_mem.prime_power_move_estimate
  refine ⟨b, hb, g, hg, η.comp j, φ', e.δ, n, fun x y E o => (exists_invariant_of_bounded_degree v x y E o).elim fun _ => exists_uniform_exponent_for_matrix_coefficients _ _ _, l', hn, t, fun x y E o => ?_⟩
  obtain ⟨γ, hγ, -, _, E', -, o', -⟩ := e.integral_matrix_bound_data.ord b hb φ' l' fl x y E o
  have : trdeg_of_independent_coordinate_polynomials (D := D) (D' := D) (e.δ * pairing_condition_of_abs_det_le γ.1) y = trdeg_of_independent_coordinate_polynomials (D := D) (D' := D) e.δ (arithmeticAction_1 γ y) := by
    rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, arithmeticAction_1, mulVec_mulVec]
    congr 1
    ext i j
    simp [mul_apply]
  exact ⟨γ, hγ, E', this ▸ o'⟩

end finite_scale_index.IntegralExtensions.OrthogonalIdempotentDecomposition
