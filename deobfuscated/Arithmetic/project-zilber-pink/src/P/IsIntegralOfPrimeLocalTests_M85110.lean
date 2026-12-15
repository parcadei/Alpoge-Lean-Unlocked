import P.ExistsSectionDerivativeMatrix_M71544
import P.AevalPreservesCongruence_M95820
import P.ExistsUniformAdjointResidualBound_M70619

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.P
open Matrix Complex MvPolynomial Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.H
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound SL analytic_condition_on_polynomials analytic_mv_polynomial_condition conjugate_period_lattice_trans is_symm_congr conjugate_period_lattice_refl conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform eval_mem_weight_filtration eval_frobenius_scaling)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)
open scoped IntermediateField

theorem mem_algebraic_numbers_iff_1 {x : ℂ} : x ∈ Alg_100 ↔ is_dependent_over_set x := mem_algebraicClosure_iff
theorem algebraic_numbers_countable_3 : Countable Alg_100 := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraic_numbers_iff_1.1).to_subtype
theorem algebraic_of_etale_generators {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem algebraic_number_map_is_algebraic {x : ℂ} (h : IsAlgebraic Alg_100 x) : is_dependent_over_set x := algebraic_of_etale_generators h
theorem lift_intertwining_and_commutation {ζ a : ℂ} (h : a ∈ ℚ⟮ζ⟯) {σ : ℂ ≃+* ℂ} (e : σ ζ = ζ) : σ a = a :=
  (IntermediateField.adjoin_simple_le_iff (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q =>
    map_ratCast σ q)).2 e h
theorem exists_primitive_residue_multiple {S : Set ℂ} (f : S.Finite) (h : ∀ a ∈ S, is_dependent_over_set a) : ∃ ζ, IsIntegral ℤ ζ ∧ ∀ a ∈ S, a ∈ ℚ⟮ζ⟯ := by
  haveI := f.to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ S)
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))).exists_integral_multiple
  refine ⟨N • (t : ℂ), hN, fun a m => (?_ : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin _ _ m)⟩
  refine (IntermediateField.lift_top ℚ _).ge.trans ?_
  rw [← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
  have := div_mem (IntermediateField.mem_adjoin_simple_self ℚ (N • (t : ℂ))) (intCast_mem _ N)
  rwa [show N • (t : ℂ) / N = t from by rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 is_compatible_lie_extension)]] at this
theorem dependent_of_bounded_conjugates (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {z : ℂ} {B : ℝ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a, is_dependent_over_set a → σ a = a) → ‖σ z‖ ≤ B) : is_dependent_over_set z := by
  by_contra t
  obtain ⟨n, hn⟩ := exists_nat_gt (B + ‖z‖)
  obtain ⟨σ, a, b⟩ := (a2 Alg_100 algebraic_numbers_countable_3).1 1 ![z] ![n - z] (algebraicIndependent_iff_transcendental.2 fun q => t (algebraic_number_map_is_algebraic q))
    (algebraicIndependent_iff_transcendental.2 fun q => t (by simpa using (isAlgebraic_nat n).sub (algebraic_number_map_is_algebraic q)))
  have := h σ fun x m => a x (mem_algebraic_numbers_iff_1.2 m)
  have e := norm_sub_norm_le (n : ℂ) z
  rw [show σ z = n - z from b 0] at this
  rw [Complex.norm_natCast] at e
  linarith

theorem exists_adjoin_coeffs_of_valuation_cover (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {P : Type} (T : Subalgebra ℂ (P → ℂ)) (nz : ∀ f ∈ T, ∀ g ∈ T, f * g = 0 → f = 0 ∨ g = 0)
    (ρ : (ℂ ≃+* ℂ) → P → P → Prop) (lie_bracket_intertwining : ∀ σ, (∀ a, is_dependent_over_set a → σ a = a) → ∀ x', ∃ x, ρ σ x x') {R R' : P → ℂ} {𝓔 : Set (P → ℂ)}
    (hE : ∀ f ∈ 𝓔, f ∈ T ∧ ∀ σ x x', ρ σ x x' → f x' = σ (f x)) (m : R ∈ Algebra.adjoin ℂ 𝓔) (m' : R' ∈ Algebra.adjoin ℂ 𝓔)
    (e : R * R' ∈ Submonoid.closure 𝓔) (ne : R * R' ≠ 0) : ∃ z : ℂ, z ≠ 0 ∧ ∃ S : Set ℂ, S.Finite ∧ (∀ a ∈ S, is_dependent_over_set a) ∧
      ∀ σ, (∀ a ∈ S, σ a = a) → ∀ x x', ρ σ x x' → z * R x' = σ (z * R x) := by
  classical
  have cl : ∀ f ∈ Submonoid.closure 𝓔, f ∈ T ∧ ∀ σ x x', ρ σ x x' → f x' = σ (f x) := fun f h =>
    Submonoid.closure_induction hE ⟨one_mem _, fun σ _ _ _ => (map_one σ).symm⟩ (fun f g _ _ a b => ⟨mul_mem a.1 b.1,
      fun σ x x' r => by rw [Pi.mul_apply, Pi.mul_apply, a.2 σ x x' r, b.2 σ x x' r, map_mul]⟩) h
  obtain ⟨t, t1, t2⟩ := Submodule.mem_span_finite_of_mem_span ((Algebra.adjoin_eq_span ℂ 𝓔).le m)
  obtain ⟨t', h_loc_9356, h_loc_18714⟩ := Submodule.mem_span_finite_of_mem_span ((Algebra.adjoin_eq_span ℂ 𝓔).le m')
  obtain ⟨κ, i, hi, sp, li⟩ := exists_linearIndependent' ℂ (Subtype.val : ↥(t ∪ t') → P → ℂ)
  haveI := Fintype.ofInjective i hi
  have ce : ∀ j, (Subtype.val ∘ i) j ∈ Submonoid.closure 𝓔 := fun j => (Finset.mem_union.1 (i j).2).elim (@t1 _) (@h_loc_9356 _)
  generalize Subtype.val ∘ i = b at sp li ce
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (Submodule.span_mono
    (fun f h => Set.mem_range.2 ⟨⟨f, Finset.mem_union_left _ h⟩, rfl⟩) t2))
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (Submodule.span_mono
    (fun f h => Set.mem_range.2 ⟨⟨f, Finset.mem_union_right _ h⟩, rfl⟩) h_loc_18714))
  let L := Fintype.linearCombination ℂ b
  have matrix_height_and_paired_bounds : ∀ a x, L a x = ∑ j, a j * b j x := fun a x => Finset.sum_apply _ _ _
  have h_loc_12132 : ∀ σ x x', ρ σ x x' → ∀ a, L (σ ∘ a) x' = σ (L a x) := fun σ x x' h a => by
    simp only [matrix_height_and_paired_bounds, map_sum, map_mul, (cl _ (ce _)).2 σ x x' h, Function.comp]
  have LT : ∀ a, L a ∈ T := fun a => sum_mem fun j _ => T.smul_mem (cl _ (ce j)).1 _
  have h_loc_19327 : ∀ a ∈ Metric.sphere (0 : κ → ℂ) 1, L a ≠ 0 := fun a h z => by
    rw [show a = 0 from funext (Fintype.linearIndependent_iff.1 li a z)] at h
    simp at h
  change L r * L s ∈ _ at e
  change L r * L s ≠ 0 at ne
  generalize hE : L r * L s = E at e ne
  obtain ⟨n, hn⟩ := ((isCompact_sphere (0 : κ → ℂ) 1).prod (isCompact_sphere (0 : κ → ℂ) 1)).elim_directed_cover
    (fun n : ℕ => ⋃ x, {p | ‖E x‖ < n * ‖L p.1 x * L p.2 x‖}) (fun n => isOpen_iUnion fun x => isOpen_lt continuous_const (by
      simp only [matrix_height_and_paired_bounds]; fun_prop)) (fun p h => by
      obtain ⟨x, hx⟩ := Function.ne_iff.1 fun z => (nz _ (LT p.1) _ (LT p.2) z).elim (h_loc_19327 _ h.1) (h_loc_19327 _ h.2)
      obtain ⟨n, hn⟩ := exists_nat_gt (‖E x‖ / ‖L p.1 x * L p.2 x‖)
      exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨x, (div_lt_iff₀ (norm_pos_iff.2 hx)).1 hn⟩⟩)
    (directed_of_isDirected_le fun n n' h => Set.iUnion_mono fun x p q => 
      lt_of_lt_of_le q (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (norm_nonneg _)))
  have norm_sq_mul_pow_le_sum_of_squares : ∀ a a', L a * L a' = E → ‖a‖ * ‖a'‖ ≤ n := fun a a' h => by
    have a0 : ‖a‖ ≠ 0 := fun z => ne (by rw [← h, norm_eq_zero.1 z, map_zero, zero_mul])
    have a1 : ‖a'‖ ≠ 0 := fun z => ne (by rw [← h, norm_eq_zero.1 z, map_zero, mul_zero])
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (@hn ((‖a‖ : ℂ)⁻¹ • a, (‖a'‖ : ℂ)⁻¹ • a') ⟨by simp [norm_smul, a0], by simp [norm_smul, a1]⟩)
    replace hx : ‖E x‖ < n * ‖L ((‖a‖ : ℂ)⁻¹ • a) x * L ((‖a'‖ : ℂ)⁻¹ • a') x‖ := hx
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_mul_smul_comm, show L a x * L a' x = E x from congrFun h x,
      norm_smul, ← mul_inv, norm_inv, norm_mul, norm_real, norm_real, norm_norm, norm_norm, ← mul_assoc] at hx
    have := lt_of_mul_lt_mul_right ((one_mul _).trans_lt hx) (norm_nonneg _)
    exact ((lt_mul_inv_iff₀ (by positivity)).1 this).le.trans' (one_mul _).ge
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (show s ≠ 0 from fun z => ne (by rw [← hE, z, map_zero, mul_zero]))
  refine ⟨s j, hj, _, Set.finite_range (s j • r), Set.forall_mem_range.2 fun l => dependent_of_bounded_conjugates a2 (B := n) fun σ h => ?_,
    fun σ h x x' q => ?_⟩
  · refine le_trans ?_ (norm_sq_mul_pow_le_sum_of_squares (σ ∘ r) (σ ∘ s) (funext fun x' => ?_))
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, mul_comm]
      exact mul_le_mul (norm_le_pi_norm (σ ∘ r) l) (norm_le_pi_norm (σ ∘ s) j) (norm_nonneg _) (norm_nonneg _)
    · obtain ⟨x, q⟩ := lie_bracket_intertwining σ h x'
      rw [Pi.mul_apply, h_loc_12132 σ x x' q, h_loc_12132 σ x x' q, ← map_mul, (cl _ e).2 σ x x' q, ← hE]; rfl
  · have := h_loc_12132 σ x x' q (s j • r)
    rwa [show σ ∘ (s j • r) = s j • r from funext fun l => h _ ⟨l, rfl⟩, map_smul] at this

theorem coordinate_factor_identity {ι : Type} {σ : ℂ ≃+* ℂ} {a b : ι → ℂ} (h : ∀ I J, σ (a I) * b J = σ (a J) * b I) {I : ι} (z : a I ≠ 0) {r : ℂ}
    (e : b I = r * σ (a I)) (J : ι) : b J = r * σ (a J) :=
  mul_left_cancel₀ ((map_ne_zero σ).2 z) (by rw [h, e]; ring)

variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (c : HomogeneousConePresentation D) {k M : ℕ}
def coordinate_field_condition_matrix (M : ℕ) (i : Fin (C.r M)) (x : complex_coordinate_condition D.n ℝ) : ℂ := C.θ M x i
def Sc (M : ℕ) (σ : ℂ ≃+* ℂ) (x x' : complex_coordinate_condition D.n ℝ) (s r : ℂ) : Prop := s ≠ 0 ∧ r ≠ 0 ∧ (∀ i, coordinate_field_condition_matrix C M i x' = s * σ (coordinate_field_condition_matrix C M i x)) ∧
  ∀ I, exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I) x' = r * σ (exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I) x)
theorem minimal_relation_of_independent_eval (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) : ∀ f ∈ intertwining_condition D, ∀ f' ∈ intertwining_condition D, (∀ x ∈ D.X, f x * f' x = 0) → (∀ x ∈ D.X, f x = 0) ∨ ∀ x ∈ D.X, f' x = 0 := by
  have ir := (count_le_succ_height_mul_pi D ⊤ _ analytic_on_complex_ball.complex_intermediate_field_bound.exists_spanning_field_generators).2.2.2.2.2.2.2.1
  rw [show D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀ = D.X from Set.ext fun y => and_iff_left (analytic_on_complex_ball.complex_intermediate_field_bound.mem_derivation_residue_set_top.ge trivial)] at ir
  exact fun f a f' b => ir f f' a.1 b.1
theorem adjoin_generator_comparison (p : 0 < M) (d : 3 ∣ M) {σ : ℂ ≃+* ℂ} (e : σ (C.ζ M) = C.ζ M) : ∀ x' ∈ D.X, ∃ x, C.conjugate_orbit_condition σ 1 M x x' := fun x' h => by
  obtain ⟨x, u', a, b⟩ := (C.ex M σ.symm p d (σ.symm_apply_eq.2 e.symm)).1 x' h
  obtain ⟨u, a', b'⟩ := C.inv _ _ _ _ a
  have := conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := u M)) b
  rw [mul_one] at this
  exact ⟨x, u, a', conjugate_period_lattice_trans (is_symm_congr this) (b' M p)⟩
theorem scaled_from_cols_weight_le (wz : analytic_mv_polynomial_condition) (analytic_comparison_of_trace : analytic_condition_on_polynomials) (p : 0 < M) (d : 3 ∣ M) (w : RationalBoxApproximation.DifferentialHeightData D M (C.θ M) k) {σ : ℂ ≃+* ℂ} (e : σ (C.ζ M) = C.ζ M)
    {x x' : complex_coordinate_condition D.n ℝ} (h : C.conjugate_orbit_condition σ 1 M x x') : ∃ s r, Sc C c M σ x x' s r := by
  obtain ⟨u, m, g⟩ := h
  obtain ⟨hx, hx', s, s0, hs⟩ := (C.ex M σ p d e).2 x x' u m g
  have J := analytic_comparison_of_trace D C c σ x x' u M k _ (coordinate_field_condition_matrix C M) (coordinate_field_condition_matrix C M) p d m (fun i => ⟨coordinate_decomposition w i, coordinate_decomposition w i⟩) fun y y' ⟨v, a, b⟩ =>
    ((C.ex M σ p d e).2 y y' v a (conjugate_period_lattice_trans b g)).2.2
  obtain ⟨I, hI⟩ := (wz D M _ _ _ p d (C.base M p d).1 c x hx).2
  obtain ⟨I', hI'⟩ := (wz D M _ _ _ p d (C.base M p d).1 c x' hx').2
  have := coordinate_factor_identity J hI (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
  exact ⟨s, _, s0, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), congrFun hs, this⟩

theorem analytic_independence_of_injective_derivative (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (wo : holds_after_finite_extension.analytic_regularity_3) (wz : analytic_mv_polynomial_condition) (analytic_comparison_of_trace : analytic_condition_on_polynomials) (p : 0 < M) (d : 3 ∣ M) (w : RationalBoxApproximation.DifferentialHeightData D M (C.θ M) k) :
    ∃ ζ z : ℂ, IsIntegral ℤ ζ ∧ C.ζ M ∈ ℚ⟮ζ⟯ ∧ z ≠ 0 ∧ ∀ σ x x', σ ζ = ζ → C.conjugate_orbit_condition σ 1 M x x' →
      ∃ s r, Sc C c M σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨B, al⟩ := C.base M p d
  have S := @scaled_from_cols_weight_le D C c k M wz analytic_comparison_of_trace p d w
  have witt_linear_map := fun I => tripotent_decomposition_auxiliary c wo (F := coordinate_field_condition_matrix C M ∘ I) fun _ => coordinate_decomposition w _
  choose R r1 r2 using fun I => (w.2 _ _).1 (tripotent_decomposition_pow (witt_linear_map I) k)
  replace r2 : ∀ I, ∀ x ∈ D.X, eval (C.θ M x) (R I) = exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I) x ^ k := fun I x h => (r2 I x h).symm
  replace witt_linear_map : ∀ I, exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I) ∈ intertwining_condition D := fun I => (witt_linear_map I).1
  replace wz : ∀ x ∈ D.X, ∃ I, exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I) x ≠ 0 := fun x h => (wz D M _ _ _ p d B c x h).2
  have exists_common_period_mod_ideal : ∀ i, coordinate_field_condition_matrix C M i ∈ intertwining_condition D := B.integral_of_derivation_valuation_bounds
  generalize (c.N + 1) * k + 1 = j at r1 ⊢
  obtain ⟨i₀, h0⟩ : ∃ i, coordinate_field_condition_matrix C M i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ exists_bounded_polynomial_coefficients)
  obtain ⟨T, hT, h1⟩ := B.model.exists_bounded_eliminant_of_invariant_family _ exists_bounded_polynomial_coefficients
  obtain ⟨I₀, h2⟩ := wz _ exists_bounded_polynomial_coefficients
  obtain ⟨m, hm⟩ : X i₀ * ∏ i ∈ T, X i ∈ (Ideal.span ({P : MvPolynomial _ ℂ | ∃ e, P.IsHomogeneous e ∧
      ∀ x ∈ D.X, eval (C.θ M x) P = 0} ∪ Set.range R)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_span]
    intro v wed_100
    by_contra q
    simp only [map_mul, map_prod, aeval_X] at q
    obtain ⟨x, hx, s, s0, rfl⟩ := B.model.image v (fun z => q (by rw [z]; simp)) ⟨T, hT, right_ne_zero_of_mul q⟩
      fun e P a b => wed_100 P (.inl ⟨e, a, b⟩)
    obtain ⟨I, hI⟩ := wz x hx
    have : eval (s • C.θ M x) (R I) = 0 := wed_100 _ (.inr ⟨I, rfl⟩)
    rw [BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (r1 I), r2 I x hx] at this
    exact mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ hI) this
  let P := {x // x ∈ D.X ∧ coordinate_field_condition_matrix C M i₀ x ≠ 0 ∧ exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I₀) x ≠ 0}
  let u : Fin (C.r M) → P → ℂ := fun i x => coordinate_field_condition_matrix C M i x / coordinate_field_condition_matrix C M i₀ x
  let ρ : _ → P → ℂ := fun I x => exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I) x / exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I₀) x
  let 𝓣 : Subalgebra ℂ (P → ℂ) :=
    { carrier := {φ | ∃ g ∈ intertwining_condition D, ∃ h ∈ intertwining_condition D, ∀ x : P, g x ≠ 0 ∧ φ x = h x / g x}
      mul_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, a', _, b', e'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x =>
        ⟨mul_ne_zero (e x).1 (e' x).1, by rw [Pi.mul_apply, (e x).2, (e' x).2, div_mul_div_comm]; rfl⟩⟩
      add_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, a', _, b', e'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem a b'), fun x =>
        ⟨mul_ne_zero (e x).1 (e' x).1, by rw [Pi.add_apply, (e x).2, (e' x).2, div_add_div _ _ (e x).1 (e' x).1]; rfl⟩⟩
      algebraMap_mem' := fun r => ⟨1, one_mem _, _, (intertwining_condition D).algebraMap_mem r, fun x => ⟨one_ne_zero, (div_one _).symm⟩⟩ }
  have kill : ∀ f ∈ intertwining_condition D, (∀ x : P, f x = 0) → ∀ x ∈ D.X, f x = 0 := fun f a b =>
    (minimal_relation_of_independent_eval count_le_succ_height_mul_pi f a _ (mul_mem (exists_common_period_mod_ideal i₀) (witt_linear_map I₀)) fun x hx => mul_eq_zero.2 (or_iff_not_imp_right.2 fun q =>
      b ⟨x, hx, mul_ne_zero_iff.1 q⟩)).resolve_right fun q => mul_ne_zero h0 h2 (q _ exists_bounded_polynomial_coefficients)
  have valuation_eq_of_uniformization : ∀ (x : P) e (Q : MvPolynomial _ ℂ), Q.IsHomogeneous e →
      eval (fun i => u i x) Q = eval (C.θ M x) Q / coordinate_field_condition_matrix C M i₀ x ^ e := fun x e Q h => by
    rw [show (fun i => u i x) = (coordinate_field_condition_matrix C M i₀ x)⁻¹ • C.θ M x from funext fun _ => div_eq_inv_mul _ _, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul h, inv_pow,
      div_eq_inv_mul]
  have prime_condition_of_exponent_one := fun (x : P) I => (valuation_eq_of_uniformization x j _ (r1 I)).trans (congrArg (· / _) (r2 I x x.2.1))
  have ev : ∀ Q, (fun x : P => eval (fun i => u i x) Q) ∈ Algebra.adjoin ℂ (Set.range u ∪ Set.range ρ) :=
    eval_mem_weight_filtration fun i => Algebra.subset_adjoin (.inl ⟨i, rfl⟩)
  have exists_monic_division_degree_bound : (fun x : P => eval (fun i => u i x) ((X i₀ * ∏ i ∈ T, X i) ^ m) / eval (fun i => u i x) (R I₀)) ∈
      Algebra.adjoin ℂ (Set.range u ∪ Set.range ρ) := by
    generalize (X i₀ * ∏ i ∈ T, X i : MvPolynomial _ ℂ) ^ m = Q at hm
    induction hm using Submodule.span_induction with
    | mem Q h =>
      rcases h with ⟨e, a, b⟩ | ⟨I, rfl⟩
      · simp only [valuation_eq_of_uniformization _ e Q a, fun x : P => b x x.2.1, zero_div]; exact zero_mem _
      · simp only [prime_condition_of_exponent_one, fun x : P => div_div_div_cancel_right₀ (pow_ne_zero j x.2.2.1), ← div_pow]
        exact _root_.pow_mem (Algebra.subset_adjoin (.inr ⟨I, rfl⟩)) k
    | zero => simp only [map_zero, zero_div]; exact zero_mem _
    | add Q Q' _ _ a b => simp only [map_add, add_div]; exact add_mem a b
    | smul a Q _ b => simp only [smul_eq_mul, map_mul, mul_div_assoc]; exact mul_mem (ev a) b
  have pr : ((fun x : P => eval (fun i => u i x) (R I₀)) * fun x : P => eval (fun i => u i x) ((X i₀ * ∏ i ∈ T, X i) ^ m) /
      eval (fun i => u i x) (R I₀)) = (u i₀ * ∏ i ∈ T, u i) ^ m := funext fun x => by
    rw [Pi.mul_apply, mul_div_cancel₀ _ ((prime_condition_of_exponent_one x I₀).trans_ne (div_ne_zero (pow_ne_zero _ x.2.2.2) (pow_ne_zero _ x.2.2.1)))]
    simp only [map_pow, map_mul, map_prod, eval_X, Pi.pow_apply, Pi.mul_apply, Finset.prod_apply]
  have bilinear_operation_bound : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ x' : P, ∃ x : P, σ (C.ζ M) = C.ζ M ∧ C.conjugate_orbit_condition σ 1 M x x' := fun σ e x' => by
    obtain ⟨x, h⟩ := adjoin_generator_comparison C p d e _ x'.2.1
    obtain ⟨s, r, -, -, a, b⟩ := S e h
    exact ⟨⟨x, (C.wf _ _ _ _ h.choose_spec.1).1, (map_ne_zero σ).1 (right_ne_zero_of_mul ((a _).symm.trans_ne x'.2.2.1)),
      (map_ne_zero σ).1 (right_ne_zero_of_mul ((b _).symm.trans_ne x'.2.2.2))⟩, e, h⟩
  obtain ⟨z, z0, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := exists_adjoin_coeffs_of_valuation_cover a2 𝓣 (fun f ⟨g, _, h, b, e⟩ f' ⟨g', _, h', b', e'⟩ q => (minimal_relation_of_independent_eval count_le_succ_height_mul_pi h b h' b'
      (kill _ (mul_mem b b') fun x => by
        have := congrFun q x
        rw [Pi.mul_apply, (e x).2, (e' x).2, div_mul_div_comm] at this
        exact (div_eq_zero_iff.1 this).resolve_right (mul_ne_zero (e x).1 (e' x).1))).imp
      (fun q => funext fun x => by rw [(e x).2, q _ x.2.1, zero_div]; rfl) fun q => funext fun x => by
        rw [(e' x).2, q _ x.2.1, zero_div]; rfl) _ (fun σ h => bilinear_operation_bound σ (h _ al)) (by
      rintro _ (⟨i, rfl⟩ | ⟨I, rfl⟩)
      · refine ⟨⟨_, exists_common_period_mod_ideal i₀, _, exists_common_period_mod_ideal i, fun x => ⟨x.2.2.1, rfl⟩⟩, fun σ x x' h => ?_⟩
        obtain ⟨s, r, s0, -, a, -⟩ := S h.1 h.2
        simp only [u, a, map_div₀, mul_div_mul_left _ _ s0]
      · refine ⟨⟨_, witt_linear_map I₀, _, witt_linear_map I, fun x => ⟨x.2.2.2, rfl⟩⟩, fun σ x x' h => ?_⟩
        obtain ⟨s, r, -, tendsto_inv_pow_at_top_zero, -, a⟩ := S h.1 h.2
        simp only [ρ, a, map_div₀, mul_div_mul_left _ _ tendsto_inv_pow_at_top_zero]) (ev (R I₀)) exists_monic_division_degree_bound
    (pr ▸ _root_.pow_mem (mul_mem (Submonoid.subset_closure (.inl ⟨_, rfl⟩)) (prod_mem fun i _ =>
      Submonoid.subset_closure (.inl ⟨_, rfl⟩))) m) (pr ▸ Function.ne_iff.2 ⟨⟨_, exists_bounded_polynomial_coefficients, h0, h2⟩, pow_ne_zero m
        (mul_ne_zero (div_ne_zero h0 h0) ((Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 h1 i hi) h0)))⟩)
  obtain ⟨ζ, ist_101, ite_101⟩ := exists_primitive_residue_multiple (map_zeta_ratio_inv_action.insert (C.ζ M)) (Set.forall_mem_insert.2 ⟨al, determinant_product_equations_of_fintype⟩)
  refine ⟨ζ, z, ist_101, ite_101 _ (.inl rfl), z0, fun σ x x' e h => ?_⟩
  have e' := lift_intertwining_and_commutation (ite_101 _ (.inl rfl)) e
  have key : ∀ y y' s r, C.conjugate_orbit_condition σ 1 M y y' → Sc C c M σ y y' s r → ∀ I, z * eval (C.θ M y') (R I) - σ z * eval (C.θ M y')
      (map (σ : ℂ →+* ℂ) (R I)) = (z * r ^ k - σ z * s ^ j) * σ (exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C M ∘ I) y) ^ k := fun y y' s r ⟨_, h, _⟩ a I => by
    rw [r2 I _ (C.wf _ _ _ _ h).2.1, a.2.2.2, show C.θ M y' = s • fun i => σ (C.θ M y i) from funext a.2.2.1,
      BoundedIntegralSolution.homogeneous_ideal_vanishes_smul ((r1 I).map _), ← eval_frobenius_scaling, r2 I _ (C.wf _ _ _ _ h).1, map_pow]
    ring
  obtain ⟨s, r, a⟩ := S e' h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ := wz x hx
  refine ⟨s, r, a, sub_eq_zero.1 ((mul_eq_zero.1 ((key x x' s r h a I).symm.trans (kill _ (sub_mem ((intertwining_condition D).smul_mem
    (eval_mem_weight_filtration exists_common_period_mod_ideal (R I)) z) ((intertwining_condition D).smul_mem (eval_mem_weight_filtration exists_common_period_mod_ideal (map (σ : ℂ →+* ℂ) (R I))) (σ z))) (fun y' => ?_) x' hx'))).resolve_right
      (pow_ne_zero _ ((map_ne_zero σ).2 hI)))⟩
  obtain ⟨y, h⟩ := bilinear_operation_bound σ e' y'
  obtain ⟨s, r, a⟩ := S e' h.2
  have := unit_equation_ratio_height_le σ (fun a m => lift_intertwining_and_commutation (ite_101 a (.inr m)) e) y y' h
  have n1 := (map_ne_zero σ).2 y.2.2.1
  have power_growth_estimate_of_le_pow := (map_ne_zero σ).2 y.2.2.2
  have polynomial_bound_by_sixth_power := a.1
  simp only [prime_condition_of_exponent_one, a.2.2.1, a.2.2.2, map_mul, map_div₀, map_pow, mul_pow] at this
  refine (key y y' s r h.2 a I).trans (mul_eq_zero_of_left (sub_eq_zero.2 ?_) _)
  field_simp at this
  linear_combination this

theorem complex_cancellation {n k : ℕ} {s s' r r' A B t z z' : ℂ} (s0 : s ≠ 0) (s1 : s' ≠ 0) (a0 : A ≠ 0) (exi_122 : B ≠ 0) (z0 : z' ≠ 0)
    (a : z * r ^ k = z' * s ^ (n * k + 1)) (b : z * r' ^ k = z' * s' ^ (n * k + 1)) (e : t = s' * A ^ k / B ^ k)
    (h : s ^ n * (r' / B ^ (n * k + 1)) = t ^ n * r / A ^ (n * k + 1)) : t = s := by
  have h1 : s ^ n * r' * A = s' ^ n * r * B := by
    rw [e, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k, pow_succ, pow_succ] at h
    field_simp at h
    linear_combination h
  have h2 := congrArg (z * · ^ k) h1
  simp only [mul_pow, ← pow_mul] at h2
  rw [e, div_eq_iff (pow_ne_zero _ exi_122)]
  refine mul_left_cancel₀ (mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (n * k) s0) (pow_ne_zero (n * k) s1))) ?_
  linear_combination h2 - s ^ (n * k) * A ^ k * b + s' ^ (n * k) * B ^ k * a

omit C c in
theorem exists_simultaneous_valuation_decomposition (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : smooth_continuity_condition_2) (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (wo : holds_after_finite_extension.analytic_regularity_3) (wz : analytic_mv_polynomial_condition) (analytic_comparison_of_trace : analytic_condition_on_polynomials)
    (sl : SL) : hypersurface_data := fun D C c k w => by
  obtain ⟨ζ, z, ist_101, ite_101, z0, H⟩ := analytic_independence_of_injective_derivative C c a2 count_le_succ_height_mul_pi wo wz analytic_comparison_of_trace three_pos dvd_rfl w
  refine ⟨ζ, z, ⟨ist_101, ite_101⟩, z0, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.GaloisLevelCompatibility σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := exists_orthogonal_decomposition c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := exists_orthogonal_decomposition c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * M := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * M := (d₁.mul_right _).mul_right _
  have f₀ : ∀ i, D.OrthogonalTripotentDecomposition (M₁ * M₂ * M) k (exists_rational_intertwiner_of_weight_vanishing C i) := fun i => tripotent_decomposition_transfer lv d₃ (coordinate_decomposition w i)
  replace f₁ := fun i => tripotent_decomposition_transfer lv ((dvd_mul_right M₁ M₂).mul_right M) (f₁ i)
  replace f₂ := fun i => tripotent_decomposition_transfer lv ((dvd_mul_left M₂ M₁).mul_right M) (f₂ i)
  have J : ∀ x x', C.conjugate_orbit_condition σ u M x x' → ∀ w (ι : Type) (F F' : ι → complex_coordinate_condition D.n ℝ → ℂ), 
      (∀ i, D.OrthogonalTripotentDecomposition (M₁ * M₂ * M) w (F i) ∧ D.OrthogonalTripotentDecomposition (M₁ * M₂ * M) w (F' i)) →
      (∀ x x', C.conjugate_orbit_condition σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, F' i x' = s * σ (F i x)) → ∀ I J : Fin (c.N + 1) → ι,
        σ (exists_auxiliary_polynomial_degree_bound c (F ∘ I) x) * exists_auxiliary_polynomial_degree_bound c (F' ∘ J) x' = σ (exists_auxiliary_polynomial_degree_bound c (F ∘ J) x) * exists_auxiliary_polynomial_degree_bound c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    analytic_comparison_of_trace D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', conjugate_period_lattice_trans g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (automorphy_factor_ne_zero_of_iso cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (aeval_preserves_congruence D α x) (aeval_preserves_congruence D β x') s r → ∀ i, sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C i) x' =
      s * σ (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x) ^ k / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) x' ^ k * σ (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [sq_le_sum_norm_pow_sq, sq_le_sum_norm_pow_sq, show exists_rational_intertwiner_of_weight_vanishing C i (aeval_preserves_congruence D β x') = s * σ (exists_rational_intertwiner_of_weight_vanishing C i (aeval_preserves_congruence D α x)) from q.2.2.1 i, map_div₀, map_pow]
    field_simp
  have exists_symplectic_action_with_shift : ∀ x x', C.conjugate_orbit_condition σ u M x x' → ∃ s r, (Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1)) ∧
      ∀ i, sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C i) x' = s * σ (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) x) := fun x x' m => by
    obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ m.choose_spec.1
    obtain ⟨s, r, q, q'⟩ := H _ _ _ m.choose_spec.1
    obtain ⟨s₁, r₁, q₁, q₁'⟩ := H _ _ _ (U x x' m).choose_spec
    obtain ⟨i, hi⟩ : ∃ i, exists_rational_intertwiner_of_weight_vanishing C i x ≠ 0 := Function.ne_iff.1 (B.model.ne x hx)
    obtain ⟨j, hj⟩ : ∃ i, exists_rational_intertwiner_of_weight_vanishing C i (aeval_preserves_congruence D α x) ≠ 0 := Function.ne_iff.1 (B.model.ne _ (ordered_iso_apply_mem a hx))
    obtain ⟨I, hI⟩ := wz _ (ordered_iso_apply_mem a hx)
    obtain ⟨I', hI'⟩ := wz x hx
    have E := J x x' m (k + k) _ (fun (p : _ × _) x => exists_rational_intertwiner_of_weight_vanishing C p.1 x * sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C p.2) x)
      (fun p x => exists_rational_intertwiner_of_weight_vanishing C p.1 x * sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C p.2) x) (fun p => ⟨tripotent_decomposition_mul (f₀ _) (f₁ _), tripotent_decomposition_mul (f₀ _) (f₂ _)⟩) (fun y y' m => by
        obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m.choose_spec.1
        obtain ⟨s, r, q, -⟩ := H _ _ _ m.choose_spec.1
        obtain ⟨s₁, r₁, q₁, -⟩ := H _ _ _ (U y y' m).choose_spec
        exact ⟨_, mul_ne_zero q.1 (div_ne_zero (mul_ne_zero q₁.1 (pow_ne_zero k (n y hy))) (pow_ne_zero k (automorphy_factor_ne_zero_of_iso cn b hy'))),
          fun p => by rw [T y hy y' _ _ q₁, show exists_rational_intertwiner_of_weight_vanishing C p.1 y' = s * σ (exists_rational_intertwiner_of_weight_vanishing C p.1 y) from q.2.2.1 _, map_mul, mul_mul_mul_comm]⟩)
      (fun l => (I' l, j)) fun l => (i, I l)
    have tez_100 : ∀ γ, (∀ i, D.DifferentiablePointGerm (sq_le_sum_norm_pow_sq γ k (exists_rational_intertwiner_of_weight_vanishing C i))) → D.OrderedFamilyIso D γ → ∀ y ∈ D.X,
        exists_auxiliary_polynomial_degree_bound c ((fun (p : _ × _) x => exists_rational_intertwiner_of_weight_vanishing C p.1 x * sq_le_sum_norm_pow_sq γ k (exists_rational_intertwiner_of_weight_vanishing C p.2) x) ∘ fun l => (I' l, j)) y =
          sq_le_sum_norm_pow_sq γ k (exists_rational_intertwiner_of_weight_vanishing C j) y ^ (c.N + 1) * exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I') y ∧
        exists_auxiliary_polynomial_degree_bound c ((fun (p : _ × _) x => exists_rational_intertwiner_of_weight_vanishing C p.1 x * sq_le_sum_norm_pow_sq γ k (exists_rational_intertwiner_of_weight_vanishing C p.2) x) ∘ fun l => (i, I l)) y = coordinate_field_condition_matrix C 3 i y ^ (c.N + 1) *
          (exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) (aeval_preserves_congruence D γ y) / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
      ⟨(auxiliary_degree_bound_congr c (fun _ _ _ => mul_comm _ _) h).trans (det_scaled_derivations c hc ce cn (F := exists_rational_intertwiner_of_weight_vanishing C ∘ I') h (o j) fun _ => (f₀ _).1.1),
        (det_scaled_derivations c hc ce cn (F := fun l => sq_le_sum_norm_pow_sq γ k (exists_rational_intertwiner_of_weight_vanishing C (I l))) h (f₀ i).1.1 fun _ => o _).trans
          (congrArg _ (auxiliary_polynomial_norm_bound c hc ce cn (F := exists_rational_intertwiner_of_weight_vanishing C ∘ I) g h fun _ => (f₀ _).1.1))⟩
    obtain ⟨e1, e2⟩ := tez_100 α (fun i => (f₁ i).1.1) a x hx
    obtain ⟨spe_100, finite_prime_condition_of_max_valuation_diff⟩ := tez_100 β (fun i => (f₂ i).1.1) b x' hx'
    rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, T x hx x' _ _ q₁, q.2.2.1, q.2.2.2, q₁.2.2.2] at E
    refine ⟨s, r, ⟨q, q'⟩, fun l => (T x hx x' _ _ q₁ l).trans (congrArg (· * _) (complex_cancellation q.1 q₁.1 (n x hx) (automorphy_factor_ne_zero_of_iso cn b hx')
      ((map_ne_zero σ).2 z0) q' q₁' rfl (mul_left_cancel₀ ((map_ne_zero σ).2 (mul_ne_zero (mul_ne_zero hI hI') (pow_ne_zero
        (c.N + 1) (mul_ne_zero hi (div_ne_zero hj (pow_ne_zero k (automorphy_factor_ne_zero_of_iso cn a hx))))))) ?_)))⟩
    generalize s₁ * σ (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x) ^ k / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) x' ^ k = t at E ⊢
    change σ (exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) (aeval_preserves_congruence D α x) * exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I') x * (coordinate_field_condition_matrix C 3 i x * sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C j) x) ^ (c.N + 1)) * _ =
      σ (exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) (aeval_preserves_congruence D α x) * exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I') x * (coordinate_field_condition_matrix C 3 i x * sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C j) x) ^ (c.N + 1)) * _
    simp only [map_mul, map_pow, map_div₀, mul_pow] at E ⊢
    linear_combination E
  intro x x' m
  obtain ⟨s, r, ⟨q, q'⟩, t⟩ := exists_symplectic_action_with_shift x x' m
  obtain ⟨I, hI⟩ := wz x (C.wf _ _ _ _ m.choose_spec.1).1
  have E := coordinate_factor_identity (J x x' m k _ (Sum.elim (exists_rational_intertwiner_of_weight_vanishing C) fun i => sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i)) (Sum.elim (exists_rational_intertwiner_of_weight_vanishing C) fun i => sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C i))
    (Sum.rec (fun i => ⟨f₀ i, f₀ i⟩) fun i => ⟨f₁ i, f₂ i⟩) fun y y' m =>
      let ⟨s, _, q, t⟩ := exists_symplectic_action_with_shift y y' m; ⟨s, q.1.1, Sum.rec q.1.2.2.1 t⟩) (I := .inl ∘ I) hI (q.2.2.2 I)
  refine ⟨s, q.1, fun i => ⟨q.2.2.1 i, t i⟩, fun a => ?_⟩
  have e1 := E (Function.update (.inl ∘ a.1) a.2.1 (.inr a.2.2))
  simp only [Function.comp_update] at e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w.1.ne'
  rw [map_polynomial_family_comp, map_polynomial_family_comp, show exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) x' = r * σ (exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) x) from q.2.2.2 _, show exists_auxiliary_polynomial_degree_bound c (Function.update (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) a.2.1
    (sq_le_sum_norm_pow_sq β (k + 1) (exists_rational_intertwiner_of_weight_vanishing C a.2.2))) x' = r * σ (exists_auxiliary_polynomial_degree_bound c (Function.update (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) a.2.1 (sq_le_sum_norm_pow_sq α (k + 1) (exists_rational_intertwiner_of_weight_vanishing C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

omit C c in
theorem isi_100 (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (wz : analytic_mv_polynomial_condition) (pc : fib_100.joint_weight_filtration) (hk : fib_100.siegel_uniformization_of_galois_compatibility) (g : hypersurface_data) : matrix_descent_1 :=
    fun D C k coordinate_bound_of_growth => by
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k₀, w⟩ : ∃ k, RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k := B.full
  obtain ⟨ζ, z, ist_101, -, H⟩ := g D C c k₀ w
  have transfer_of_algebraic_independent_images : ∀ γ x, D.automorphy_factor_pow_ne_zero_and_continuous γ x ^ k = D.automorphy_factor_pow_ne_zero_and_continuous γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ x ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ x ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((coordinate_bound_of_growth i).2 γ a x b).symm.trans ((coordinate_decomposition w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, exists_rational_intertwiner_of_weight_vanishing C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ exists_bounded_polynomial_coefficients)
    obtain ⟨I, hI⟩ : ∃ I, exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ exists_bounded_polynomial_coefficients).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, exists_rational_intertwiner_of_weight_vanishing C i₀ x ^ d * exists_rational_intertwiner_of_weight_vanishing C i x = a := fun i => by
      have f := tripotent_decomposition_mul (tripotent_decomposition_pow (coordinate_decomposition w i₀) d) (coordinate_decomposition w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← local_parameter, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), BoundedIntegralSolution.homogeneous_ideal_vanishes_smul a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((det_scaled_derivations c hc ce cn (F := exists_rational_intertwiner_of_weight_vanishing C ∘ I) exists_bounded_polynomial_coefficients
      (tripotent_decomposition_pow (coordinate_decomposition w i₀) d).1.1 fun _ => (coordinate_decomposition w _).1.1).symm.trans ((auxiliary_degree_bound_congr c (F' := fun l _ => a (I l)) (fun l => ha _)
        exists_bounded_polynomial_coefficients).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := exists_fraction_of_adjoin_eq c hc ce exists_bounded_polynomial_coefficients
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.exi_101 D.y₀)ᵀ * scaled_mul_mem_filtration D.L ℂ * 1 = 0 := exists_endomorphism_of_transcendence_basis fun u v => by
      rw [← holds_after_finite_extension.AnalyticContinuation_1.pairing_matrix_transform, ← holds_after_finite_extension.AnalyticContinuation_1.pairing_projection_adjoint, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (det_is_unit_1 (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, e2]
  refine ⟨ζ, ist_101.1.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (fib_100.graded_matrix_ring C) (fib_100.graded_matrix_ring C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, exists_uniform_adjoint_residual_bound⟩ := C.inv _ _ _ _ m
  have c1 : fib_100.representation_sequence_condition u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : fib_100.representation_sequence_condition v := (C.wf _ _ _ _ m').2.2.2.1
  have := fib_100.map_ad_mul_transform (v := fun _ => 1) fun N p => fib_100.reverse_mul_congruent_one (exists_uniform_adjoint_residual_bound N p)
  rw [fib_100.surjective_intertwiner_comp_automorphism, fib_100.assemble_one_eq_one] at this
  obtain rfl : β = β' := fib_100.rational_matrix_cast_injective (by
    rw [← mul_one (fib_100.map_mod_principal β), ← this, ← mul_assoc, ← (fib_100.scaled_compatibility_iff_intertwines c1 c2).1 l, (fib_100.scaled_compatibility_iff_intertwines c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, conjugate_period_lattice_refl⟩
  rw [transfer_of_algebraic_independent_images, transfer_of_algebraic_independent_images, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end finite_scale_index.weight_submonoid.P
