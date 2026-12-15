import P.IntegralFieldRealization_M64320
import P.LocalCongruenceOfIntertwining_M77392
import P.MatrixMeasureMulLe_M94434
import P.LeExpandedBoundOfLevelLe_M87340
import P.ContDiffAtSmulFderivApply_M33808

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.PolynomialSpan_4.polynomial_map_differential_condition
open finite_scale_index PolynomialMethods.K MvPolynomial finite_scale_index.analytic_on_complex_ball.P finite_scale_index.polynomial_differential_condition_15.K Function
open IntegralExtensionTheory (PeriodGrowthBounds)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
section
variable {κ μ : Type} [Fintype μ] {N j d : ℕ} {Φ : MvPolynomial (κ ⊕ Option μ) ℂ} {x : κ → ℂ} {u : Fin N → μ → ℂ}
theorem indexed_matrix_smul (h : bilinear_indexed_matrix Φ j x u) {s : ℂ} (s0 : s ≠ 0) : bilinear_indexed_matrix Φ j (s • x) (s ^ j • u) := fun t t0 => by
  rw [smul_smul, smul_smul, ← mul_pow]; exact h _ (mul_ne_zero t0 s0)
theorem integral_realization_of_bilinear (h : bilinear_indexed_matrix Φ j x u) : IntegralFieldRealization Φ x u := by simpa using h 1 one_ne_zero
theorem injective_smul_of_ne_zero (h : Injective u) {s : ℂ} (s0 : s ≠ 0) : Injective (s • u) := (smul_right_injective _ s0).comp h
variable [Fintype κ] [DecidableEq κ] [DecidableEq μ]
def projections_preserve_neg_eigenspace (p : (MonomialPhaseOperator (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ)) : Prop := IntegralFieldRealization (valuation_bound_polynomial_eval p.1) p.2.1 p.2.2
def phase_coefficient_condition (Y : (κ → ℂ) → Prop) (j N : ℕ) (c : MonomialPhaseOperator (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ x, Y x → ∃ u : Fin N → μ → ℂ, (∀ q q', u q = u q' → q = q') ∧ ∀ s : ℂ, s ≠ 0 → projections_preserve_neg_eigenspace (c, s • x, s ^ j • u)
def phase_pair_condition (Y : (κ → ℂ) → Prop) (j N : ℕ) (p : (MonomialPhaseOperator (κ ⊕ Option μ) d → ℂ) × (MonomialPhaseOperator (κ ⊕ Option μ) d → ℂ)) : Prop :=
  ∃ c : MonomialPhaseOperator (κ ⊕ Option (μ ⊕ μ)) d → ℂ, phase_coefficient_condition Y j N c ∧ ∀ x, Y x → ∀ w : Fin N → μ ⊕ μ → ℂ, projections_preserve_neg_eigenspace (c, x, w) →
    projections_preserve_neg_eigenspace (p.1, x, fun q a => w q (.inl a)) ∧ projections_preserve_neg_eigenspace (p.2, x, fun q a => w q (.inr a))
variable (s : Sc) [ProductCoordinateModel period_point_functional s] [ScaleDominates s (Fintype.card κ) 2] [ScaleDominates s d 2] [ScaleDominates s N 2]
theorem projection_automorphy_bound [ScaleDominates s (Fintype.card μ) 3] : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 40) (projections_preserve_neg_eigenspace (κ := κ) (μ := μ) (N := N) (d := d)) := by
  have k : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 40) fun p : (MonomialPhaseOperator (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ) => ∀ T : Option μ → ℂ,
      eval (Sum.elim p.2.1 T) (valuation_bound_polynomial_eval p.1) = ∏ q, (T none - ∑ a, T (some a) * p.2.2 q a) := quotient_mem_of_not_exceptional s 40
  intro _ p _ p' e h t₀ t
  exact k () p () p' e (fun T => (congrArg (fun z => eval (Sum.elim p.2.1 z) (valuation_bound_polynomial_eval p.1)) (funext fun o => by cases o <;> rfl)).trans
    (h (T none) fun a => T (some a))) fun o => o.elim t₀ t
variable {Y : (κ → ℂ) → Prop} (h : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 0) Y) [ScaleDominates s j 2]
include h
theorem phase_automorphy_bound [ScaleDominates s (Fintype.card μ) 3] : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 50) (phase_coefficient_condition (μ := μ) (d := d) Y j N) := by
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := s) h).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := s) (projection_automorphy_bound (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold phase_coefficient_condition
  exact quotient_mem_of_not_exceptional s 50
theorem bounded_automorphy_phase_pair [n : ScaleDominates s (Fintype.card μ) 2] : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 60) (phase_pair_condition (μ := μ) (d := d) Y j N) := by
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := s) h).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := s) (phase_automorphy_bound (μ := μ ⊕ μ) (N := N) (j := j) (d := d) s h)).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := s) (projection_automorphy_bound (κ := κ) (μ := μ ⊕ μ) (N := N) (d := d) s)).comp
  have : ScaleDominates s (Fintype.card μ) 3 := ⟨n.le.trans s.up⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := s) (projection_automorphy_bound (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold phase_pair_condition
  exact quotient_mem_of_not_exceptional s 60
end
variable {D : IsHypersurfacePresentation} {M k N b : ℕ} {μ : Type} {u : complex_coordinate_condition D.n ℝ → Fin N → μ → ℂ} {γ : matrix_transformation_group D.n} (cn : analytic_on_complex_ball.smooth_continuity_condition_2)
include cn
theorem orbit_approximation_iff_eq (g : γ ∈ D.norm_kronecker_eq_mul M) (i : Injective (u D.y₀)) {q a : Fin N} (h : orbit_approximation D k u γ q a) (q' : Fin N) : orbit_approximation D k u γ q q' ↔ a = q' :=
  ⟨fun e => i (smul_right_injective _ (pow_ne_zero k (valuation_subring_coordinate_criterion cn (admissible_of_mem_level g) exists_bounded_polynomial_coefficients).1) ((h _ exists_bounded_polynomial_coefficients).symm.trans (e _ exists_bounded_polynomial_coefficients))), fun e => e ▸ h⟩
theorem exists_orbit_matching_perm (ge : uniform_size_condition D M b) (h : ∀ γ ∈ D.norm_kronecker_eq_mul M, Adj_101 b γ → ∃ e : Equiv.Perm (Fin N), ∀ q, orbit_approximation D k u γ q (e q)) (g : γ ∈ D.norm_kronecker_eq_mul M) :
    ∃ e : Equiv.Perm (Fin N), ∀ q, orbit_approximation D k u γ q (e q) :=
  (Subgroup.closure_induction'' (p := fun γ _ => γ ∈ D.norm_kronecker_eq_mul M ∧ ∃ e : Equiv.Perm (Fin N), ∀ q, orbit_approximation D k u γ q (e q))
    (fun x m => ⟨m.1, h x m.1 m.2⟩) (fun x m => ⟨inv_mem m.1, h _ (inv_mem m.1) fun i j => (m.2 i j).symm⟩)
    ⟨one_mem _, .refl _, fun q y m => by rw [one_matrix_action, show analytic_on_complex_ball.local_parameter D 1 = 1 from L.matrix_lift_one, automorphy_factor_one cn m, one_pow, one_smul]; rfl⟩
    (fun x z _ _ ⟨a, e, p⟩ ⟨a', e', p'⟩ => ⟨mul_mem a a', e.trans e', fun q y m => by
      rw [matrix_mul_action_eq_comp_apply, p q _ (matrix_action_mem_of_maps_le (admissible_of_mem_level a') m), p' _ y m, smul_smul, ← mul_pow, local_parameter_mul, (valuation_subring_coordinate_criterion cn (admissible_of_mem_level a') m).2.1]; rfl⟩) (ge.1 g)).2

omit cn
theorem analytic_bound_of_arithmetic_data (exists_ratio_generators : prime_distribution_condition_2) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (definable_vector_combination : ContainsSpecialLinear_1 b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (bounded_polynomial_projection : bounded_automorphy_condition b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → MonomialPhaseOperator (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, phase_coefficient_condition Y j N (a i)) →
      ∃ i l, i ≠ l ∧ phase_pair_condition Y j N (a i, a l)) {a : MonomialPhaseOperator (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : phase_coefficient_condition Y j N a) :
    ∃ a', phase_coefficient_condition Y j N a' ∧ ZeroFreePolydisc (A 20 b) (valuation_bound_polynomial_eval a') ∧ (phase_pair_condition Y j N (a, a') ∨ phase_pair_condition Y j N (a', a)) := by
  have e0 : (det_102 definable_vector_combination).arithmetic_function_family_of_intertwining 0 = b := rfl
  have nn : ∀ a i, a ≤ b → ScaleDominates (det_102 definable_vector_combination) a i := fun a i h => ⟨(h.trans e0.ge).trans (det_102 definable_vector_combination).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : ScaleDominates (det_102 definable_vector_combination) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨o097893 _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : ScaleDominates (det_102 definable_vector_combination) c 9 := ⟨t1.trans (o097893 _ _ _)⟩
  have l1 : Fintype.card (MonomialPhaseOperator (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := bound_of_contains_special_linear definable_vector_combination _
  have exists_square_decomposition_of_quartic : N.factorial ^ c ≤ A 1 b := bound_of_contains_special_linear definable_vector_combination _
  have exi_119 : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := bound_of_contains_special_linear definable_vector_combination _
  have d0 : bounded_automorphy_condition ((det_102 definable_vector_combination).arithmetic_function_family_of_intertwining 0) Y := P.expression_bound_condition_mono bounded_polynomial_projection e0.ge
  have d2 := P.expression_bound_condition_mono (bounded_automorphy_phase_pair (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (det_102 definable_vector_combination) d0) (special_linear_bound_aux definable_vector_combination 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.expression_bound_condition_mono (phase_automorphy_bound (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (det_102 definable_vector_combination) d0) (special_linear_bound_aux definable_vector_combination 50)
  obtain ⟨a', p, q, e⟩ := exists_ratio_generators _ (A 1 b) _ (phase_coefficient_condition Y j N) (phase_pair_condition Y j N) (definable_vector_combination.trans (P.le_expanded_bound_of_level_le 1 b)) l1 exists_square_decomposition_of_quartic d1 d2 h a g
  exact ⟨a', p, zero_free_polydisc_of_coeff_bounds (fun i => AckermannBounds_1.is_dependent_over_set_mono_1 (q (i, ())) ((AdjointGeneratingTriple.scale_add 9 1 b).trans_le (AdjointGeneratingTriple.stage_bound_mono_1 (by omega) b))) (exi_119.trans (AdjointGeneratingTriple.stage_bound_mono_1 (by omega) b)), e⟩
variable {r j d m : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {ν : Type} [Fintype ν] [DecidableEq ν] (W : RationalBoxApproximation.DifferentialHeightData D M θ k)
theorem mixed_anticommutator_eq_scaled_delta {y} (hy : y ∈ D.X) : θ y ∈ PeriodGrowthBounds D.X θ := ⟨y, hy, 1, one_ne_zero, (one_smul _ _).symm⟩
include W
theorem exists_polynomial_circuit_coefficients (sym : substitution_intermediate_valuation_condition) {v : _ → Fin N → ν → ℂ} (s : HomogeneousMonomialCircuit D M (k * j) v) (i : ∀ y ∈ D.X, Injective (v y)) :
    ∃ c : MonomialPhaseOperator (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ, phase_coefficient_condition (· ∈ PeriodGrowthBounds D.X θ) j N c ∧ ∀ y ∈ D.X, bilinear_indexed_matrix (valuation_bound_polynomial_eval c) j (θ y) (v y) := by
  obtain ⟨Φ, d, h⟩ := sym D M k _ _ θ j N v W s
  obtain ⟨c, rfl⟩ : ∃ c : MonomialPhaseOperator _ (N * (j + 1)) → ℂ, valuation_bound_polynomial_eval c = Φ := ⟨_, reconstruct_from_coefficients d⟩
  refine ⟨c, ?_, h⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩
  exact ⟨_, fun _ _ e => injective_smul_of_ne_zero (i y hy) (pow_ne_zero j t0) e, fun s s0 => indexed_matrix_smul (h y hy) t0 s s0⟩
variable (analytic_simple_root_family : polynomial_valuation_test_1) (n0 : ∀ y ∈ D.X, θ y ≠ 0)
include analytic_simple_root_family n0
theorem exi_122 {c : MonomialPhaseOperator (Fin r ⊕ Option ν) d → ℂ} (h : phase_coefficient_condition (· ∈ PeriodGrowthBounds D.X θ) j N c) :
    ∃ v : _ → Fin N → ν → ℂ, HomogeneousMonomialCircuit D M (k * j) v ∧ (∀ y ∈ D.X, Injective (v y)) ∧ LocalAutomorphismCompatibility (valuation_bound_polynomial_eval c) D v θ j :=
  analytic_simple_root_family D M k _ _ θ j N (valuation_bound_polynomial_eval c) (fun i => mul_one k ▸ (W.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩) fun y hy =>
    ⟨n0 y hy, (h _ (mixed_anticommutator_eq_scaled_delta hy)).imp fun _ a => ⟨fun _ _ => a.1 _ _, a.2⟩⟩
variable (pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, IntegralFieldRealization Φ x u → Injective u →
  ∀ u', IntegralFieldRealization Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e)
include cn pm
theorem exists_fiber_sum_ge_div (sym : substitution_intermediate_valuation_condition) (ge : uniform_size_condition D M b) {T : Finset (matrix_transformation_group D.n)} (t2 : ∀ g, g ∈ T ↔ Adj_101 b g)
    (a : Fin (N.factorial ^ T.card + 1) → MonomialPhaseOperator (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ) (ha : ∀ i, phase_coefficient_condition (· ∈ PeriodGrowthBounds D.X θ) j N (a i)) :
    ∃ i l, i ≠ l ∧ phase_pair_condition (· ∈ PeriodGrowthBounds D.X θ) j N (a i, a l) := by
  choose v v1 v2 v3 using fun i => exi_122 W analytic_simple_root_family n0 (ha i)
  choose! e he using fun i => (v1 i).2
  obtain ⟨i, i', ne, q⟩ : ∃ i i', i ≠ i' ∧ (fun γ : T => e i γ) = fun γ : T => e i' γ := by
    classical exact Fintype.exists_ne_map_eq_of_card_lt _ (by simp [Fintype.card_perm])
  have poly_prime_of_valuation_test : ∀ y ∈ D.X, Injective fun q => Sum.elim (v i y q) (v i' y q) := fun y hy _ _ h => v2 i y hy (funext fun a => congrFun h (.inl a))
  obtain ⟨c, g, p⟩ := exists_polynomial_circuit_coefficients W sym (v := fun y q => Sum.elim (v i y q) (v i' y q)) ⟨fun q => Sum.rec ((v1 i).1 q) ((v1 i').1 q), fun γ =>
    exists_orbit_matching_perm cn ge fun γ g s => ⟨e i γ, fun t y hy => by
      have := he i' γ g t y hy
      rw [← show e i γ = e i' γ from congrFun q ⟨γ, (t2 γ).2 s⟩] at this
      exact funext (Sum.rec (congrFun (he i γ g t y hy)) (congrFun this))⟩⟩ poly_prime_of_valuation_test
  refine ⟨i, i', ne, c, g, ?_⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩ w h
  have z := pow_ne_zero j t0
  obtain ⟨f, rfl⟩ := (pm (p y hy t t0) (injective_smul_of_ne_zero (poly_prime_of_valuation_test y hy) z) w).1 h
  exact ⟨(pm ((v3 i).1 y hy t t0) (injective_smul_of_ne_zero (v2 i y hy) z) _).2 ⟨f, rfl⟩, (pm ((v3 i').1 y hy t t0) (injective_smul_of_ne_zero (v2 i' y hy) z) _).2 ⟨f, rfl⟩⟩
theorem fin (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) {u : _ → Fin N → Fin m → ℂ} {Γ o} (commuting_span_involution_bound : IterateGrowthBounds D M (k * j) u Γ o) {Φ₀ Φ} (p₀ : ∀ y ∈ D.X, bilinear_indexed_matrix Φ₀ j (θ y) (u y))
    (gc : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ IntegralFieldRealization Φ (θ y) v) (g g' : Fin m → ν) {c : MonomialPhaseOperator (Fin r ⊕ Option ν) d → ℂ}
    (gc' : phase_coefficient_condition (· ∈ PeriodGrowthBounds D.X θ) j N c) (h : ∀ x ∈ PeriodGrowthBounds D.X θ, ∀ w : Fin N → ν → ℂ, IntegralFieldRealization (valuation_bound_polynomial_eval c) x w →
      IntegralFieldRealization Φ₀ x (fun q => w q ∘ g) ∧ IntegralFieldRealization Φ x fun q => w q ∘ g') : ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', IterateGrowthBounds D M (k * j) u' Γ o' ∧ LocalAutomorphismCompatibility Φ D u' θ j := by
  obtain ⟨sh, inj, le, st, tr⟩ := commuting_span_involution_bound
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, ch⟩ := polynomial_differential_condition_15.K.ex exists_integral_commutator_expansion hβ
  obtain ⟨w, ⟨tez_100, twm_100⟩, -, analytic_tensor_entry, C, invariant_period_coefficient⟩ := exi_122 W analytic_simple_root_family n0 gc'
  obtain ⟨y₀, m₀, eq_of_power_products_eq⟩ := ch.eq_of_power_products_eq (fun (p : Fin N × Fin N × Fin m) y => w y p.1 (g p.2.2) - u y p.2.1 p.2.2) fun p =>
    (period_comparison_family D).sub_mem (tez_100 _ _).1 (sh.1 _ _).1
  obtain ⟨f, hf⟩ := (pm (integral_realization_of_bilinear (p₀ y₀ m₀)) (inj y₀ m₀) _).1 (h _ (mixed_anticommutator_eq_scaled_delta m₀) _ (integral_realization_of_bilinear (analytic_tensor_entry y₀ m₀))).1
  replace hf : ∀ y ∈ D.X, ∀ q, u y (f q) = w y q ∘ g := fun y hy q => funext fun a =>
    (sub_eq_zero.1 (eq_of_power_products_eq (q, f q, a) (sub_eq_zero.2 (congrFun (congrFun hf q) a)) y hy)).symm
  have i' : ∀ y ∈ D.X, Injective fun q => w y q ∘ g' := fun y hy => by
    obtain ⟨v, a1, a2⟩ := gc y hy
    obtain ⟨f', a3⟩ := (pm a2 a1 _).1 (h _ (mixed_anticommutator_eq_scaled_delta hy) _ (integral_realization_of_bilinear (analytic_tensor_entry y hy))).2
    rw [a3]
    exact a1.comp f'.injective
  have mv : ∀ {γ q q'}, orbit_approximation D (k * j) w γ q q' → orbit_approximation D (k * j) (fun y q => w y q ∘ g') γ q q' := fun p y hy => congrArg (· ∘ g') (p y hy)
  have key : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ q q', orbit_approximation D (k * j) u γ (f q) (f q') ↔ orbit_approximation D (k * j) (fun y q => w y q ∘ g') γ q q' := fun γ a q q' => by
    obtain ⟨e, p⟩ := twm_100 γ a
    have t : orbit_approximation D (k * j) u γ (f q) (f (e q)) := fun y hy => by rw [hf y hy, hf _ (matrix_action_mem_of_maps_le (admissible_of_mem_level a) hy), p q y hy]; rfl
    exact (orbit_approximation_iff_eq cn a (inj _ exists_bounded_polynomial_coefficients) t _).trans (f.injective.eq_iff.trans (orbit_approximation_iff_eq cn a (i' _ exists_bounded_polynomial_coefficients) (mv (p q)) _).symm)
  obtain ⟨o, rfl⟩ := f.surjective o
  refine ⟨fun y q => w y q ∘ g', o, ⟨⟨fun q a => tez_100 q _, fun γ a => (twm_100 γ a).imp fun _ p q => mv (p q)⟩, i', le,
    fun γ a => (st γ a).trans (key γ a _ _), fun q => (tr (f q)).imp fun γ p => ⟨p.1, (key γ p.1 _ _).1 p.2⟩⟩,
    fun y hy t t0 => (h _ ⟨y, hy, t, t0, rfl⟩ _ (analytic_tensor_entry y hy t t0)).2, C, fun y hy => le_trans ?_ (invariant_period_coefficient y hy)⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => (pi_norm_comp_le _ _).trans (norm_le_pi_norm _ q)
attribute [local irreducible] valuation_bound_polynomial_eval A
theorem iterate_growth_of_polynomial_relation (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) {u : _ → Fin N → Fin m → ℂ} {Γ o} (commuting_span_involution_bound : IterateGrowthBounds D M (k * j) u Γ o) {c₀ c : MonomialPhaseOperator (Fin r ⊕ Option (Fin m)) d → ℂ}
    (p₀ : ∀ y ∈ D.X, bilinear_indexed_matrix (valuation_bound_polynomial_eval c₀) j (θ y) (u y)) (gc : phase_coefficient_condition (· ∈ PeriodGrowthBounds D.X θ) j N c)
    (e : phase_pair_condition (· ∈ PeriodGrowthBounds D.X θ) j N (c₀, c) ∨ phase_pair_condition (· ∈ PeriodGrowthBounds D.X θ) j N (c, c₀)) :
    ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', IterateGrowthBounds D M (k * j) u' Γ o' ∧ LocalAutomorphismCompatibility (valuation_bound_polynomial_eval c) D u' θ j := by
  have g : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ IntegralFieldRealization (valuation_bound_polynomial_eval c) (θ y) v := fun y hy => by
    obtain ⟨v, a, a'⟩ := gc _ (mixed_anticommutator_eq_scaled_delta hy)
    exact ⟨v, fun _ _ => a _ _, integral_realization_of_bilinear (j := j) fun s s0 => a' s s0⟩
  obtain ⟨c', a, h⟩ | ⟨c', a, h⟩ := e
  · exact fin cn W analytic_simple_root_family n0 @pm exists_integral_commutator_expansion commuting_span_involution_bound p₀ g Sum.inl Sum.inr (c := c') a fun x i w p => ⟨(h x i w p).1, (h x i w p).2⟩
  · exact fin cn W analytic_simple_root_family n0 @pm exists_integral_commutator_expansion commuting_span_involution_bound p₀ g Sum.inr Sum.inl (c := c') a fun x i w p => ⟨(h x i w p).2, (h x i w p).1⟩
theorem period_growth_of_valuation_bounds (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (sym : substitution_intermediate_valuation_condition) (exists_ratio_generators : prime_distribution_condition_2) {u : _ → Fin N → Fin m → ℂ} {Γ o} (definable_vector_combination : ContainsSpecialLinear_1 b) (l : D.n + r + j + N + m ≤ b)
    (ge : uniform_size_condition D M b) (bounded_polynomial_projection : bounded_automorphy_condition b (· ∈ PeriodGrowthBounds D.X θ)) (commuting_span_involution_bound : IterateGrowthBounds D M (k * j) u Γ o) : ∃ (Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ)
      (u' : _ → Fin N → Fin m → ℂ), ∃ o', ZeroFreePolydisc (A 20 b) Φ ∧ IterateGrowthBounds D M (k * j) u' Γ o' ∧ LocalAutomorphismCompatibility Φ D u' θ j := by
  obtain ⟨c₀, g₀, p₀⟩ := exists_polynomial_circuit_coefficients W sym commuting_span_involution_bound.1 commuting_span_involution_bound.2.1
  obtain ⟨T, t1, t2⟩ := AnalyticCoordinates.exists_bounded_orbit_finset D.n b
  have function_subring_on := exists_fiber_sum_ge_div (j := j) (ν := Fin m) cn W analytic_simple_root_family n0 @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := analytic_bound_of_arithmetic_data (Y := (· ∈ PeriodGrowthBounds D.X θ)) exists_ratio_generators definable_vector_combination l t1 bounded_polynomial_projection function_subring_on g₀
  obtain ⟨u', o', h⟩ := iterate_growth_of_polynomial_relation cn W analytic_simple_root_family n0 @pm exists_integral_commutator_expansion commuting_span_involution_bound p₀ gc e
  exact ⟨valuation_bound_polynomial_eval c, u', o', al, h⟩
omit W n0 pm
theorem succ_mul_choose (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (sym : substitution_intermediate_valuation_condition) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (exists_ratio_generators : prime_distribution_condition_2) : eventual_derivation_bound_comparison := by
  intro D M k r θ _ _ _ B W j N m u Γ o b
  exact period_growth_of_valuation_bounds cn W analytic_simple_root_family B.model.ne (fun h i => ((aev_100 _ _ _ _ _ _ h).2.1 i).2) exists_integral_commutator_expansion sym exists_ratio_generators

end PolynomialMethods.PolynomialSpan_4.polynomial_map_differential_condition
