import P.ExistsMultipleOfEigenvalueMem_M64278

set_option autoImplicit false

noncomputable section
namespace finite_scale_index.N.A
open Module Submodule Filter Topology

theorem lead {A : Type} {𝓕 : Filter A} {r : ℕ} {τ γ : A → Fin r → ℝ} {γ₀ : Fin r → ℝ} {k : Fin r}
    (h1 : Tendsto (τ · k) 𝓕 atTop) (h2 : ∀ i, k < i → Tendsto (fun p => τ p k - τ p i) 𝓕 atTop)
    (h3 : ∀ i, Tendsto (γ · i) 𝓕 (𝓝 (γ₀ i))) (h4 : ∀ i < k, ∀ᶠ p in 𝓕, γ p i = 0) (h5 : 0 < γ₀ k) :
    Tendsto (fun p => ∑ i, (Real.exp (τ p i) - 1) * γ p i) 𝓕 atTop := by
  have e := Real.tendsto_exp_neg_atTop_nhds_zero
  have := tendsto_finset_sum (x := 𝓕) (f := fun i p => (Real.exp (-(τ p k - τ p i)) - Real.exp (-τ p k)) * γ p i)
    (a := fun i => if i = k then γ₀ k else 0) Finset.univ fun i _ => by
      rcases lt_trichotomy i k with h | rfl | h
      · rw [if_neg h.ne]
        exact tendsto_const_nhds.congr' ((h4 i h).mono fun p q => by simp [q])
      · simpa using ((e.comp h1).const_sub 1).mul (h3 i)
      · simpa [h.ne'] using ((e.comp (h2 i h)).sub (e.comp h1)).mul (h3 i)
  refine ((Real.tendsto_exp_atTop.comp h1).atTop_mul_pos (by simpa using h5) this).congr fun p => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, ← mul_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add]
  simp

variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
namespace BoundedArithmeticTheta
variable (M : BoundedArithmeticTheta κ θ ex X p T)
include M

theorem shift (F : BoundedLieFiltration W) (D : Dual κ W) {s : Finset ℤ} (s0 : 0 ∈ s) {ψ : ℤ → ℝ} (p0 : ψ 0 = 0)
    (add : ∀ b ∈ s, ∀ c ∈ s, b + c ∈ s → ψ (b + c) = ψ b + ψ c) (hy : y ∈ X)
    (hs : ∀ b, ∀ x ∈ transfer_invariant_valuation_predicate W (θ y) b, x ≠ 0 → b ∈ s) : ∃ x ∈ X, (∃ v : ℤ → G, x = ∑ b ∈ s, Real.exp (-ψ b) • v b ∧
      ∀ b, v b ∈ transfer_invariant_valuation_predicate W (θ y) b ∧ ApproximateQuadraticForm κ (θ y) (v b) (v b) ≤ ApproximateQuadraticForm κ (θ y) y y) ∧
    (∀ q : G →ₗ[ℝ] G, (∀ x, q (θ y x) = θ y (q x)) → (∀ b, ∀ x ∈ W b, q x ∈ W b) → q y ∈ W 0 → q x = q y) ∧
    ∃ g : G →ₗ[ℝ] G, y = g x ∧ ∀ b, ∀ v ∈ transfer_invariant_valuation_predicate W (θ x) b, g v = Real.exp (ψ b) • v := by
  have P := M.minimal_prime_eq_ker_aeval y hy
  obtain ⟨H, -, h⟩ := aev_100 P.toLocalProjectiveCoordinates F D (R := s) hs ψ add fun b m n => by
    have := add b m _ n (by simpa using s0)
    rw [add_neg_cancel, p0] at this
    linarith
  obtain ⟨π, h1, h2, h3, h4⟩ := exists_bounded_irreducible_cover P.toLocalProjectiveCoordinates F D hs
  have e : ∀ b, ∀ x ∈ transfer_invariant_valuation_predicate W (θ y) b, ex (-H) x = Real.exp (-ψ b) • x := fun b x m =>
    M.isolate_weight_component _ _ _ (by rw [neg_lie, h b x m, neg_smul])
  have e1 : ex (-H) y = ∑ b ∈ s, Real.exp (-ψ b) • π b y :=
    (congrArg _ (h2 y).symm).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => e b _ (h3 b y).1))
  refine ⟨_, M.mem (-H) y hy, ⟨_, e1, fun b => h3 b y⟩, fun q a1 a2 a3 => ?_, ex H, (M.inv _ _).symm, fun b v m => ?_⟩
  · have k := h4 q fun b x m => ⟨a2 _ _ m.1, mem_comap.2 (a1 x ▸ a2 _ _ m.2)⟩
    have com_109 : q y ∈ transfer_invariant_valuation_predicate W (θ y) 0 := ⟨a3, mem_comap.2 (by rwa [← a1, P.fix])⟩
    simp [e1, k, h1 _ 0 _ com_109, s0, p0]
  · have k := M.analytic_over_ex_transfer (weight_space_invariant P.toLocalProjectiveCoordinates F D h) m
    have shifted_commutator_sandwich_eq_zero := M.inv (-H) v
    rw [M.inv] at k
    rw [neg_neg, e b _ k] at shifted_commutator_sandwich_eq_zero
    nth_rw 2 [← shifted_commutator_sandwich_eq_zero]
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem valuation_comparison_of_linear_forms {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : ArithmeticProjectorData ρ φ₁) (F : BoundedLieFiltration W) (D : Dual κ W) (h : ∀ b, GradedDomain ρ (W b))
    (hy : y ∈ X) : ∃ (r : ℕ) (e : Fin r → G) (b : Fin r → ℤ), p y r e ∧ Or (θ y) y e ∧ DifferentialGeneratingSystem e (θ y ∘ e) ∧ StrictAnti b ∧
      (∀ i, 0 < b i ∧ e i ≠ 0 ∧ e i ∈ transfer_invariant_valuation_predicate W (θ y) (b i)) ∧ y - ∑ i, (e i + θ y (e i)) ∈ transfer_invariant_valuation_predicate W (θ y) 0 ∧
      ∀ t : Finset (Fin r), (∀ i ∈ t, ∀ j ∉ t, i < j) →
        (∀ z ∈ W 0, matrix_transform_compatible z (ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ y ∘ e) t) 2)) ∧ GradedDomain ρ (ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ y ∘ e) t) 2) := by
  have P := M.minimal_prime_eq_ker_aeval y hy
  obtain ⟨H, a1, a2, -⟩ := exists_linear_splitting P.toLocalProjectiveCoordinates F D
  obtain ⟨r, e, l, ana_103, analytic_at_of_local_condition, valuation_bound_polynomial_eval, O, rfl⟩ := P.spec H a1
  have E := O.exists_fraction_of_adjoin_eq P.toLocalProjectiveCoordinates (M.wt y hy r e valuation_bound_polynomial_eval)
  choose b hb _ using fun i => F.finrank_adjoin_le_card_of_galois_labels a2 (analytic_at_of_local_condition i).2 (O.lie_weight_generator l i)
  refine ⟨r, e, b, valuation_bound_polynomial_eval, O, E, fun i j k => ?_, fun i => ⟨?_, (analytic_at_of_local_condition i).2, iterated_bracket_identity P.toLocalProjectiveCoordinates F a2 a1 (hb i ▸ O.lie_weight_generator l i)⟩,
    iterated_bracket_identity P.toLocalProjectiveCoordinates F a2 a1 ?_, fun t => R.valuation_approximation_of_dedekind F h E (fun i => (analytic_at_of_local_condition i).1) ana_103 a2⟩
  · exact Int.cast_lt (R := ℝ).1 (by linarith [ana_103 k, hb i, hb j])
  · exact Int.cast_pos (R := ℝ).1 (by linarith [(analytic_at_of_local_condition i).1, hb i])
  · rw [DifferentialGeneratingSystem.lie_sum_of_common_eigenvector (m := 0) (by simpa [-lie_sub] using O.lie_residual_commutes P)]
    simp

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, matrix_transform_compatible u S) (exists_spanning_field_generators : matrix_transform_compatible z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * ApproximateQuadraticForm κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ ApproximateQuadraticForm κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → ApproximateQuadraticForm κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → ApproximateQuadraticForm κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub exists_spanning_field_generators red

theorem exists_polynomial_relation_of_periodic : ∃ (a : Option ι → ℤ) (ψ : G → ℤ → ℝ) (x : G → G), ∃ x₀ ∈ X, BoundedLieFiltration (OrbitChartFamily bs a) ∧ Dual κ (OrbitChartFamily bs a) ∧
    Tendsto x 𝒰 (𝓝[X] x₀) ∧ a none = 0 ∧
    (∀ y, ψ y 0 = 0 ∧ ∀ b ∈ Set.range a, ∀ c ∈ Set.range a, b + c ∈ Set.range a → ψ y (b + c) = ψ y b + ψ y c) ∧
    (∀ b ∈ Set.range a, ∀ c ∈ Set.range a, c < b → Tendsto (fun y => ψ y b - ψ y c) (𝒰 : Filter G) atTop) ∧
    (∀ᶠ y in (𝒰 : Filter G), x y - z ∈ S ∧ ∃ g : G →ₗ[ℝ] G, y = g (x y) ∧
      ∀ b, ∀ v ∈ transfer_invariant_valuation_predicate (OrbitChartFamily bs a) (θ (x y)) b, g v = Real.exp (ψ y b) • v) ∧
    ∀ y ∈ X, y - z ∈ S → ∀ (r : ℕ) (b : Fin r → ℤ) (v : Fin r → G), StrictAnti b →
      (∀ i, 0 < b i ∧ v i ∈ transfer_invariant_valuation_predicate (OrbitChartFamily bs a) (θ y) (b i)) → y - ∑ i, (v i + θ y (v i)) ∈ transfer_invariant_valuation_predicate (OrbitChartFamily bs a) (θ y) 0 → ∀ i, v i ∈ S := by
  classical
  obtain ⟨a, ψ, C, C0, a0, lo, val, add, nonproportional_of_distinct_unit_residues⟩ := exists_eventual_weight_parameters 𝒰 χ h0 (red.mono fun y h => h.2.2.1.1)
  obtain ⟨F, D, f1, f2⟩ := weight_inequality_of_eventual_comparison (bs := bs) c0 h0 a0 val (red.mono fun y h => ⟨(M.minimal_prime_eq_ker_aeval y h.1).toLocalProjectiveCoordinates, h.2.2.1⟩)
  have h_mem_1587 : ∀ y, y - z ∈ S → ∀ x ∈ S, θ y x ∈ S := fun y h x m => by
    have : matrix_transform_compatible y S := fun x m => by simpa using add_mem (sub _ h x m) (exists_spanning_field_generators x m)
    exact M.exists_rational_intertwiner_of_weight_vanishing y x ▸ add_mem m (smul_mem _ _ (this _ (this x m)))
  obtain ⟨y₁, m1, dot_product_singleton_words, -⟩ := red.exists
  obtain ⟨q, q0, bracket_quadratic_form_le⟩ := rel (M.minimal_prime_eq_ker_aeval y₁ m1).toLocalProjectiveCoordinates (h_mem_1587 y₁ dot_product_singleton_words)
  replace bracket_quadratic_form_le := fun y (h : y ∈ X) k => bracket_quadratic_form_le _ (M.minimal_prime_eq_ker_aeval y h).toLocalProjectiveCoordinates (h_mem_1587 y k)
  have integral_matrix_cast_eq : ∀ y, y - z ∈ S ↔ q y = q z := fun y => by rw [← q0, map_sub, sub_eq_zero]
  have definable_formula_exists_arrays := f1 q (red.mono fun y h x => (bracket_quadratic_form_le y h.1 h.2.1 x).2)
  have eva_104 := f2 (q z) (red.mono fun y h => by rw [← (integral_matrix_cast_eq y).1 h.2.1, ← (bracket_quadratic_form_le y h.1 h.2.1 y).1, (M.minimal_prime_eq_ker_aeval y h.1).fix])
  have nu : ∀ y ∈ X, ApproximateQuadraticForm κ (θ y) y y = ApproximateQuadraticForm κ (θ y₁) y₁ y₁ := fun y h => (M.lt ⊤ fun y _ v => ⟨v, trivial, by simp⟩).2
    (fun y => ApproximateQuadraticForm κ (θ y) y y = ApproximateQuadraticForm κ (θ y₁) y₁ y₁) (fun x _ Z _ k => (M.approximate_quadratic_form_invariant_1 Z x x x).trans k) y₁ m1 y h rfl
  have ms : ∀ {b}, b ∈ Finset.univ.image a ↔ b ∈ Set.range a := by simp
  choose! x x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two using fun y (h : y ∈ X) => M.shift F D (ms.2 ⟨none, a0⟩) (add y).1
    (fun b m c n k => (add y).2 b (ms.1 m) c (ms.1 n) (ms.1 k)) h fun b v m n => ms.2 (weight_mem_range_of_ne_zero (M.minimal_prime_eq_ker_aeval y h).toLocalProjectiveCoordinates F D b v m n)
  have local_congruence_of_intertwining : ∀ᶠ y in (𝒰 : Filter G), ∀ i j, a i ≤ a j → ψ y (a i) ≤ ψ y (a j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h => h.eq_or_lt.elim
      (fun e => .of_forall fun y => e ▸ le_rfl) fun e =>
        ((nonproportional_of_distinct_unit_residues _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ e).eventually_ge_atTop 0).mono fun _ => sub_nonneg.1
  have norm_sq_mul_pow_le_sum_of_squares : ∀ i, ∃ l, Tendsto (fun y => bs.repr (x y) i) (𝒰 : Filter G) (𝓝 l) := fun i => by
    refine ((isCompact_closedBall (0 : ℝ) (∑ b ∈ Finset.univ.image a, √(C' * ApproximateQuadraticForm κ (θ y₁) y₁ y₁ * C))).ultrafilter_le_nhds'
      (𝒰.map fun y => bs.repr (x y) i) (Ultrafilter.mem_map.2 ?_)).imp fun _ => And.right
    refine (red.and (lo.and local_congruence_of_intertwining)).mono fun y ⟨h, l1, exists_square_decomposition_of_quartic⟩ => mem_closedBall_zero_iff.2 ?_
    obtain ⟨v, e, wed_100⟩ := deformed_anticommutator y h.1
    simp only []
    rw [e, map_sum, Finsupp.finset_sum_apply]
    refine norm_sum_le_of_le _ fun b m => Real.abs_le_sqrt ?_
    obtain ⟨j, rfl⟩ := ms.1 m
    have := h.2.2.2 _ (C * Real.exp (ψ y (a j)) ^ 2) _ (by positivity) ((wed_100 (a j)).2.trans_eq (nu y h.1)) (fun k n =>
      quadratic_pairing_eq_zero F D (wed_100 _).1 (lt_of_not_ge fun u => n.not_ge ((l1 (some k)).trans (by
        have := (h.2.2.1.1 (some k)).le
        have := exists_square_decomposition_of_quartic _ _ u
        gcongr))) (mem_orbit_chart_family_self k)) i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Real.exp_neg, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  choose l hl using norm_sq_mul_pow_le_sum_of_squares
  have lim : Tendsto x 𝒰 (𝓝 (∑ i, l i • bs i)) := by
    simpa only [bs.sum_repr] using tendsto_finset_sum Finset.univ fun i _ => (hl i).smul_const (bs i)
  have summand_witt_lift := red.mono fun y h => x1 y h.1
  refine ⟨a, ψ, x, _, M.cl.mem_of_tendsto lim summand_witt_lift, F, D, tendsto_nhdsWithin_iff.2 ⟨lim, summand_witt_lift⟩, a0, add, nonproportional_of_distinct_unit_residues,
    red.mono fun y h => ⟨(integral_matrix_cast_eq _).2 ((cubic_parameter_bound y h.1 q (fun v => (bracket_quadratic_form_le y h.1 h.2.1 v).1) definable_formula_exists_arrays ((integral_matrix_cast_eq y).1 h.2.1 ▸ eva_104)).trans
      ((integral_matrix_cast_eq y).1 h.2.1)), delta_le_initial_mul_pow_two y h.1⟩, fun y h k r b v ana_103 wed_100 h0 i => (q0 _).1 ?_⟩
  have P := M.minimal_prime_eq_ker_aeval y h
  refine projective_coordinate_bound P.toLocalProjectiveCoordinates F D P.fix (fun v => (bracket_quadratic_form_le y h k v).1) definable_formula_exists_arrays ((integral_matrix_cast_eq y).1 k ▸ eva_104) (s := Finset.univ)
    (b := fun o : Option (Fin r ⊕ Fin r) => o.elim 0 (Sum.elim b fun i => -b i))
    (v := fun o => o.elim (y - ∑ i, (v i + θ y (v i))) (Sum.elim v fun i => θ y (v i))) ?_
    (by simp [Fintype.sum_option, Finset.sum_add_distrib]) (Finset.mem_univ (some (Sum.inl i))) (wed_100 i).1.ne' ?_
  · rintro (_ | j | j)
    exacts [h0, (wed_100 j).2, involution_mem_neg_weight P.toLocalProjectiveCoordinates (wed_100 j).2]
  · rintro (_ | j | j) - n
    exacts [(wed_100 i).1.ne, fun e => n (ana_103.injective e ▸ rfl), ((neg_lt_zero.2 (wed_100 j).1).trans (wed_100 i).1).ne]

variable [T2Space G]
theorem prime_specialization_of_uniformizer {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : ArithmeticProjectorData ρ φ₁) (mul_pow_add_sq_le : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      IndicatorDecomposition (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∀ k, GradedDomain ρ (U k)) ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
        ∀ N ∈ U (k + 1), ∀ a : ℝ, 0 < a → a • N ∈ O k → N ∈ uniformized_torsion_subgroup κ (θ x₀) x₀ w 0) ∧
      (∀ x ∈ X, ∀ N ∈ uniformized_torsion_subgroup κ (θ x₀) x₀ w 0, ∃ y', T N x y' ∧ ApproximateQuadraticForm κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B) ∧
      ∀ (m : ℕ) (k : Fin m → ℕ) (c : Fin m → G →ₗ[ℝ] ℝ), (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ U (k j) ⊓ S, c j v = 0) →
        ∀ R : ℝ, ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter G), ∃ x ∈ O, x ∈ X ∧ x - z ∈ S ∧ ∃ Y ∈ U r ⊓ S, (∀ j, R ≤ c j Y) ∧ T Y x y := by
  obtain ⟨a, ψ, x, x₀, m0, F, D, lim, a0, add, nonproportional_of_distinct_unit_residues, exists_extension_matrix_data, finite_generator_algebra⟩ := M.exists_polynomial_relation_of_periodic bs 𝒰 c0 h0 sub exists_spanning_field_generators red
  have P := M.minimal_prime_eq_ker_aeval x₀ m0
  obtain ⟨r, e, b, valuation_bound_polynomial_eval, O, E, ana_103, hb, e0, id⟩ := M.valuation_comparison_of_linear_forms R F D (fun b φ v m => mem_orbit_chart_family_iff.2 fun i n =>
    mem_orbit_chart_family_iff.1 m i fun k => n (mul_pow_add_sq_le φ v i k)) m0
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := tendsto_nhdsWithin_iff.1 lim
  have z0 : x₀ - z ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto (l1.sub_const z) (exists_extension_matrix_data.mono fun _ => And.left)
  have logarithmic_error_bound_1 := finite_generator_algebra x₀ m0 z0 r b e ana_103 (fun i => ⟨(hb i).1, (hb i).2.2⟩) e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Finset (Fin r), ∀ k i, i ∈ σ k ↔ i.1 < k :=
    ⟨fun k => Finset.univ.filter fun i => i.1 < k, by simp⟩
  replace id := fun k => id (σ k) fun i u j v => ((hσ k i).1 u).trans_le (le_of_not_gt fun n => v ((hσ k j).2 n))
  have exi_200 := fun k => O.exi_200 P E (σ k)
  have local_congruence_of_intertwining : Monotone fun k => ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ x₀ ∘ e) (σ k)) 2 := fun k k' h =>
    E.mono fun i u => (hσ k' i).2 (((hσ k i).1 u).trans_le h)
  have log_104 : ∀ k i, e i ∈ ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ x₀ ∘ e) (σ k)) 2 ↔ i.1 < k := fun k i => by
    rw [mem_matrix_space_eval, O.bracket_basis_eq_indicator_smul, (smul_left_injective ℝ (hb i).2.1).eq_iff, ← hσ]
    simp
  have sU : ∀ k, ∑ i ∈ σ k, e i ∈ ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := fun k =>
    ⟨mem_matrix_space_eval.2 (exi_200 k).top, sum_mem fun i _ => logarithmic_error_bound_1 i⟩
  have sk : ∀ k (h : k < r), ∑ i ∈ σ (k + 1), e i = e ⟨k, h⟩ + ∑ i ∈ σ k, e i := fun k h => by
    rw [← Finset.sum_insert (by simp [hσ])]
    exact Finset.sum_congr (Finset.ext fun i => by simp only [hσ, Finset.mem_insert, Fin.ext_iff]; omega) fun _ _ => rfl
  obtain ⟨B, hB⟩ := M.lie_word_functional_of_index_bounds m0 (exi_200 r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, exi_200 r, fun P => E.exists_auxiliary_scale _, local_congruence_of_intertwining, ?_, rfl, fun k => (id k).2, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
      eventually_mem_torsion_at_zero P two_pos ((exi_200 (k + 1)).exists_adjoin_coeffs_of_valuation_cover P), fun N u t t0 v => ?_⟩, hB, fun m k c hc R O hO => ?_⟩
  · refine eq_bot_iff.2 fun v h => ?_
    rw [mem_matrix_space_eval, DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses, Finset.sum_eq_zero fun i u => absurd ((hσ 0 i).1 u) (Nat.not_lt_zero _)] at h
    simpa using h.symm
  · rw [smul_mem_iff _ (by norm_num), sk k h, add_mem_cancel_right (sU k).1, log_104] at n
    exact n.false
  · simpa [t0.ne'] using nonneg_sum_mem_torsion_subgroup (N := fun _ : Unit => t • N) (fun _ => (exi_200 (k + 1)).up P (exi_200 r) (local_congruence_of_intertwining h) (v (smul_mem _ _ u)))
      fun _ => (inv_pos.2 t0).le
  obtain ⟨𝓕, n0, t1, t2, matrix_submodule_bound_combined⟩ : ∃ 𝓕 : Filter (G × G), 𝓕.NeBot ∧ Tendsto Prod.fst 𝓕 𝒰 ∧ Tendsto Prod.snd 𝓕 (𝓝 0) ∧
      ∀ᶠ q in 𝓕, q.2 ∈ OrbitChartFamily bs a 0 ∧ x q.1 = ex q.2 x₀ := by
    refine ⟨(𝒰 ×ˢ 𝓝 0) ⊓ 𝓟 {q | q.2 ∈ OrbitChartFamily bs a 0 ∧ x q.1 = ex q.2 x₀}, frequently_iff_neBot.1 (frequently_iff.2 fun h => ?_),
      tendsto_fst.mono_left inf_le_left, tendsto_snd.mono_left inf_le_left, mem_inf_of_right (mem_principal_self _)⟩
    obtain ⟨s, u, t, v, k⟩ := mem_prod_iff.1 h
    obtain ⟨y, ⟨Z, a1, a2, a3⟩, le_one_sub_inv_mul⟩ := ((lim.eventually ((M.lt _ fun y h => exists_adjoint_orbit_coordinates (M.minimal_prime_eq_ker_aeval y h) F D).1 x₀ m0 t v)).and u).exists
    exact ⟨(y, Z), k ⟨le_one_sub_inv_mul, a2⟩, a1, a3⟩
  rw [← 𝒰.unique t1, eventually_map]
  have bounded_relation_complexity_of_section_coordinate : ∀ i, b i ∈ Set.range a ∧ -b i ∈ Set.range a := fun i => ⟨weight_mem_range_of_ne_zero P.toLocalProjectiveCoordinates F D _ _ (hb i).2.2 (hb i).2.1,
    weight_mem_range_of_ne_zero P.toLocalProjectiveCoordinates F D _ _ (involution_mem_neg_weight P.toLocalProjectiveCoordinates (hb i).2.2) fun n => (hb i).2.1 (by rw [← P.sq (e i), n, map_zero])⟩
  have integral_base_of_positive_level : ∀ᶠ q in 𝓕, ∀ k (i : Fin r), i.1 < k → ex q.2 (e i) ∈ ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := by
    filter_upwards [matrix_submodule_bound_combined, t1.eventually exists_extension_matrix_data] with q h1 h2 k i n
    refine ⟨M.iterated_ratio_analytic_criterion _ _ ((id k).1 _ h1.1) _ ((log_104 k i).2 n), finite_generator_algebra _ (M.mem q.2 _ m0) (h1.2 ▸ h2.1) r b (fun i => ex q.2 (e i)) ana_103
      (fun i => ⟨(hb i).1, M.analytic_over_ex_transfer (F.iterated_ratio_analytic_criterion h1.1) (hb i).2.2⟩) ?_ i⟩
    simpa only [map_sub, map_sum, map_add, M.theta_ex_equivariant] using M.analytic_over_ex_transfer (F.iterated_ratio_analytic_criterion h1.1) e0
  have valuation_of_lie_reduction_1 := eventually_all.2 fun j => (lead (τ := fun q i => ψ q.1 (b i)) (γ := fun q i => -2 * c j (ex q.2 (e i)))
    (k := ⟨k j, (hc j).1⟩) (by simpa only [(add _).1, sub_zero, Function.comp_def] using (nonproportional_of_distinct_unit_residues _ (bounded_relation_complexity_of_section_coordinate _).1 _ ⟨none, a0⟩ (hb _).1).comp t1)
    (fun i h => (nonproportional_of_distinct_unit_residues _ (bounded_relation_complexity_of_section_coordinate _).1 _ (bounded_relation_complexity_of_section_coordinate i).1 (ana_103 h)).comp t1) (fun i => ((((c j).continuous_of_finiteDimensional.comp
      (M.cont (e i))).tendsto 0).comp t2).const_mul _) (fun i h => integral_base_of_positive_level.mono fun q u => by
        rw [(hc j).2.2 _ (u _ i h), mul_zero]) (by
      simpa only [sk _ (hc j).1, map_smul, map_add, (hc j).2.2 _ (sU _), add_zero, Function.comp_apply, M.exists_separating_vanishing_polynomial, smul_eq_mul]
        using (hc j).2.1)).eventually_ge_atTop R
  filter_upwards [matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, t1.eventually exists_extension_matrix_data, t1.eventually (l1.eventually hO), t1.eventually exists_square_decomposition_of_quartic]
    with q h1 h2 h3 ⟨h4, g, g1, g2⟩ h5 abv_100
  have k := M.eventually_analytic_orbit_relation q.2 _ _ _ (M.scale_dominates_trace_sum_mul x₀ m0 r e (fun i => Real.exp (ψ q.1 (b i))) valuation_bound_polynomial_eval fun i => Real.exp_pos _)
  refine ⟨_, h5, abv_100, h4, ex q.2 (∑ i, (-2 * (Real.exp (ψ q.1 (b i)) - 1)) • e i), ?_, fun j => (h3 j).trans_eq ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact sum_mem fun i _ => smul_mem _ _ (h2 r i i.2)
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1.2] at g1 g2 ⊢
  convert k using 1
  have u0 := g2 _ _ (M.analytic_over_ex_transfer (F.iterated_ratio_analytic_criterion h1.1) e0)
  have u1 := fun i => g2 _ _ (M.analytic_over_ex_transfer (F.iterated_ratio_analytic_criterion h1.1) (hb i).2.2)
  have mem_subfield_of_algebraic_sequence := fun i => g2 _ _ (M.analytic_over_ex_transfer (F.iterated_ratio_analytic_criterion h1.1) (involution_mem_neg_weight P.toLocalProjectiveCoordinates (hb i).2.2))
  have sum_109 : ∀ i, ψ q.1 (-b i) = -ψ q.1 (b i) := fun i => by
    have := (add q.1).2 _ (bounded_relation_complexity_of_section_coordinate i).1 _ (bounded_relation_complexity_of_section_coordinate i).2 ⟨none, by simpa using a0⟩
    rw [add_neg_cancel, (add _).1] at this
    linarith
  simp only [map_sub, map_sum, map_add, map_smul, u1, mem_subfield_of_algebraic_sequence, sum_109, ← g1, (add _).1, Real.exp_zero, one_smul, Real.exp_neg,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at u0 ⊢
  linear_combination (norm := abel) u0
end BoundedArithmeticTheta

theorem IndicatorDecomposition.exists_bounded_integral_realization {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} {E w h : G} (P : CentralFixedElement κ θ y p) (T : IndicatorDecomposition θ y E w)
    (e : h = (2 : ℝ)⁻¹ • w)
    (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) :
    θ h = -h ∧ ⁅h, ⁅h, ⁅h, y⁆⁆⁆ = ⁅h, y⁆ ∧ (∀ v, ⁅h, v⁆ = v ↔ v ∈ ev w 2) ∧
      ∀ v : G, ⁅h, ⁅h, ⁅h, (4 : ℝ) • ⁅h, ⁅h, v⁆⁆ - v⁆⁆ - ((4 : ℝ) • ⁅h, ⁅h, v⁆⁆ - v)⁆ = 0 := by
  subst e
  refine ⟨by rw [map_smul, T.exi_106 P, smul_neg], ?_, fun v => by rw [mem_matrix_space_eval, smul_lie, inv_smul_eq_iff₀ two_ne_zero],
    fun v => f (LinearMap.ker (ad ((2 : ℝ)⁻¹ • w) * (ad ((2 : ℝ)⁻¹ • w) * ad ((2 : ℝ)⁻¹ • w) - 1) *
      ((4 : ℝ) • (ad ((2 : ℝ)⁻¹ • w) * ad ((2 : ℝ)⁻¹ • w)) - 1))) (fun c x a b => ?_) trivial⟩
  · have := T.mid
    rw [lie_sub, sub_eq_zero] at this
    simp only [smul_lie, lie_smul, this, lie_add, T.top, P.bracket_involution_eigenvector (T.exi_106 P) T.top]
    module
  · simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, smul_lie, lie_smul, lie_sub, b]
    linear_combination (norm := module) a • (8 : ℝ)⁻¹ • x

end finite_scale_index.N.A
