import P.AnalyticBallFilterCondition_M42457
import P.ExistsAlgEquivOfFixedValues_M24144

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
def AffineRelationSystem (𝔮 : Submodule ℝ G) (w : G) : Prop := w ∈ 𝔮 ∧ (∀ z ∈ 𝔮, matrix_transform_compatible z (ev w 2)) ∧
  ∀ v, (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0
omit [TopologicalSpace G] [FiniteDimensional ℝ G] in
theorem ad_quintic_annihilates {w : G} (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) (v : G) :
    (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0 :=
  f (LinearMap.ker _) (fun c x a b => by
    simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, lie_smul, lie_sub, lie_add, b]
    linear_combination (norm := module) a • x) trivial
namespace BoundedArithmeticTheta
variable (M : BoundedArithmeticTheta κ θ ex X p T)
include M
variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, matrix_transform_compatible u S) (exists_spanning_field_generators : matrix_transform_compatible z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * ApproximateQuadraticForm κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ ApproximateQuadraticForm κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → ApproximateQuadraticForm κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → ApproximateQuadraticForm κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub exists_spanning_field_generators red

variable [T2Space G]
theorem main' {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : ArithmeticProjectorData ρ φ₁) (mul_pow_add_sq_le : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      IndicatorDecomposition (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∃ a, AffineRelationSystem (OrbitChartFamily bs a 0) w ∧ ∀ k, GradedDomain ρ (U k) ∧ ∃ w', U k = ev w' 2 ∧ AffineRelationSystem (OrbitChartFamily bs a 0) w') ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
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
  have ok : ∀ k, AffineRelationSystem (OrbitChartFamily bs a 0) (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ x₀ ∘ e) (σ k)) := fun k => ⟨sum_mem fun i _ => smul_mem _ _
    (add_neg_cancel (b i) ▸ F.exists_integral_commutator_expansion _ _ _ (hb i).2.2.1 _ (hb i).2.2.2), (id k).1, ad_quintic_annihilates fun _ => E.exists_auxiliary_scale _⟩
  obtain ⟨B, hB⟩ := M.lie_word_functional_of_index_bounds m0 (exi_200 r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, exi_200 r, fun P => E.exists_auxiliary_scale _, local_congruence_of_intertwining, ?_, rfl, ⟨a, ok r, fun k => ⟨(id k).2, _, rfl, ok k⟩⟩, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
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
end finite_scale_index.N.A
namespace finite_scale_index.N.monodromy_comparison_condition
open Matrix Complex Filter Topology finite_scale_index.L
open NormedSpace (exp)
def PairedRepresentationBounds (D : IsHypersurfacePresentation) (B : ℝ) (Y : complex_coordinate_condition D.n ℝ) : Prop := ∀ x ∈ D.X, ∃ y, D.PeriodUniformization (I • block_mem_lie_algebra_iff Y) x y ∧ (y + (2 : ℝ)⁻¹ • Y) ⬝ᵥ D.exists_exponential_summability x *ᵥ (y + (2 : ℝ)⁻¹ • Y) ≤ B
variable {D : IsHypersurfacePresentation} {m : ℕ} {N : Fin m → complex_coordinate_condition D.n ℤ}
theorem exists_basis_with_inverse_coordinates (s2 : SiegelGeometry.paired_coordinate_locus_1) (P : matrix_transformation_group D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (complex_coordinate_condition D.n ℝ))
    (χ : complex_coordinate_condition D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ x i, bs.repr x i = (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ x) i) ∧ (∀ φ x i, bs.repr x i = 0 → bs.repr (lie_representation_of_adjoint_generation D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.CompatibleValuationFamily P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, evr_100, blm_100⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (complex_coordinate_condition D.n ℝ), (∀ x i, bs.repr x i = (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = exists_congruent_lift_of_small_coordinates ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (lift_mul_inv_and_inv_mul P).1 (lift_mul_inv_and_inv_mul P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.CompatibleValuationFamily P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, evr_100, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : exists_congruent_lift_of_small_coordinates ℝ P⁻¹ = exists_positive_trace_ratio (exists_congruent_lift_of_small_coordinates ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [evr_100, e] at h ⊢
    refine (congrFun ((lifted_matrix_mul_vec _ _).trans (congrArg cartier_operator_of_perfect_field (linear_map_comp_rat_mul_vec φ _ x).symm)) i).trans ?_
    rw [cartier_operator_of_perfect_field, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ a) v = a ⬝ᵥ ((exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * D.exists_exponential_summability y * exists_congruent_lift_of_small_coordinates ℝ P) *ᵥ exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [quotient_mk_eq_of_eventually_eq, mulVec_mulVec, mul_assoc, (lift_mul_inv_and_inv_mul P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have shifted_commutator_sandwich_eq_zero := fun v => k (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (exists_congruent_lift_of_small_coordinates ℝ P), (lift_mul_inv_and_inv_mul P).1, one_mulVec] at shifted_commutator_sandwich_eq_zero
  simp only [evr_100, blm_100]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (shifted_commutator_sandwich_eq_zero x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((shifted_commutator_sandwich_eq_zero v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (exists_congruent_lift_of_small_coordinates ℝ P⁻¹), (lift_mul_inv_and_inv_mul P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

theorem auxiliary_minor_bound : matrix_family_regular_at D := mollify_support_and_fderiv spec_of_arithmetic_atlas joint_weights_integral_and_abs_sum_le_two analytic_derivative_property_1 ContinuousMatrix.exp_ad_mul_vec
  (AnalyticContinuity_9.valuation_lt_one_of_tendsto_zero hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 (AnalyticDerivative_5.mem_of_iterate_smul_relation hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2) ContinuousMatrix.exp_ad_mul_vec)
section
variable {x₀ E w : complex_coordinate_condition D.n ℝ} (M : matrix_family_regular_at D) (m0 : x₀ ∈ D.X) (T : A.IndicatorDecomposition (coordinate_field_condition_matrix D x₀) x₀ E w)
include M m0 T
variable (hN : ∀ j, cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) ∈ A.ev w 2)
include hN
theorem ad_pair_and_triple_eq_zero (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.norm_bound_operator_action (hN i) (hN j)
  have b := (matrix_submodule_bound_combined M m0 T (hN i) (hN j) (hN k)).1
  rw [ad_int_cast_real, ad_int_cast_real, ad_int_cast_real, ← map_mul, ← map_mul] at b
  rw [ad_int_cast_real, show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (g_of_lefschetz_and_symmetric_operators : ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → PairedRepresentationBounds D B (∑ j, t j • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j))))
include g_of_lefschetz_and_symmetric_operators
theorem pos' (ev : continuous_independence_condition_1) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.PeriodUniformization (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j)
  have b : ∑ j, (z j).im • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) ∈ A.ev w 2 ∧ _ := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), g_of_lefschetz_and_symmetric_operators _ h⟩
  rw [matrix_transform_complexity]
  generalize ∑ j, (z j).re • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) = S at a
  generalize ∑ j, (z j).im • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) = Y at b
  obtain ⟨y, k, -⟩ := b.2 x hx
  have c : ad D.L ℂ (block_mem_lie_algebra_iff S) *ᵥ block_mem_lie_algebra_iff Y = 0 := (complex_structure_intertwines_adjoint S Y).trans ((congrArg block_mem_lie_algebra_iff (T.norm_bound_operator_action a b.1)).trans (map_zero (complexify_coordinates _)))
  have e : D.e2 (block_mem_lie_algebra_iff S + I • block_mem_lie_algebra_iff Y) = D.e2 (block_mem_lie_algebra_iff S) * D.e2 (I • block_mem_lie_algebra_iff Y) := (congrArg scaled_matrix_intertwining (ad_add_3 _ _)).trans (scaled_intertwining_add
    (sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, mulVec_smul, c, smul_zero, ad_zero_2]))
    (by simp only [ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, (matrix_submodule_bound_combined M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [ad_smul_of_comm_ring, Matrix.mul_smul, (matrix_submodule_bound_combined M m0 T a a b.1).2, smul_zero]))
  have := real_pair_transform_of_vanishing (g := D.e2 (I • block_mem_lie_algebra_iff Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (matrix_submodule_bound_combined M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem exists_uniform_period_bound_1 (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (exists_uniform_theta_exponent : valuation_tuple_number_field_condition) {K : Set (complex_coordinate_condition D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.PeriodUniformization (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := exists_uniform_theta_exponent D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b : ∑ j, t j • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) ∈ A.ev w 2 ∧ True := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), trivial⟩
  obtain ⟨y', k', q⟩ := g_of_lefschetz_and_symmetric_operators t h x (cp.2 hx)
  rw [sum_imaginary_smul_eq] at k
  obtain rfl := (((weighted_projectors_mul_inverse D).2.2 x (cp.2 hx)).2.2.2 _ y ((weighted_projectors_mul_inverse D).1 _ (by
    rw [ad_smul_of_comm_ring, smul_pow, pow_three' (ad D.L ℂ _), (matrix_submodule_bound_combined M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) from
    funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

end
def LocalConjugateCompatibility (D : IsHypersurfacePresentation) (w : complex_coordinate_condition D.n ℝ) : Prop := ∃ x₀ ∈ D.X, analytic_on_complex_ball.G.IndicatorDecomposition D.L x₀ ((2 : ℝ)⁻¹ • w) ∧ ∃ E, A.IndicatorDecomposition (coordinate_field_condition_matrix D x₀) x₀ E w
theorem exists_subspace_of_eventually_compatible (P : matrix_transformation_group D.n) {c : ℝ} (c0 : 0 < c) (𝒰 : Ultrafilter (complex_coordinate_condition D.n ℝ)) (h : ∀ᶠ y in (𝒰 : Filter _), D.CompatibleValuationFamily P c y) :
    ∃ (J : Set (Fin D.n)) (𝔮 : Submodule ℝ (complex_coordinate_condition D.n ℝ)) (m : ℕ) (w : Option (Fin m) → complex_coordinate_condition D.n ℝ) (S : Fin m → complex_coordinate_condition D.n ℝ)
      (C : Set (complex_coordinate_condition D.n ℝ)) (B : ℝ), (∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ x) i = 0) ∧ m ≤ D.n ∧ LocalConjugateCompatibility D (w none) ∧
      (∀ o, A.AffineRelationSystem 𝔮 (w o) ∧ A.ev (w o) 2 ≤ A.ev (w none) 2 ∧ ∃ V, derivation_residue_set V = A.ev (w o) 2) ∧
      (∀ j, S j ∈ A.ev (w (some j)) 2 ∧ ∀ᶠ Y in 𝓝 (S j), Y ∈ A.ev (w (some j)) 2 → Y ∈ C) ∧
      (∀ (κ : Type) [Fintype κ] (Y : κ → complex_coordinate_condition D.n ℝ) (t : κ → ℝ), (∀ k, Y k ∈ C) → (∀ k, 0 ≤ t k) → PairedRepresentationBounds D B (∑ k, t k • Y k)) ∧
      ∀ᶠ y in (𝒰 : Filter _), ∃ x ∈ D.X, ‖x‖ ≤ B ∧ ∃ t : Fin m → ℝ, (∀ j, 0 ≤ t j) ∧ D.PeriodUniformization (I • block_mem_lie_algebra_iff (∑ j, t j • S j)) x y := by
  have M : matrix_family_regular_at D := auxiliary_minor_bound
  obtain ⟨φ, R⟩ := definable_coordinate_bounds (D := D)
  obtain ⟨bs, χ, C, evr_100, mul_pow_add_sq_le, h0, pow_100⟩ := exists_basis_with_inverse_coordinates SiegelGeometry.paired_coordinate_locus_2 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, -, T, bracket_eq_zero_of_fixed, local_congruence_of_intertwining, v0, vr, ⟨a, ok, weighted_product_pos_and_bound⟩, hs, g_of_lefschetz_and_symmetric_operators, fin⟩ := M.main' bs 𝒰 c0 h0 (S := ⊤) (z := 0)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (h.mono fun y k => ⟨k.1, trivial, pow_100 y k⟩) R mul_pow_add_sq_le
  obtain ⟨p1, p2, -, transpose_mul_form_eq_form_mul⟩ := T.exists_bounded_integral_realization (M.minimal_prime_eq_ker_aeval x₀ m0) rfl bracket_eq_zero_of_fixed
  choose weighted_product_pos_and_bound u u1 mem_subfield_of_algebraic_sequence using weighted_product_pos_and_bound
  have e := fun k => residue_set_subst_hom (weighted_product_pos_and_bound k)
  obtain ⟨m, N, k, c, a1, a2, a3⟩ := RootSubspaces.con_100 _ r (fun k => exists_subst_hom_preserving_constant (V k)) s (fun k => interior (O k)) (fun _ _ u _ v => local_congruence_of_intertwining u v)
    (le_bot_iff.1 (derivation_residue_set_le_iff.1 ((e 0).le.trans (v0.le.trans bot_le)))) fun i u =>
      ⟨(e _).ge (hs i u).1.1, fun n => (hs i u).2.1 ((e _).le n), interior_mem_nhds.2 (hs i u).2.2.1⟩
  refine ⟨{i | a (some i) < 0}, A.OrbitChartFamily bs a 0, m, fun o => o.elim w fun j => u (k j + 1), fun j => cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)), A.uniformized_torsion_subgroup (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D x₀) x₀ w 0,
    max B (‖x₀‖ + 1), fun x => A.mem_orbit_chart_family_iff.trans (forall_congr' fun i => by rw [evr_100, ← not_lt]; exact not_imp_not), by
      simpa using a1.fintype_card_le_finrank, ⟨x₀, m0, ⟨mem_homogeneous_system_1 m0, p1, ?_, mulVec_injective (funext fun v => ?_)⟩, E, T⟩,
    fun o => o.rec ⟨ok, le_rfl, _, (e r).trans vr⟩ fun j => ⟨mem_subfield_of_algebraic_sequence _, (u1 _).ge.trans ((local_congruence_of_intertwining (a2 j).1).trans vr.le), _, (e _).trans (u1 _)⟩,
    fun j => ⟨(u1 _).le (a2 j).2.1, ?_⟩, fun κ _ Y t hY ht x hx => (g_of_lefschetz_and_symmetric_operators x hx _ (A.nonneg_sum_mem_torsion_subgroup hY ht)).imp fun y q =>
      ⟨q.1, ((quotient_mk_eq_of_eventually_eq _ _ _).ge.trans q.2).trans (le_max_left _ _)⟩, (fin _ k c (fun j => ⟨(a2 j).1, (a2 j).2.2.2.1,
        fun v u => (a2 j).2.2.2.2 v ((e _).ge u.1)⟩) 0 _ (Metric.closedBall_mem_nhds x₀ one_pos)).mono
      fun y ⟨x, u1, mem_subfield_of_algebraic_sequence, _, Y, u4, h_loc_20248, h_loc_7277⟩ => ⟨x, mem_subfield_of_algebraic_sequence, (norm_le_of_mem_closedBall u1).trans (le_max_right _ _), _, h_loc_20248,
        a3 Y ((e _).ge u4.1) ▸ h_loc_7277⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact transpose_mul_form_eq_form_mul v
  · obtain ⟨t, t0, q⟩ := (a2 j).2.2.1
    exact ((continuous_const_smul t).continuousAt.eventually (mem_interior_iff_mem_nhds.1 q)).mono fun Y a b =>
      (hs _ (a2 j).1).2.2.2 Y ((u1 _).ge b) t t0 a
end finite_scale_index.N.monodromy_comparison_condition
namespace finite_scale_index.analytic_on_complex_ball.G
open Matrix Filter Topology finite_scale_index.L NormedSpace
theorem exists_five_rational_transforms {D : IsHypersurfacePresentation} {x h : complex_coordinate_condition D.n ℝ} (t : IndicatorDecomposition D.L x h) {X : complex_coordinate_condition D.n ℚ} (hX : cartier_operator_of_perfect_field X ∈ adjoint_conjugate_bracket_coordinates D.L h)
    (e : ∀ u ∈ DifferentialHeightData D.L h 1, ad D.L ℝ (cartier_operator_of_perfect_field X) *ᵥ u = u) : ∃ π : Fin 5 → transform_compatible D.n ℚ,
    (∀ E : Fin 5 → transform_compatible D.n ℝ, (∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (cartier_operator_of_perfect_field X) * E i = (faithful_killing_representation i : ℝ) • E i) ↔ E = fun i => exists_positive_trace_ratio (π i)) ∧
    (∀ u, cartier_operator_of_perfect_field u ∈ DifferentialHeightData D.L h 1 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.OrderedFamilyIso D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  have hx := t.mem
  obtain ⟨g, g', hg, eg, residue_coordinate_1⟩ := t.exists_alg_equiv_of_fixed_values hX e
  have h_loc_561 := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (hg.homogeneous_system_of_integral_extension eg hx).2 (ad_anticommutes_with_scaled_form (h := cartier_operator_of_perfect_field X) (hg.homogeneous_system_of_integral_extension eg hx) (by
    rw [residue_coordinate_1, hg.affine_map_intertwines eg, mulVec_mulVec, mul_assoc, h_loc_561, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = faithful_killing_representation i := fun s m => by
    obtain ⟨v, v0, wed_100⟩ := c.isolate_weight_component s m
    have h2 := (hg.exi_104 eg).exists_integral_commutator_expansion (cartier_operator_of_perfect_field X) v
    rw [wed_100, mulVec_smul, residue_coordinate_1, mulVec_mulVec h, h_loc_561, one_mulVec] at h2
    exact t.prime_ideal_extension_step (fixed_or_fixed_iff_ad_eigenvalue.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (faithful_killing_representation i) • c.E (faithful_killing_representation i) := fun f =>
    (c.ext f (∑ i, f (faithful_killing_representation i) • fun x : ℝ => if x = faithful_killing_representation i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [eq_of_slice_difference_mem.eq_iff]).trans (by simp only [map_sum, map_smul, AuxiliaryHypotheses.E])
  let ι : transform_compatible D.n ℚ →+* transform_compatible D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have cont_diff_at_smul_fderiv_apply : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (faithful_killing_representation i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((faithful_killing_representation i - faithful_killing_representation j)⁻¹ : ℚ) : ℝ) • (id - (faithful_killing_representation j : ℝ) • 1)) fun j _ =>
        ⟨(faithful_killing_representation i - faithful_killing_representation j)⁻¹ • (ad D.L ℚ X - faithful_killing_representation j • 1), by
          show _ = c.F _
          rw [cont_diff_at_smul_fderiv_apply, map_sub, cont_diff_at_smul_fderiv_apply, map_one, map_smul, map_sub, map_smul, map_one, c.id, ad_rat_cast_2]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (faithful_killing_representation i : ℝ) - faithful_killing_representation j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (eq_of_slice_difference_mem.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (eq_of_slice_difference_mem.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun E => ⟨fun ⟨a, b⟩ => funext fun i => mulVec_injective (funext fun v => ?_), ?_⟩, fun u ha => ?_, inj ?_,
    fun i j => inj ?_, fun s s0 => ?_⟩
  · have k : ∀ j, ad D.L ℝ (cartier_operator_of_perfect_field X) *ᵥ E j *ᵥ v = (faithful_killing_representation j : ℝ) • E j *ᵥ v := fun j => by rw [mulVec_mulVec, b, smul_mulVec]
    have := congrArg (c.E (faithful_killing_representation i) *ᵥ · *ᵥ v) a
    simp only [sum_mulVec, mulVec_sum, one_mulVec] at this
    rw [show exists_positive_trace_ratio (π i) = _ from hπ i, ← this, Finset.sum_eq_single i (fun j _ n =>
      c.other_eigenprojection_vanishes (k j) (Rat.cast_injective.ne (eq_of_slice_difference_mem.ne n))) (by simp), c.spectral_projection_fixes_eigenvector (k i)]
  · rintro rfl
    refine ⟨?_, fun i => mulVec_injective (funext fun v => ?_)⟩
    · rw [← map_one c.F, hF]
      exact Finset.sum_congr rfl fun i _ => (hπ i).trans (one_smul _ _).symm
    · beta_reduce
      rw [← mulVec_mulVec, smul_mulVec, show exists_positive_trace_ratio (π i) = _ from hπ i, c.mul_vec_projection_eq_smul]
  · have := c.spectral_projection_fixes_eigenvector (a := faithful_killing_representation 4) ((e _ ha).trans (by rw [show faithful_killing_representation 4 = 1 by norm_num [faithful_killing_representation], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from lifted_matrix_mul_vec _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, AuxiliaryHypotheses.E, AuxiliaryHypotheses.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, eq_of_slice_difference_mem.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := exp_ad_preserves_locus D ((-2 * Real.log s) • cartier_operator_of_perfect_field X)
  rw [ad_smul_of_comm_ring, show (-2 * Real.log s) • ad D.L ℝ (cartier_operator_of_perfect_field X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cont_diff_at_smul_fderiv_apply, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [faithful_killing_representation, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (cartier_operator_of_perfect_field z)
    rw [show ι α *ᵥ _ = _ from lifted_matrix_mul_vec _ _, ad_rat_cast_2, ad_rat_cast_2] at this
    rw [map_mul, map_mul]
    exact this

end finite_scale_index.analytic_on_complex_ball.G
