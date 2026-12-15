module

public import P.PairedIntegralsEqDiagonal_M19709
public import P.EventuallyExistsAlgebraicModel_M18949
import P.MeasureComplFundamentalInterval_M70446
import P.FinCastInjective_M06899
import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense]

omit [W.IsDense] in
private theorem exists_siegel_combination_matrix (D : CommonMeasureFamily W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod p}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {n : σ → ℕ} (hn : Function.Injective n) :
    ∃ g : residue_coordinate_space, ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ α, g • D.indicator_transform_at_six γ (exists_geometric_bound_of_generators p (n α)) = D.indicator_transform_at_six γ (E α) := by
  have names := uniformization_row_sum (Fact.out : p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := conj' names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((joint_iff_marginals_and_independence.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩

set_option linter.unusedSectionVars false in
theorem CommonMeasureFamily.exists_joint_modular_model (D : CommonMeasureFamily W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → characteristic_locus → ZMod p} {E' : (Σ α, Fin (q α)) → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hle_121 : siegel_uniformization_1 fun ω a => E' a ω) : ∃ (M₀ : Fin_101.{0} (padic_matrix_set_transform p)) (φ ψ : M₀.toint_102.Hom W.M.toint_102)
      (hφ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (φ.app Unit S) = Fin_101.eta_100 S)
      (hψ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (ψ.app Unit S) = Fin_101.eta_100 S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // measurable_bounded_on_fundamental_interval p γ} → M₀.F), Mri_100.Pai_100 x x' ∧ ∀ α γ,
        Fin_101.map_mem_cone_of_maps_generators φ hφ (x (α, γ)) = D.indicator_transform_at_six γ.1 (E α) ∧ Fin_101.map_mem_cone_of_maps_generators ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => D.indicator_transform_at_six (γ.1 ∘ eventually_exists_algebraic_model p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := PrimeMeasureBounds_6.exists_quadruple_pair_embeddings σ
  obtain ⟨t, ht⟩ := PrimeMeasureBounds_6.exists_quadruple_pair_embeddings (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := PrimeMeasureBounds_6.common_measure_subobject_bound hq hs ht D
  obtain ⟨g, hg⟩ := exists_siegel_combination_matrix D hE hs.fin_cast_injective
  obtain ⟨g', hg'⟩ := exists_siegel_combination_matrix D hle_121 ht.fin_cast_injective
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.ratio_multiplier_eq g Unit _).trans (hφ S),
    fun S => (W.ratio_multiplier_eq g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos : 0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    simp only [smul_comm g', smul_finset_sum_character_1, hg' _ (PrimeMeasureBounds_6.measurable_bounded_model_comp γ.2 pos)]
theorem invariant_interval_measure_unique (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (eventually_exists_algebraic_model p √2) = m) : m = rea_101 p :=
  PrimeMeasureBounds_6.eq_real_line_measure_of_invariant hp m h0 h1 h

private theorem siegel_uniformization_of_generator_bound (n : ℕ) : siegel_uniformization_1 (exists_geometric_bound_of_generators p n) :=
  (joint_iff_marginals_and_independence.1 (uniformization_row_sum (Fact.out : p.Prime).two_le ⟨fun _ : Unit => n, fun _ _ _ => rfl⟩)).1 ()
private theorem uniformization_pair_of_ne : siegel_uniformization_1 fun ω (l : Fin 2) => exists_geometric_bound_of_generators p l ω :=
  uniformization_row_sum (Fact.out : p.Prime).two_le Fin.valEmbedding

private theorem square_eq_twice_integral (D : CommonMeasureFamily W) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin 2 => D.indicator_transform_at_six γ (exists_geometric_bound_of_generators p l)) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat uniformization_pair_of_ne
  have ske_100 : matrix_family_bilinear_form (D.indicator_transform_at_six γ (exists_geometric_bound_of_generators p 0)) (D.indicator_transform_at_six γ (exists_geometric_bound_of_generators p 1)) = 0 := by
    have := (D.B PrimeMeasureBounds_6.all).bilinear_eq_zero_of_linear_independent hγ hγ (PrimeMeasureBounds_6.linear_independent_pair zero_ne_one)
    rwa [D.link _ _ _ hγ (exponent_ne_zero_1 _), D.link _ _ _ hγ (exponent_ne_zero_1 _), e, e, gram_single_eq, gram_single_eq] at this
  have com_108 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [flat.sum_eq_pair_add_sum_erase zero_ne_one fun l => mem γ l hγ, com_108, sum_character_empty, box_zero_eq_top, norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq,
    D.independent_sum_matrix_estimate hγ hγ (siegel_uniformization_of_generator_bound _), D.independent_sum_matrix_estimate hγ hγ (siegel_uniformization_of_generator_bound _)]
  exact (congrArg (_ + 2 * ·) ske_100).trans (by ring)

private theorem integral_model_transformation (D : CommonMeasureFamily W) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    ∫ μ, (γ μ * γ μ : ℝ) ∂D.m = ∫ μ, (γ (eventually_exists_algebraic_model p √2 μ) * γ (eventually_exists_algebraic_model p √2 μ) : ℝ) ∂D.m := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := D.exists_joint_modular_model (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => exists_geometric_bound_of_generators p 0)
    (E' := fun a => exists_geometric_bound_of_generators p a.2) ((siegel_uniformization_of_generator_bound 0).comp (uniform_fibers_of_equiv (Equiv.funUnique Unit _).symm))
    (uniformization_pair_of_ne.comp (uniform_fibers_of_equiv ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := congrArg (· ^ 2) ((map_preserves_integral_test φ hφ (x ((), ⟨γ, hγ⟩))).trans (map_preserves_integral_test ψ hψ _).symm)
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [← pairing_self_eq_norm_sq, D.independent_sum_matrix_estimate hγ hγ (siegel_uniformization_of_generator_bound 0), gauss_valuation_smul, mul_pow, square_eq_twice_integral D (PrimeMeasureBounds_6.measurable_bounded_model_comp hγ (by positivity))] at e
  simpa using e

theorem CommonMeasureFamily.measure_eq_real_line (D : CommonMeasureFamily W) (hp : 3 ≤ p) : D.m = rea_101 p := by
  obtain ⟨fin, supp, mass⟩ := D.fundamental_measure_spec
  refine invariant_interval_measure_unique hp D.m supp mass (Measure.ext fun A hA => ?_)
  have sq : ∀ μ, ((A.indicator fun _ => (1 : ℝ≥0)) μ * (A.indicator fun _ => (1 : ℝ≥0)) μ : ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h : μ ∈ A <;> simp [h]
  have := integral_model_transformation D ((measurable_bounded_on_fundamental_interval.const 1).ind_100 hA)
  simp only [sq] at this
  rw [integral_indicator_one hA] at this
  rw [Measure.map_apply (PrimeMeasureBounds_6.measurable_parameter_map _) hA, ← measureReal_eq_measureReal_iff, this,
    ← integral_indicator_one (PrimeMeasureBounds_6.measurable_parameter_map _ hA)]
  rfl

end Ari_102.PrimeLocalAnalysis
