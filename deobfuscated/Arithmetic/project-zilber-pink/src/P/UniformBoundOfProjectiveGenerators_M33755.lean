module

public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
import P.AlgebraicIndependentOfAdjoinEqTop_M96917

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

open MetricCone
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u}
  [CompleteValuedLattice N]
def Mri_100.ultrafilter_family_condition (𝒰 : Ultrafilter I) (x : ∀ i, Mri_100 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε
namespace CompleteValuedLattice.UltraproductQuotient
variable (U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N)
theorem complete_filtration_of_lower_steps {x : ∀ i, Mri_100 (L i)} (h : Mri_100.ultrafilter_family_condition 𝒰 x) :
    IsCompleteFiltration fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b :=
  ContinuousIntegration_3.complete_filtration_of_ultrafilter U h
open Classical in
def uniform_bound_of_projective_generators (x : ∀ i, Mri_100 (L i)) : Mri_100 N :=
  if h : Mri_100.ultrafilter_family_condition 𝒰 x then
    Mri_100.reindex_bounded_family (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.complete_filtration_of_lower_steps h)
  else 0
variable {x y : ∀ i, Mri_100 (L i)}
theorem ultrafilter_step (h : Mri_100.ultrafilter_family_condition 𝒰 x) (a : ℝ) :
    (U.uniform_bound_of_projective_generators x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [uniform_bound_of_projective_generators, dif_pos h]
private theorem filter_limit_of_ultrafilter_condition (h : Mri_100.ultrafilter_family_condition 𝒰 x) : ContinuousIntegration_3.represents_ultralimit U x (U.uniform_bound_of_projective_generators x) :=
  ⟨h, U.ultrafilter_step h⟩
private theorem padic_limit_eq_of_congruent {z : Mri_100 N} (h : ContinuousIntegration_3.represents_ultralimit U x z) :
    Mri_100.ultrafilter_family_condition 𝒰 x ∧ U.uniform_bound_of_projective_generators x = z :=
  ⟨h.small_range_measure_transfer, (U.filter_limit_of_ultrafilter_condition h.small_range_measure_transfer).plane_interpolation_bound h⟩
theorem filter_value_congr (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.uniform_bound_of_projective_generators x = U.uniform_bound_of_projective_generators y := by
  by_cases hx : Mri_100.ultrafilter_family_condition 𝒰 x
  · exact (U.padic_limit_eq_of_congruent ((U.filter_limit_of_ultrafilter_condition hx).congr h)).2.symm
  · have hy : ¬Mri_100.ultrafilter_family_condition 𝒰 y := fun hy => hx (ContinuousIntegration_3.ultrafilter_family_condition.congr hy (h.mono fun _ => Eq.symm))
    rw [uniform_bound_of_projective_generators, uniform_bound_of_projective_generators, dif_neg hx, dif_neg hy]
theorem tendsto_bilinear_form_1 (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (hy : Mri_100.ultrafilter_family_condition 𝒰 y) :
    Tendsto (fun i => matrix_family_bilinear_form (x i) (y i)) 𝒰 (𝓝 (matrix_family_bilinear_form (U.uniform_bound_of_projective_generators x) (U.uniform_bound_of_projective_generators y))) :=
  (U.filter_limit_of_ultrafilter_condition hx).tendsto_bilinear_form_1 (U.filter_limit_of_ultrafilter_condition hy)
theorem tendsto_dist_lift (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (hy : Mri_100.ultrafilter_family_condition 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.uniform_bound_of_projective_generators x) (U.uniform_bound_of_projective_generators y))) :=
  (U.filter_limit_of_ultrafilter_condition hx).tendsto_dist_lift (U.filter_limit_of_ultrafilter_condition hy)
theorem tendsto_scaled_values_of_submodule_limit (hx : Mri_100.ultrafilter_family_condition 𝒰 x) :
    Tendsto (fun i => isi_100 (x i)) 𝒰 (𝓝 (isi_100 (U.uniform_bound_of_projective_generators x))) :=
  (U.filter_limit_of_ultrafilter_condition hx).tendsto_scaled_values_of_submodule_limit
theorem tendsto_projective_generators (hx : Mri_100.ultrafilter_family_condition 𝒰 x) : Tendsto (fun i => (x i).mul_volume_ball_le_lintegral_of_circle_average) 𝒰 (𝓝 (U.uniform_bound_of_projective_generators x).mul_volume_ball_le_lintegral_of_circle_average) :=
  (U.filter_limit_of_ultrafilter_condition hx).tendsto_projective_generators
theorem _root_.Ari_102.Mri_100.ultrafilter_family_condition.complete_filtration_of_local_constancy (A : ℝ≥0)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).prime_weight_bound_of_uniform_estimate A = x i) : Mri_100.ultrafilter_family_condition 𝒰 x :=
  fun ε hε => ⟨A, h.mono fun i hi => by rw [hi, dist_self]; exact hε.le⟩
theorem _root_.Ari_102.Mri_100.ultrafilter_family_condition.limit_model_of_dist_div_tendsto_zero
    (h : ∀ ε > 0, ∃ y, Mri_100.ultrafilter_family_condition 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    Mri_100.ultrafilter_family_condition 𝒰 x :=
  ContinuousIntegration_3.ultrafilter_family_condition.limit_model_of_dist_div_tendsto_zero h
theorem _root_.Ari_102.Mri_100.ultrafilter_family_condition.ultrafilter_family_condition_congr {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {x' : ∀ i, Mri_100 (L' i)}
    (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).exists_computable_theta_level = (x i).exists_computable_theta_level) : Mri_100.ultrafilter_family_condition 𝒰 x' :=
  ContinuousIntegration_3.ultrafilter_family_condition.ultrafilter_family_condition_congr hx h
theorem _root_.Ari_102.Mri_100.ultrafilter_family_condition.ultrafilter_condition_of_eventually_eq {μ : Measure ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).exists_computable_theta_level = μ) : Mri_100.ultrafilter_family_condition 𝒰 x :=
  ContinuousIntegration_3.ultrafilter_family_condition.ultrafilter_condition_of_eventually_eq h
theorem ultralimit_pair_add (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (hy : Mri_100.ultrafilter_family_condition 𝒰 y) :
    Mri_100.ultrafilter_family_condition 𝒰 (fun i => x i ⊞₂ y i) ∧ U.uniform_bound_of_projective_generators (fun i => x i ⊞₂ y i) = U.uniform_bound_of_projective_generators x ⊞₂ U.uniform_bound_of_projective_generators y :=
  U.padic_limit_eq_of_congruent ((U.filter_limit_of_ultrafilter_condition hx).box (U.filter_limit_of_ultrafilter_condition hy))
theorem projective_generator_scaling (hx : Mri_100.ultrafilter_family_condition 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    Mri_100.ultrafilter_family_condition 𝒰 (fun i => t i • x i) ∧ U.uniform_bound_of_projective_generators (fun i => t i • x i) = τ • U.uniform_bound_of_projective_generators x :=
  U.padic_limit_eq_of_congruent ((U.filter_limit_of_ultrafilter_condition hx).smul ht)
theorem ultralimit_scalar_action (hx : Mri_100.ultrafilter_family_condition 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    Mri_100.ultrafilter_family_condition 𝒰 (fun i => (x i).represents_ultralimit_scalar_action (c i)) ∧
      U.uniform_bound_of_projective_generators (fun i => (x i).represents_ultralimit_scalar_action (c i)) = (U.uniform_bound_of_projective_generators x).represents_ultralimit_scalar_action γ :=
  U.padic_limit_eq_of_congruent ((U.filter_limit_of_ultrafilter_condition hx).represents_ultralimit_scalar_action hc)
theorem residual_independence_ultralimit (S : ∀ i, L i) :
    Mri_100.ultrafilter_family_condition 𝒰 (fun i => Mri_100.algebraic_independent_of_adjoin_eq_top (S i)) ∧ U.uniform_bound_of_projective_generators (fun i => Mri_100.algebraic_independent_of_adjoin_eq_top (S i)) = Mri_100.algebraic_independent_of_adjoin_eq_top (U.cls S) :=
  U.padic_limit_eq_of_congruent (ContinuousIntegration_3.represents_ultralimit.algebraic_independent_of_adjoin_eq_top U S)
theorem filtration_map_preserves_constants (c : ℝ) : Mri_100.ultrafilter_family_condition 𝒰 (fun i => (Mri_100.const c : Mri_100 (L i))) ∧
    U.uniform_bound_of_projective_generators (fun _ => Mri_100.const c) = Mri_100.const c :=
  U.padic_limit_eq_of_congruent (ContinuousIntegration_3.represents_ultralimit.const U c)
theorem projective_weight_bound_eq (hx : Mri_100.ultrafilter_family_condition 𝒰 x) (A : ℝ≥0) :
    U.uniform_bound_of_projective_generators (fun i => (x i).prime_weight_bound_of_uniform_estimate A) = (U.uniform_bound_of_projective_generators x).prime_weight_bound_of_uniform_estimate A :=
  (U.padic_limit_eq_of_congruent ((U.filter_limit_of_ultrafilter_condition hx).prime_weight_bound_of_uniform_estimate A)).2
theorem ultraproduct_valuation_compatibility {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N']
    (U' : CompleteValuedLattice.UltraproductQuotient 𝒰 L' N') (f : ∀ i, L i →o L' i) (wed_100 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N') (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) (hx : Mri_100.ultrafilter_family_condition 𝒰 x) :
    Mri_100.ultraproduct_order_hom_transfer F hV hT (U.uniform_bound_of_projective_generators x) = U'.uniform_bound_of_projective_generators fun i => Mri_100.ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) (x i) :=
  (U'.padic_limit_eq_of_congruent ((U.filter_limit_of_ultrafilter_condition hx).ultraproduct_order_hom_transfer U' f wed_100 ht F hV hT hF)).2.symm
theorem filtration_ultraproduct_transfer {L₀ : Type*} [CompleteValuedLattice L₀] (f : ∀ i, L₀ →o L i) (wed_100 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : Mri_100 L₀) :
    Mri_100.ultraproduct_order_hom_transfer F hV hT z = U.uniform_bound_of_projective_generators fun i => Mri_100.ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) z :=
  (U.padic_limit_eq_of_congruent (ContinuousIntegration_3.represents_ultralimit.matrix_bound_of_split_map f wed_100 ht F hV hT hF z)).2.symm
theorem exists_computable_monotone_filtration_bound (C : ℝ) (_h : ∀ i, paired_integrals_eq_diagonal (L i) ≤ C) : ∃ lim : (∀ i, Mri_100 (L i)) → Mri_100 N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I),
        dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε ∧ dist (y i) ((y i).prime_weight_bound_of_uniform_estimate A) ≤ ε) →
      matrix_family_bilinear_form (lim x) (lim y) = exists_pointwise_ultrafilter_limit 𝒰 (fun i => matrix_family_bilinear_form (x i) (y i)) ∧
        lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.uniform_bound_of_projective_generators, fun x y h => ?_⟩
  have hx : Mri_100.ultrafilter_family_condition 𝒰 x := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.1
  have hy : Mri_100.ultrafilter_family_condition 𝒰 y := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.2
  exact ⟨(filter_value_eq_of_corner_bounds (U.tendsto_bilinear_form_1 hx hy)).symm, (U.ultralimit_pair_add hx hy).2, U.ultrafilter_step hx⟩
end CompleteValuedLattice.UltraproductQuotient

end Ari_102
