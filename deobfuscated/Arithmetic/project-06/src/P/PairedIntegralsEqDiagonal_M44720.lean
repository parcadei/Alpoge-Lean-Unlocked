module

public import P.DisjointAverageNormDistBounds_M65106
public import P.LocalComponentLifting_M74226
import P.ExistsUniformTraceBound_M37829
import P.RepresentsUltralimitScalarAction_M58294
import P.NormKroneckerEqMul_M07387

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {G : Type} [Group G]
def ultrafilter_bounded {I : Type} (𝒰 : Ultrafilter I) {N : I → Fin_101.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε
structure SubobjectUltraproduct {I : Type} (𝒰 : Ultrafilter I) (N : I → Fin_101.{0} K) (Ω : Fin_101.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  class_inf : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  submodule_transfer_sup : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  submodule_family_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S, cls κ (fun i => (S i).map t) = (cls ι S).map t
  matrix_map_commutes_with_family : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).exi_108 t) = (cls κ S).exi_108 t
  class_top : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  submodule_transfer_invariant_eq : ∀ ι [Fintype ι] S, Fin_101.eta_100 (cls ι S) = exists_pointwise_ultrafilter_limit 𝒰 fun i => Fin_101.eta_100 (S i)
  lim : (∀ i, (N i).F) → Ω.F
  ultrafilter_step : ∀ x, ultrafilter_bounded 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → Fin_101.{0} K} {M Ω Ω' : Fin_101.{0} K}
private theorem ultrafilter_bounded_smul {x : ∀ i, (N i).F} (t : ℝ≥0) (hx : ultrafilter_bounded 𝒰 x) : ultrafilter_bounded 𝒰 fun i => t • x i := by
  obtain rfl | ht := eq_or_ne t 0
  · exact ContinuousIntegration_3.ultrafilter_family_condition.scale_radius_of_rounded_steps (.of_forall fun i => by rw [MetricCone.zero_smul']; exact Mri_100.bounded_filtration_zero)
  · intro ε hε
    have pos : (0 : ℝ) < t := by positivity
    obtain ⟨A, hA⟩ := hx (ε / t) (by positivity)
    refine ⟨t * A, hA.mono fun i hi => ?_⟩
    rwa [Mri_100.prime_weight_mul_1 ht, MetricCone.dist_smul_smul, ← le_div_iff₀' pos]
private theorem formally_etale_derivation_extension {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊥, fun i hi => dite_eq_left hi⟩
theorem exists_subobject_ultraproduct (𝒰 : Ultrafilter I) (N : I → Fin_101.{0} K) (h : ∀ i, (N i).paired_integrals_eq_diagonal = 1) :
    ∃ Ω, Nonempty (SubobjectUltraproduct 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := Fin_101.exists_complete_valued_lattice_ultraproduct_1 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨{
    cls _ _ := V.exists_multiple_of_eigenvalue_mem
    surj _ _ := V.surjective_quotient_comp_left
    class_inf _ _ := V.class_inf
    submodule_transfer_sup _ _ := V.submodule_transfer_sup
    submodule_family_map := V.submodule_family_map
    matrix_map_commutes_with_family := V.matrix_map_commutes_with_family
    class_top _ _ := V.class_top
    submodule_transfer_invariant_eq _ _ := V.submodule_transfer_invariant_eq
    lim := V.uniform_bound_of_projective_generators
    ultrafilter_step _ hx := (V.submodule_ultraproduct_quotient Unit).ultrafilter_step hx }⟩⟩
namespace SubobjectUltraproduct
variable (U : SubobjectUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).paired_integrals_eq_diagonal = 1)
theorem closure_bot (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by simp only [Fin_101.val_eq_ratio_multiplier, U.submodule_transfer_invariant_eq, Fin_101.bottom_weight_eq_zero, ultrafilter_limit_const, le_refl])
private theorem exists_map_product_class : ∃ φ : (int_102.wei_100 fun i => (N i).toint_102).Hom Ω.toint_102,
    ∀ ι [Fintype ι] S, φ.app ι (int_102.product_subobject_1 S) = U.cls ι S := by
  choose π hπ using fun i => int_102.exists_product_projection (N := fun i => (N i).toint_102) i
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι fun i => (π i).app ι A, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (funext fun i => hπ i ι S)⟩
  · exact (congrArg _ (funext fun i => (π i).app_sup A B)).trans (U.submodule_transfer_sup ι _ _)
  · exact (congrArg _ (funext fun i => (π i).app_inf A B)).trans (U.class_inf ι _ _)
  · exact (congrArg _ (funext fun i => (π i).app_top)).trans (U.class_top ι)
  · exact (congrArg _ (funext fun i => (π i).app_bot)).trans (U.closure_bot ι)
  · exact (congrArg _ (funext fun i => (π i).map_polynomial_action t A)).trans (U.submodule_family_map t _)
  · exact (congrArg _ (funext fun i => (π i).matrix_identity_2 t A)).trans (U.matrix_map_commutes_with_family t _)
include h in
theorem exists_ultraproduct_quotient_realization : ∃ V : Fin_101.UltraproductQuotient 𝒰 N Ω, (∀ ι [Fintype ι] S, V.exists_multiple_of_eigenvalue_mem S = U.cls ι S) ∧
    ∀ x, ultrafilter_bounded 𝒰 x → V.uniform_bound_of_projective_generators x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.exists_map_product_class
  let V : Fin_101.UltraproductQuotient 𝒰 N Ω :=
    { hom := φ
      surj ι _ A := let ⟨S, hS⟩ := U.surj ι A; ⟨int_102.product_subobject_1 S, (hφ ι S).trans hS⟩
      app_preserves_bound ι _ S A hA := by
        rw [show A = int_102.product_subobject_1 S from int_102.Sub.ext fun x => (hA x).trans int_102.mem_pi_submodule_iff.symm, hφ, U.submodule_transfer_invariant_eq]
      bdd := ⟨1, .of_forall fun i => (h i).le⟩ }
  refine ⟨V, hφ, fun x hx => Mri_100.ext (funext fun t => ?_)⟩
  rw [U.ultrafilter_step x hx, (V.submodule_ultraproduct_quotient Unit).ultrafilter_step hx]
  exact biInf_congr fun s _ => hφ Unit _
include U h
theorem paired_integrals_eq_diagonal : Ω.paired_integrals_eq_diagonal = 1 := by
  obtain ⟨V, -⟩ := U.exists_ultraproduct_quotient_realization h
  exact tendsto_nhds_unique V.tendsto_scaled_residue_pairing (tendsto_const_nhds.congr fun i => (h i).symm)
theorem tendsto_bilinear_form_1 {x y} (hx : ultrafilter_bounded 𝒰 x) (hy : ultrafilter_bounded 𝒰 y) :
    Tendsto (fun i => matrix_family_bilinear_form (x i) (y i)) 𝒰 (𝓝 (matrix_family_bilinear_form (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.exists_ultraproduct_quotient_realization h
  rw [← lim x hx, ← lim y hy]
  exact (V.submodule_ultraproduct_quotient Unit).tendsto_bilinear_form_1 hx hy
theorem tendsto_dist_lift {x y} (hx : ultrafilter_bounded 𝒰 x) (hy : ultrafilter_bounded 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.exists_ultraproduct_quotient_realization h
  rw [← lim x hx, ← lim y hy]
  exact (V.submodule_ultraproduct_quotient Unit).tendsto_dist_lift hx hy
theorem tendsto_projective_generators {x} (hx : ultrafilter_bounded 𝒰 x) : Tendsto (fun i => (x i).mul_volume_ball_le_lintegral_of_circle_average) 𝒰 (𝓝 (U.lim x).mul_volume_ball_le_lintegral_of_circle_average) := by
  obtain ⟨V, -, lim⟩ := U.exists_ultraproduct_quotient_realization h
  rw [← lim x hx]
  exact (V.submodule_ultraproduct_quotient Unit).tendsto_projective_generators hx
theorem ultralimit_pair_add {x y} (hx : ultrafilter_bounded 𝒰 x) (hy : ultrafilter_bounded 𝒰 y) : U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, lim⟩ := U.exists_ultraproduct_quotient_realization h
  obtain ⟨eq_zero_of_mem_kernel, e⟩ := (V.submodule_ultraproduct_quotient Unit).ultralimit_pair_add hx hy
  rwa [← lim x hx, ← lim y hy, ← lim _ eq_zero_of_mem_kernel]
theorem projective_generator_scaling (t : ℝ≥0) {x} (hx : ultrafilter_bounded 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, lim⟩ := U.exists_ultraproduct_quotient_realization h
  obtain ⟨eq_zero_of_mem_kernel, e⟩ := (V.submodule_ultraproduct_quotient Unit).projective_generator_scaling hx (tendsto_const_nhds (x := t))
  rwa [← lim x hx, ← lim _ eq_zero_of_mem_kernel]
theorem projective_weight_bound_eq (A : ℝ≥0) {x} (hx : ultrafilter_bounded 𝒰 x) : U.lim (fun i => (x i).prime_weight_bound_of_uniform_estimate A) = (U.lim x).prime_weight_bound_of_uniform_estimate A := by
  obtain ⟨V, -, lim⟩ := U.exists_ultraproduct_quotient_realization h
  rw [← lim x hx, ← lim _ (ContinuousIntegration_3.ultrafilter_family_condition.scale_radius_of_rounded_steps (.of_forall fun i => Mri_100.bounded_filtration_truncate (x i) A))]
  exact (V.submodule_ultraproduct_quotient Unit).projective_weight_bound_eq hx A
private theorem ultralimit_inductive_mean {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, ultrafilter_bounded 𝒰 (x n)) (n : ℕ) :
    ultrafilter_bounded 𝒰 (fun i => inductive_mean (fun k => x k i) n) ∧
      U.lim (fun i => inductive_mean (fun k => x k i) n) = inductive_mean (fun k => U.lim (x k)) n := by
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    simp only [inductive_mean, geodesic_eq_weighted_pair _ _ ht]
    refine ⟨ContinuousIntegration_3.ultrafilter_family_condition.box (ultrafilter_bounded_smul _ ih.1) (ultrafilter_bounded_smul _ (hx _)), ?_⟩
    rw [U.ultralimit_pair_add h (ultrafilter_bounded_smul _ ih.1) (ultrafilter_bounded_smul _ (hx _)), U.projective_generator_scaling h _ ih.1, U.projective_generator_scaling h _ (hx _), ih.2]
theorem ultrafilter_bounded_coordinate_limit {x : ℕ → ∀ i, (N i).F} (hx : ultrafilter_bounded 𝒰 (x 0)) (he : ∀ i, sequence_condition fun n => x n i)
    (hl : ∀ n i, (x n i).exists_computable_theta_level = (x 0 i).exists_computable_theta_level) (lie_bracket_eq_zero_of_ne : sequence_condition fun n => U.lim (x n)) :
    ultrafilter_bounded 𝒰 (fun i => transcendence_under_algebraic_extension fun n => x n i) ∧ U.lim (fun i => transcendence_under_algebraic_extension fun n => x n i) = transcendence_under_algebraic_extension fun n => U.lim (x n) := by
  have mean := U.ultralimit_inductive_mean h fun n => Mri_100.ultrafilter_family_condition.ultrafilter_family_condition_congr hx (.of_forall (hl n))
  obtain ⟨V, -, -⟩ := U.exists_ultraproduct_quotient_realization h
  obtain ⟨B, hB⟩ := (((V.submodule_ultraproduct_quotient Unit).tendsto_scaled_values_of_submodule_limit hx).pow 2).isBoundedUnder_le
  have comparison_value : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I),
      dist (inductive_mean (fun k => x k i) n) (transcendence_under_algebraic_extension fun k => x k i) ≤ √(B / (n + 1)) := fun n => by
    filter_upwards [eventually_map.1 hB] with i hi
    refine Real.le_sqrt_of_sq_le (((he i).inductive_mean_dist_sq_le_1 n).trans ?_)
    gcongr
    linarith [(he i).squared_norm_difference_identity 0, sq_nonneg (isi_100 (transcendence_under_algebraic_extension fun k => x k i))]
  have small : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have eq_zero_of_mem_kernel : ultrafilter_bounded 𝒰 fun i => transcendence_under_algebraic_extension fun n => x n i := Mri_100.ultrafilter_family_condition.limit_model_of_dist_div_tendsto_zero fun ε hε => by
    obtain ⟨n, hn⟩ := (small.eventually (eventually_le_nhds hε)).exists
    exact ⟨_, (mean n).1, (comparison_value n).mono fun i hi => (dist_comm _ _).trans_le (hi.trans hn)⟩
  refine ⟨eq_zero_of_mem_kernel, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) lie_bracket_eq_zero_of_ne.tendsto_of_controlled_product⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) small
  rw [← (mean n).2]
  exact le_of_tendsto (U.tendsto_dist_lift h (mean n).1 eq_zero_of_mem_kernel) (comparison_value n)
theorem base_preserving_action_on_lattice (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i) (b : ∀ i, AdmissibleSubobjectAction (Γ i) (N i)) :
    ∃ a : AdmissibleSubobjectAction G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, cls, -⟩ := U.exists_ultraproduct_quotient_realization h
  simp only [← cls]
  obtain ⟨B, hB⟩ := V.base_preserving_action_on_lattice (G := fun i => Γ i) fun i => ⟨(b i).toAdmissibleSubobjectAction, (b i).eta_100⟩
  have germ : ∀ {σ τ : ∀ i, Γ i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := V.surjective_quotient_comp_left S
    rw [hB, hB]
    exact V.cls_eq_of_eventually_eq (e.mono fun i hi => by rw [hi])
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g i (hg : g ∈ Γ i), π g i = ⟨g, hg⟩ := fun g i hg => dite_eq_left hg
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.eta_100 (π g)⟩,
    fun g ι _ S T e => ?_⟩
  · exact (germ (.of_forall fun i => hπ 1 i (one_mem _)) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hΓ g, hΓ g'] with i h₁ h₂
    rw [Pi.mul_apply, hπ g i h₁, hπ g' i h₂, hπ _ i (mul_mem h₁ h₂)]
    rfl
  · refine (V.cls_eq_of_eventually_eq ?_).trans (hB (π g) ι S).symm
    filter_upwards [e] with i ⟨hg, hi⟩
    rw [hi, hπ g i hg]
theorem exists_ultraproduct_submodule_map (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, Fin_101.MeasurePreservingSubmoduleMap M (N i)) :
    ∃ D : Fin_101.MeasurePreservingSubmoduleMap M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).transfer_invariant_valuation_predicate ι S) → D.transfer_invariant_valuation_predicate ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).adjoint_sub_eq_smul_imaginary_unit x) →
        ultrafilter_bounded 𝒰 y ∧ D.adjoint_sub_eq_smul_imaginary_unit x = U.lim y := by
  obtain ⟨V, cls, -⟩ := U.exists_ultraproduct_quotient_realization h
  have le : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i ≤ T i) → V.exists_multiple_of_eigenvalue_mem S ≤ V.exists_multiple_of_eigenvalue_mem T := fun e =>
    inf_eq_left.1 ((V.class_inf _ _).symm.trans (V.cls_eq_of_eventually_eq (mem_of_superset hs fun i hi => inf_eq_left.2 (e i hi))))
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.exists_multiple_of_eigenvalue_mem S = V.exists_multiple_of_eigenvalue_mem T := fun e =>
    V.cls_eq_of_eventually_eq (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => formally_etale_derivation_extension s fun i hi => (d i hi).transfer_invariant_valuation_predicate ι A
  let D : Fin_101.MeasurePreservingSubmoduleMap M Ω :=
    { transfer_invariant_valuation_predicate ι _ := ⟨fun A => V.exists_multiple_of_eigenvalue_mem (F ι A), fun A B hAB => le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact ((d i hi).transfer_invariant_valuation_predicate ι).mono hAB⟩
      rank_transport_eq ι _ A := (V.submodule_transfer_invariant_eq _).trans ((ultrafilter_limit_congr (mem_of_superset hs fun i hi => by
        rw [Set.mem_ofPred_eq, hF _ _ i hi, (d i hi).rank_transport_eq])).trans (ultrafilter_limit_const _))
      top_valuation_decomposition ι _ := (eq fun i hi => (hF _ _ i hi).trans ((d i hi).top_valuation_decomposition ι)).trans V.class_top
      map_le t A := (V.submodule_family_map t _).ge.trans (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).map_le t A)
      le_comap t B := (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).le_comap t B).trans (V.matrix_map_commutes_with_family t _).le
      transfer_sum_index A B := (eq fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi, hF _ _ i hi, (d i hi).transfer_sum_index]).trans (V.ultralimit_sum_submodules _ _) }
  have transfer_invariant_valuation_predicate : ∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (d i hi).transfer_invariant_valuation_predicate ι S) →
      D.transfer_invariant_valuation_predicate ι S = U.cls ι T := fun ι _ S T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)
  refine ⟨D, transfer_invariant_valuation_predicate, fun x y e => ?_⟩
  have eq_zero_of_mem_kernel : ultrafilter_bounded 𝒰 y := Mri_100.ultrafilter_family_condition.ultrafilter_condition_of_eventually_eq (μ := x.exists_computable_theta_level) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, theta_level_mul_imaginary_unit])
  refine ⟨eq_zero_of_mem_kernel, Mri_100.ext (funext fun t => ?_)⟩
  rw [U.ultrafilter_step y eq_zero_of_mem_kernel, (D.adjoint_sub_eq_smul_imaginary_unit x).left]
  exact biInf_congr fun r _ => transfer_invariant_valuation_predicate Unit (x.step r) _ fun i hi => by rw [e i hi]; rfl
theorem exists_group_hom_of_mul_on_points (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toint_102.Hom (N i).toint_102)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := N i) ((φ i hi).app ι S) = Fin_101.eta_100 S) :
    ∃ Φ : M.toint_102.Hom Ω.toint_102, ∀ ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := Ω) (Φ.app ι S) = Fin_101.eta_100 S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) → Φ.app ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.exists_ultraproduct_quotient_realization h
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.exists_multiple_of_eigenvalue_mem S = V.exists_multiple_of_eigenvalue_mem T := fun e =>
    V.cls_eq_of_eventually_eq (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => formally_etale_derivation_extension (N := N) s fun i hi => (φ i hi).app ι A
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => V.exists_multiple_of_eigenvalue_mem (F ι A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => ⟨?_, fun T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)⟩⟩
  · exact (eq fun i hi => by simp only [Pi.sup_apply, hF _ _ i hi, int_102.Hom.app_sup]).trans (V.submodule_transfer_sup _ _)
  · exact (eq fun i hi => by simp only [Pi.inf_apply, hF _ _ i hi, int_102.Hom.app_inf]).trans (V.class_inf _ _)
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).app_top).trans V.class_top
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).app_bot).trans V.closure_bot
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).map_polynomial_action]).trans (V.submodule_family_map t _)
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).matrix_identity_2]).trans (V.matrix_map_commutes_with_family t _)
  · exact (V.submodule_transfer_invariant_eq _).trans ((ultrafilter_limit_congr (mem_of_superset hs fun i hi => by
      rw [Set.mem_ofPred_eq, hF _ _ i hi, hφ])).trans (ultrafilter_limit_const _))
private theorem ultraproduct_map_compatibility (U' : SubobjectUltraproduct 𝒰 N' Ω') (d : ∀ i, Fin_101.MeasurePreservingSubmoduleMap (N i) (N' i)) (D : Fin_101.MeasurePreservingSubmoduleMap Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.transfer_invariant_valuation_predicate ι (U.cls ι S) = U'.cls ι fun i => (d i).transfer_invariant_valuation_predicate ι (S i)) {x} (hx : ultrafilter_bounded 𝒰 x) :
    D.adjoint_sub_eq_smul_imaginary_unit (U.lim x) = U'.lim fun i => (d i).adjoint_sub_eq_smul_imaginary_unit (x i) := by
  obtain ⟨V, cls, lim⟩ := U.exists_ultraproduct_quotient_realization h
  obtain ⟨V', cls', lim'⟩ := U'.exists_ultraproduct_quotient_realization fun i => (total_mass_eq_of_measure_map (d i)).trans (h i)
  rw [← lim x hx, ← lim' _ (Mri_100.ultrafilter_family_condition.ultrafilter_family_condition_congr hx (.of_forall fun i => theta_level_mul_imaginary_unit (d i) (x i)))]
  exact V.ultraproduct_map_compatibility V' d (fun ι _ S => by rw [cls, cls', hD]) hx
theorem ultralimit_preserves_valuation (U' : SubobjectUltraproduct 𝒰 N' Ω') (d : ∀ i, Fin_101.MeasurePreservingSubmoduleMap (N i) (N' i)) :
    ∃ D : Fin_101.MeasurePreservingSubmoduleMap Ω Ω', (∀ ι [Fintype ι] S, D.transfer_invariant_valuation_predicate ι (U.cls ι S) = U'.cls ι fun i => (d i).transfer_invariant_valuation_predicate ι (S i)) ∧
      ∀ x, ultrafilter_bounded 𝒰 x → D.adjoint_sub_eq_smul_imaginary_unit (U.lim x) = U'.lim fun i => (d i).adjoint_sub_eq_smul_imaginary_unit (x i) := by
  obtain ⟨V, cls, -⟩ := U.exists_ultraproduct_quotient_realization h
  obtain ⟨V', cls', -⟩ := U'.exists_ultraproduct_quotient_realization fun i => (total_mass_eq_of_measure_map (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.exists_ultraproduct_submodule_map V' d
  simp only [cls, cls'] at hD
  exact ⟨D, hD, fun x hx => U.ultraproduct_map_compatibility h U' d D hD hx⟩
end SubobjectUltraproduct
theorem ultrafilter_bounded.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).paired_integrals_eq_diagonal = 1) (hx : ultrafilter_bounded 𝒰 x) (hy : ultrafilter_bounded 𝒰 y) :
    ultrafilter_bounded 𝒰 fun i => x i ⊞₂ y i := ContinuousIntegration_3.ultrafilter_family_condition.box hx hy
theorem ultrafilter_bounded.const (x : M.F) : ultrafilter_bounded 𝒰 (N := fun _ => M) fun _ => x :=
  Mri_100.ultrafilter_family_condition.ultrafilter_condition_of_eventually_eq (.of_forall fun _ => rfl)
theorem ultrafilter_bounded.ultrafilter_family_condition_congr {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : ultrafilter_bounded 𝒰 x) (h : ∀ i, (y i).exists_computable_theta_level = (x i).exists_computable_theta_level) :
    ultrafilter_bounded 𝒰 y := Mri_100.ultrafilter_family_condition.ultrafilter_family_condition_congr hx (.of_forall h)

structure ScaleUltraproductExtension (𝒰 : Ultrafilter I) (S T : ScaleStepHypotheses K G) extends Ext S T where
  U : SubobjectUltraproduct 𝒰 (fun _ => S.src.M) T.src.M
  U' : SubobjectUltraproduct 𝒰 (fun _ => S.tgt.M) T.tgt.M
  hom_app_eq_const : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  hom_app_eq_const_prime : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A, (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A, (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  transfer_invariant_valuation_predicate : ∀ ι [Fintype ι] A, T.d.transfer_invariant_valuation_predicate ι (U.cls ι A) = U'.cls ι fun n => S.d.transfer_invariant_valuation_predicate ι (A n)
private theorem embedding_eq_constant_limit {O : ProbabilityAction K G} {b : AdmissibleSubobjectAction G Ω} (U : SubobjectUltraproduct 𝒰 (fun _ => O.M) Ω) (i : AdmissibleActionHom O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) : i.adjoint_sub_eq_smul_imaginary_unit x = U.lim fun _ => x := by
  refine Mri_100.ext (funext fun t => ?_)
  rw [U.ultrafilter_step _ (ultrafilter_bounded.const x), (i.adjoint_sub_eq_smul_imaginary_unit x).left]
  exact biInf_congr fun r _ => hi Unit _
private theorem exists_equivariant_class_embedding (𝒰 : Ultrafilter I) (O : ProbabilityAction K G) :
    ∃ (P : ProbabilityAction K G) (U : SubobjectUltraproduct 𝒰 (fun _ => O.M) P.M) (i : AdmissibleActionHom O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  have one : ∀ _ : I, O.M.paired_integrals_eq_diagonal = 1 := fun _ => O.one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_subobject_ultraproduct 𝒰 (fun _ => O.M) one
  obtain ⟨a, ha⟩ := U.base_preserving_action_on_lattice one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun _ => O.a.comp (Subgroup.subtype ⊤)
  have act : ∀ g ι [Fintype ι] A, (a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) :=
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm
  obtain ⟨Φ, hΦ⟩ := U.exists_group_hom_of_mul_on_points one Set.univ univ_mem (fun _ _ => int_102.Hom.analytic_at_matrix_of _) fun _ _ _ _ _ => rfl
  have diag : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A => (hΦ ι A).2 _ fun _ _ => rfl
  exact ⟨⟨Ω, a, U.paired_integrals_eq_diagonal one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by rw [diag, diag, act]⟩, diag, act⟩
theorem exists_scale_ultraproduct_extension (𝒰 : Ultrafilter I) (S : ScaleStepHypotheses K G) : ∃ T, Nonempty (ScaleUltraproductExtension 𝒰 S T) := by
  obtain ⟨P, U, i, diag, act⟩ := exists_equivariant_class_embedding 𝒰 S.src
  obtain ⟨P', U', i', diagonalize_of_separable_annihilator, act'⟩ := exists_equivariant_class_embedding 𝒰 S.tgt
  obtain ⟨D, transfer_invariant_valuation_predicate, adjoint_sub_eq_smul_imaginary_unit⟩ := U.ultralimit_preserves_valuation (fun _ => S.src.one) U' fun _ => S.d.toMeasurePreservingSubmoduleMap
  have modular_action_equivariance : ∀ g ι [Fintype ι] A, D.transfer_invariant_valuation_predicate ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.transfer_invariant_valuation_predicate ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [act, act', transfer_invariant_valuation_predicate, S.d.modular_action_equivariance]
  refine ⟨⟨P, P', ⟨D, modular_action_equivariance⟩⟩, ⟨⟨⟨i, i', fun x => ?_⟩, U, U', diag, diagonalize_of_separable_annihilator, act, act', transfer_invariant_valuation_predicate⟩⟩⟩
  rw [embedding_eq_constant_limit U i diag, embedding_eq_constant_limit U' i' diagonalize_of_separable_annihilator]
  exact adjoint_sub_eq_smul_imaginary_unit _ (ultrafilter_bounded.const x)
namespace ScaleUltraproductExtension
variable {S T : ScaleStepHypotheses K G} (E : ScaleUltraproductExtension 𝒰 S T)
theorem embedding_eq_constant_limit_1 (x) : E.i.adjoint_sub_eq_smul_imaginary_unit x = E.U.lim fun _ => x := embedding_eq_constant_limit E.U E.i E.hom_app_eq_const x
theorem embedding_eq_constant_ultralimit (x) : E.i'.adjoint_sub_eq_smul_imaginary_unit x = E.U'.lim fun _ => x := embedding_eq_constant_limit E.U' E.i' E.hom_app_eq_const_prime x
theorem ultraproduct_action_eq_componentwise_map (g) {x} (hx : ultrafilter_bounded 𝒰 x) : T.src.a.adjoint_sub_eq_smul_imaginary_unit g (E.U.lim x) = E.U.lim fun n => S.src.a.adjoint_sub_eq_smul_imaginary_unit g (x n) := by
  obtain ⟨V, cls, lim⟩ := E.U.exists_ultraproduct_quotient_realization fun _ => S.src.one
  rw [← lim x hx, ← lim (fun n => S.src.a.adjoint_sub_eq_smul_imaginary_unit g (x n)) (hx.ultrafilter_family_condition_congr fun n => Fin_101.map_preserves_theta_level _ _ (x n))]
  exact V.ultraproduct_action_eq_componentwise_map (b := ⟨T.src.a.toAdmissibleSubobjectAction, T.src.a.eta_100⟩) (fun _ => S.src.a.eta_100 g)
    (fun A => by rw [cls, cls]; exact E.act g Unit A) hx
theorem map_ultralimit {x} (hx : ultrafilter_bounded 𝒰 x) : T.d.adjoint_sub_eq_smul_imaginary_unit (E.U.lim x) = E.U'.lim fun n => S.d.adjoint_sub_eq_smul_imaginary_unit (x n) :=
  E.U.ultraproduct_map_compatibility (fun _ => S.src.one) E.U' (fun _ => S.d.toMeasurePreservingSubmoduleMap) T.d.toMeasurePreservingSubmoduleMap E.transfer_invariant_valuation_predicate hx
end ScaleUltraproductExtension

end Ari_102.PrimeLocalAnalysis
