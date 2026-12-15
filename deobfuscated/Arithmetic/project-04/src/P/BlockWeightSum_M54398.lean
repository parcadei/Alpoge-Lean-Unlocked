import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.FiniteDimensionalAffineFamilyEstimate_M10816
import P.RadicalBoundPosOfUnit_M04709
import P.RadicalBoundPosOfUnit_M34795

open MeasureTheory Metric Set Filter Topology Complex Module
open scoped ContDiff

namespace w_arith.Hyperbolic_1

open RealComplexCoordinates

private lemma block_weight_sum {N : ℕ} {ι : Type} [Fintype ι] (e : ι → Space_1 N → ℝ) (p : ι → ℝ) (y V : Space_1 N)
    (he : ∀ i, ContDiffAt ℝ 2 (e i) y) :
    mem_weight_subgroup_of_block_diagonal (fun z => ∑ i, p i * e i z) y V = ∑ i, p i * mem_weight_subgroup_of_block_diagonal (e i) y V := by
  have hd : ∀ᶠ z in 𝓝 y, ∀ i, DifferentiableAt ℝ (e i) z := by
    rw [eventually_all]
    intro i
    filter_upwards [(he i).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun z => ∑ i, p i * e i z) =ᶠ[𝓝 y] fun z => ∑ i, p i • fderiv ℝ (e i) z := by
    filter_upwards [hd] with z hz
    exact (HasFDerivAt.fun_sum fun i _ => ((hz i).hasFDerivAt.const_mul (p i))).fderiv
  have h2 : HasFDerivAt (fun z => ∑ i, p i • fderiv ℝ (e i) z) (∑ i, p i • fderiv ℝ (fderiv ℝ (e i)) y) y :=
    HasFDerivAt.fun_sum fun i _ =>
      (((he i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.const_smul (p i)
  simp only [mem_weight_subgroup_of_block_diagonal, h1.fderiv_eq, h2.fderiv, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib.symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma smooth_comp_analytic_of_ne_zero {N n : ℕ} {ψ : Space_1 N → ℝ} (hψ : field_point_condition ψ) {χ : Space_1 n → Space_1 N}
    {t : Space_1 n} (hχ : AnalyticAt ℂ χ t) (h0 : χ t ≠ 0) : ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
  ((hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h0))).comp t
    ((hχ.contDiffAt (n := ∞)).restrict_scalars ℝ)

private lemma homogeneous_derivative_scale {N : ℕ} {h : Space_1 N → ℝ} (hh : field_point_condition h) {c : ℂ} (hc : c ≠ 0)
    {x : Space_1 N} (hx : x ≠ 0) (W : Space_1 N) : fderiv ℝ h x W = fderiv ℝ h (c • x) (c • W) := by
  let M : Space_1 N →L[ℝ] Space_1 N := (c • ContinuousLinearMap.id ℂ (Space_1 N)).restrictScalars ℝ
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  have hd : DifferentiableAt ℝ h (c • x) :=
    ((hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hcx)).differentiableAt (by simp))
  have H : HasFDerivAt (h ∘ M) ((fderiv ℝ h (c • x)).comp M) x :=
    (show HasFDerivAt h (fderiv ℝ h (c • x)) (M x) from hd.hasFDerivAt).comp x M.hasFDerivAt
  have he : h ∘ M = h := funext fun z => by simpa [M] using hh.2 c z hc
  rw [he] at H
  rw [H.fderiv]
  simp [M]

private lemma cone_derivative_mem_opposite {N n : ℕ} (C : Cone N n) {χ : Space_1 n → Space_1 N} {t : Space_1 n}
    (hF : C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t)) (e : Space_1 n) : C.HomogeneousOppositeMap (χ t) (fderiv ℂ χ t e) := by
  intro j
  have he : e = ∑ k, e k • drop_nonpos_of_zero_direction k := by
    ext m
    simp [drop_nonpos_of_zero_direction, Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, dotProduct_smul]
  have := hF.2.1 k.succ j
  simp only [first_jet_vectors, Fin.cons_succ] at this
  rw [this, smul_zero]

private noncomputable def weighted_space_value {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) (y : Space_1 N) : ℝ :=
  ∑ i, p i * matrix_entry_component i y

private lemma field_point_of_real_parameters {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) :
    field_point_condition (weighted_space_value p) := by
  refine ⟨ContDiffOn.sum fun i _ => contDiffOn_const.mul (matrix_entry_field_condition i).1, fun c y hc => ?_⟩
  simp [weighted_space_value, (matrix_entry_field_condition _).2 c y hc]

private lemma field_point_condition_add {N : ℕ} {f g : Space_1 N → ℝ} (hf : field_point_condition f) (hg : field_point_condition g) :
    field_point_condition (f + g) :=
  ⟨hf.1.add hg.1, fun c y hc => by simp [hf.2 c y hc, hg.2 c y hc]⟩

private lemma finrank_lt_value_dual_product {n : ℕ} :
    finrank ℝ (Space_1 n) < finrank ℝ (ℝ × (Space_1 n →L[ℝ] ℝ)) := by
  have h1 : finrank ℝ (Space_1 n →L[ℝ] ℝ) = finrank ℝ (Space_1 n) := by
    rw [← (LinearMap.toContinuousLinearMap : (Space_1 n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq,
      Module.finrank_linearMap_self]
  rw [Module.finrank_prod, h1, Module.finrank_self]
  omega

private lemma exceptional_perturbation_bound {N n : ℕ} (C : Cone N n) (hC : analytic_section_differentiability_condition)
    (f : Space_1 N → ℝ) (hf : field_point_condition f)
    (y₀ : Space_1 N) (hy₀ : y₀ ∈ C.homogeneous_system_of_integral_extension) : ∃ S ∈ 𝓝[C.homogeneous_system_of_integral_extension] y₀, volume {p : Fin N × Fin N × Bool → ℝ |
      ∃ y ∈ C.homogeneous_system_of_integral_extension ∩ S, f y + weighted_space_value p y = 0 ∧
        ∀ V, C.HomogeneousOppositeMap y V → fderiv ℝ (f + weighted_space_value p) y V = 0} = 0 := by
  obtain ⟨-, -, hloc⟩ := hC N n C
  obtain ⟨-, ⟨V₀, h_ne_zero_1096⟩, -, to_homogeneous_elimination_data, hcov⟩ := hloc y₀ hy₀
  obtain ⟨χ, h_loc_21700, h_le_4882, h_arg_568⟩ := to_homogeneous_elimination_data V₀ h_ne_zero_1096
  have h_loc_5658 : χ 0 = y₀ := by simpa [first_jet_vectors] using congrFun h_le_4882 0
  set U := interior {t | AnalyticAt ℂ χ t ∧ C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t)}
  have h_loc_10578 : U ∈ 𝓝 0 := interior_mem_nhds.2 (h_loc_21700.eventually_analyticAt.and h_arg_568)
  have hUt : ∀ t ∈ U, AnalyticAt ℂ χ t ∧ C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t) := fun t ht =>
    (interior_subset ht : t ∈ {t | AnalyticAt ℂ χ t ∧ C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t)})
  refine ⟨{z | ∃ t ∈ U, ∃ c : ℂ, z = c • χ t}, hcov χ 0 h_loc_21700 h_loc_5658 h_arg_568 U h_loc_10578, ?_⟩
  have eval2_smul_of_is_homogeneous : ∀ t ∈ U, ∀ ψ : Space_1 N → ℝ, field_point_condition ψ → ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
    fun t ht ψ hψ => smooth_comp_analytic_of_ne_zero hψ (hUt t ht).1 (hUt t ht).2.1.1
  let a : Space_1 n → ℝ × (Space_1 n →L[ℝ] ℝ) := fun t => (f (χ t), fderiv ℝ (f ∘ χ) t)
  let v : Fin N × Fin N × Bool → Space_1 n → ℝ × (Space_1 n →L[ℝ] ℝ) :=
    fun i t => (matrix_entry_component i (χ t), fderiv ℝ (matrix_entry_component i ∘ χ) t)
  let L : Space_1 n → (Fin N × Fin N × Bool → ℝ) →L[ℝ] ℝ × (Space_1 n →L[ℝ] ℝ) :=
    fun t => ∑ i, (ContinuousLinearMap.proj i).smulRight (v i t)
  have h_mem_19 : ∀ t ∈ U, ∀ p, L t p = (weighted_space_value p (χ t), fderiv ℝ (weighted_space_value p ∘ χ) t) := by
    intro t ht p
    have hd : HasFDerivAt (weighted_space_value p ∘ χ) (∑ i, p i • fderiv ℝ (matrix_entry_component i ∘ χ) t) t :=
      HasFDerivAt.fun_sum fun i _ =>
        (((eval2_smul_of_is_homogeneous t ht _ (matrix_entry_field_condition i)).differentiableAt (by simp)).hasFDerivAt.const_mul (p i))
    rw [hd.fderiv]
    simp [L, v, weighted_space_value, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have ha : ∀ t ∈ U, ContDiffAt ℝ 1 a t := fun t ht =>
    ((eval2_smul_of_is_homogeneous t ht f hf).of_le (by simp)).prodMk ((eval2_smul_of_is_homogeneous t ht f hf).fderiv_right (by simp))
  have wed_100 : ∀ i, ∀ t ∈ U, ContDiffAt ℝ 1 (v i) t := fun i t ht =>
    ((eval2_smul_of_is_homogeneous t ht _ (matrix_entry_field_condition i)).of_le (by simp)).prodMk
      ((eval2_smul_of_is_homogeneous t ht _ (matrix_entry_field_condition i)).fderiv_right (by simp))
  have hLc : ∀ t ∈ U, ContDiffAt ℝ 1 L t := fun t ht =>
    ContDiffAt.sum fun i _ => contDiffAt_const.smulRight (wed_100 i t ht)
  have hsurj : ∀ t ∈ U, Function.Surjective (L t) := by
    intro t ht ⟨r, l⟩
    have hF := (hUt t ht).2
    have hx : χ t ≠ 0 := hF.1.1
    obtain ⟨u, hu⟩ := exists_dot_product_of_independent (first_jet_vectors χ t) hF.2.2
      (Fin.cons 0 fun j => (l (drop_nonpos_of_zero_direction j) : ℂ) - I * l (I • drop_nonpos_of_zero_direction j))
    have hw : star (star u) ⬝ᵥ χ t = 0 := by simpa [first_jet_vectors] using hu 0
    obtain ⟨q, tan_101, h_loc_3709⟩ := exists_component_derivative (χ t) (star u) hx hw
    let q₁ : Fin N × Fin N × Bool → ℝ := fun i => if i.1 = i.2.1 ∧ i.2.2 = false then 1 else 0
    have hq₁ : ∀ y, y ≠ 0 → weighted_space_value q₁ y = 1 := fun y hy => by
      rw [← sum_diagonal_components y hy]
      simp [weighted_space_value, q₁, Fintype.sum_prod_type]
    have hL₁ : L t q₁ = (1, 0) := by
      rw [h_mem_19 t ht]
      have exi_115 : weighted_space_value q₁ ∘ χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [(hUt t ht).1.continuousAt.eventually_ne hx] with s hs
        exact hq₁ _ hs
      rw [exi_115.fderiv_eq, hq₁ _ hx]
      simp
    have hL₂ : L t q = (0, l) := by
      rw [h_mem_19 t ht]
      refine Prod.ext (by simpa [weighted_space_value] using tan_101) ?_
      ext e
      have hdi_100 : DifferentiableAt ℝ (weighted_space_value q) (χ t) :=
        ((field_point_of_real_parameters q).1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
      have h_loc_9567 : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
        (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      rw [(hdi_100.hasFDerivAt.comp t h_loc_9567).fderiv]
      change fderiv ℝ (fun y => ∑ i, q i * matrix_entry_component i y) (χ t) (fderiv ℂ χ t e) = l e
      rw [h_loc_3709, star_star]
      have he : e = ∑ k, e k • drop_nonpos_of_zero_direction k := by
        ext m
        simp [drop_nonpos_of_zero_direction, Finset.sum_apply, Pi.single_apply]
      have hle : l e = ∑ k, ((e k).re * l (drop_nonpos_of_zero_direction k) + (e k).im * l (I • drop_nonpos_of_zero_direction k)) := by
        conv_lhs => rw [he]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : e k • drop_nonpos_of_zero_direction k = (e k).re • drop_nonpos_of_zero_direction k + (e k).im • (I • drop_nonpos_of_zero_direction k) := by
          ext m
          simp only [drop_nonpos_of_zero_direction, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
          split_ifs <;> simp
        rw [hk, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hle]
      conv_lhs => rw [he]
      rw [map_sum, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, dotProduct_smul, smul_eq_mul]
      have hk := hu k.succ
      simp only [first_jet_vectors, Fin.cons_succ] at hk
      rw [hk]
      simp [Complex.mul_re]
    refine ⟨r • q₁ + q, ?_⟩
    rw [map_add, map_smul, hL₁, hL₂]
    simp
  refine measure_mono_null ?_ (SubspaceVolume.finite_dimensional_affine_family_estimate U isOpen_interior a L ha hLc hsurj
    finrank_lt_value_dual_product)
  rintro p ⟨y, ⟨hy, t, ht, c, rfl⟩, h0, hT⟩
  have hF := (hUt t ht).2
  have hx : χ t ≠ 0 := hF.1.1
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (zero_smul ℂ _)
  have hh := field_point_condition_add hf (field_point_of_real_parameters p)
  refine ⟨t, ht, ?_⟩
  have transformed_vector_eigenvalue := ((eval2_smul_of_is_homogeneous t ht f hf).differentiableAt (by simp))
  have con_105 := ((eval2_smul_of_is_homogeneous t ht _ (field_point_of_real_parameters p)).differentiableAt (by simp))
  have hcomp : (f + weighted_space_value p) ∘ χ = f ∘ χ + weighted_space_value p ∘ χ := rfl
  have h_diff_78 : DifferentiableAt ℝ (f + weighted_space_value p) (χ t) :=
    (hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have h_loc_9567 : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
    (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [h_mem_19 t ht p]
  refine Prod.ext ?_ ?_
  · have := h0
    rw [hf.2 c _ hc, (field_point_of_real_parameters p).2 c _ hc] at this
    simpa [a] using this
  · ext e
    have h1 : fderiv ℝ (f ∘ χ) t + fderiv ℝ (weighted_space_value p ∘ χ) t =
        fderiv ℝ ((f + weighted_space_value p) ∘ χ) t := by
      rw [hcomp, fderiv_add transformed_vector_eigenvalue con_105]
    have h2 : fderiv ℝ ((f + weighted_space_value p) ∘ χ) t e =
        fderiv ℝ (f + weighted_space_value p) (χ t) (fderiv ℂ χ t e) := by
      rw [(h_diff_78.hasFDerivAt.comp t h_loc_9567).fderiv]
      rfl
    have hW := cone_derivative_mem_opposite C hF e
    have hW' := ((hloc (χ t) hF.1).1 c hc).2 _ hW
    have hT' : C.HomogeneousOppositeMap (c • χ t) (c • fderiv ℂ χ t e) := fun j => by rw [dotProduct_smul, hW' j, smul_zero]
    simp only [a, Prod.snd_add]
    rw [h1, h2, homogeneous_derivative_scale hh hc hx, hT _ hT']
    rfl

theorem analytic_estimate_holds : realization_condition := by
  intro hL hG hC N n C f hf η hη
  choose K hK using fun i : Fin N × Fin N × Bool =>
    SmoothLinearization.abs_weight_le_fiber_integral hL hG _ (matrix_entry_field_condition i)
  set ρ := η / (Fintype.card (Fin N × Fin N × Bool) + ∑ i, |K i| + 1) with h_loc_19799
  have hden : 0 < (Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1 := by positivity
  have hρ : 0 < ρ := div_pos hη hden
  have h_loc_7343 : ((Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1) * ρ = η := by
    rw [h_loc_19799]
    field_simp
  set CoprimeTripleSequence := {p : Fin N × Fin N × Bool → ℝ | ∃ y ∈ C.homogeneous_system_of_integral_extension, f y + weighted_space_value p y = 0 ∧
    ∀ V, C.HomogeneousOppositeMap y V → fderiv ℝ (f + weighted_space_value p) y V = 0}
  have h_loc_24408 : volume CoprimeTripleSequence = 0 := by
    choose! S hS hSn using fun y (hy : y ∈ C.homogeneous_system_of_integral_extension) => exceptional_perturbation_bound C hC f hf y hy
    obtain ⟨T, hTs, hme_102, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hS
    refine measure_mono_null ?_ ((measure_biUnion_null_iff hme_102).2 fun y₀ hy₀ => hSn y₀ (hTs hy₀))
    rintro p ⟨y, hy, h0, hT⟩
    obtain ⟨y₀, h_mem_2275, hyS⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨y₀, h_mem_2275, y, ⟨hy, hyS⟩, h0, hT⟩
  obtain ⟨p, hp, h_monic_25⟩ : ∃ p ∈ ball (0 : Fin N × Fin N × Bool → ℝ) ρ, p ∉ CoprimeTripleSequence := by
    by_contra hcon
    push Not at hcon
    exact (measure_ball_pos volume _ hρ).ne' (measure_mono_null hcon h_loc_24408)
  have hpi : ∀ i, |p i| ≤ ρ := fun i => by
    have h1 := norm_le_pi_norm p i
    rw [mem_ball, dist_zero_right] at hp
    rw [← Real.norm_eq_abs]
    linarith
  refine ⟨weighted_space_value p, field_point_of_real_parameters p, fun y hy => ⟨?_, fun V => ?_⟩, fun y hy h0 => ?_⟩
  · calc |weighted_space_value p y| ≤ ∑ i, |p i * matrix_entry_component i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N × Fin N × Bool, ρ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact (mul_le_mul (hpi i) (abs_matrix_component_le_one i y) (abs_nonneg _) hρ.le).trans_eq (mul_one ρ)
      _ = Fintype.card (Fin N × Fin N × Bool) * ρ := by simp
      _ ≤ η := by
          rw [← h_loc_7343]
          nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (K i)]
  · have h_loc_17407 : 0 ≤ measurable_fiber_integral_sum y V := ((hG N 0).2 y hy).2 V |>.2.1
    have eval2_smul_of_is_homogeneous : ∀ i, ContDiffAt ℝ 2 (matrix_entry_component i) y := fun i =>
      ((matrix_entry_field_condition i).1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
    change |mem_weight_subgroup_of_block_diagonal (fun z => ∑ i, p i * matrix_entry_component i z) y V| ≤ η * measurable_fiber_integral_sum y V
    rw [block_weight_sum _ p y V eval2_smul_of_is_homogeneous]
    calc |∑ i, p i * mem_weight_subgroup_of_block_diagonal (matrix_entry_component i) y V| ≤ ∑ i, |p i * mem_weight_subgroup_of_block_diagonal (matrix_entry_component i) y V| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ρ * (|K i| * measurable_fiber_integral_sum y V) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          refine mul_le_mul (hpi i) (((hK i y hy V).trans ?_)) (abs_nonneg _) hρ.le
          exact mul_le_mul_of_nonneg_right (le_abs_self _) h_loc_17407
      _ = (∑ i, |K i|) * ρ * measurable_fiber_integral_sum y V := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ η * measurable_fiber_integral_sum y V := by
          refine mul_le_mul_of_nonneg_right ?_ h_loc_17407
          rw [← h_loc_7343]
          nlinarith
  · by_contra hcon
    push Not at hcon
    exact h_monic_25 ⟨y, hy, h0, hcon⟩

end w_arith.Hyperbolic_1
