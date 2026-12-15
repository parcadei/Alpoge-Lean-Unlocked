import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Core

section polynomial_size_arithmetic_bound_1
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {x : X}

private lemma BoundaryClosedFlags.DifferentiablePointGerm.comp {f : X → ℂ} (h : U.DifferentiablePointGerm f) : (U.comp x).DifferentiablePointGerm f :=
  fun O σ hσ => h O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨connectedComponentIn_subset _ _ (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

private lemma BoundaryClosedFlags.is_differentiable_function.comp {f : X → ℂ} (h : U.is_differentiable_function f) : (U.comp x).is_differentiable_function f := by
  obtain ⟨hf, a, C, hC⟩ := h
  exact ⟨BoundaryClosedFlags.DifferentiablePointGerm.comp hf, a, C, fun y hy => hC y (connectedComponentIn_subset _ _ hy)⟩

private lemma BoundaryClosedFlags.SeparatedBasisData.comp {B : X → ℝ} (h : U.SeparatedBasisData B) : (U.comp x).SeparatedBasisData B := by
  obtain ⟨r, W, hW, hB⟩ := h
  exact ⟨r, W, fun i => BoundaryClosedFlags.is_differentiable_function.comp (hW i), fun y hy => hB y (connectedComponentIn_subset _ _ hy)⟩

private lemma BoundaryClosedFlags.IsMeromorphicUnitAtCusp.comp {φ : X → ℝ} (h : U.IsMeromorphicUnitAtCusp φ) : (U.comp x).IsMeromorphicUnitAtCusp φ :=
  Submodule.span_mono (fun _ hB => BoundaryClosedFlags.SeparatedBasisData.comp hB) h

private lemma BoundaryClosedFlags.regular_real_function.comp {φ : X → ℝ} (h : U.regular_real_function φ) : (U.comp x).regular_real_function φ := by
  obtain ⟨B, B', hB, hB', hφ⟩ := h
  exact ⟨B, B', BoundaryClosedFlags.SeparatedBasisData.comp hB, BoundaryClosedFlags.SeparatedBasisData.comp hB', hφ⟩

private lemma is_open_connected_component_2 {Z : Type*} [TopologicalSpace Z] {Ω W : Set Z}
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hW : IsOpen W) (h_ne_zero_542 : W ⊆ Ω) (x : Z) : IsOpen (connectedComponentIn W x) := by
  rw [isOpen_iff_mem_nhds]
  intro v wed_100
  have h_le_18 : v ∈ W := connectedComponentIn_subset W x wed_100
  obtain ⟨N, h_loc_12515, hN, h_loc_15339⟩ := hloc v (h_ne_zero_542 h_le_18) W (hW.mem_nhds h_le_18)
  rw [connectedComponentIn_eq wed_100]
  exact Filter.mem_of_superset h_loc_15339 (hN.subset_connectedComponentIn (mem_of_mem_nhds h_loc_15339) h_loc_12515)

private lemma covering_map_on_local_restriction {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : Y → Z) (P : Set Y) (Ω : Set Z) (h_mem_2487 : IsOpen Ω)
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hf : IsCoveringMapOn (P.domRestrict f) Ω) (h_loc_22196 : ∀ y ∈ P, f y ∈ Ω) (z : Y) :
    IsCoveringMapOn ((connectedComponentIn P z).domRestrict f) Ω := by
  set C := connectedComponentIn P z with hC
  set g : C → Z := C.domRestrict f with hg
  have h_le_822 : C ⊆ P := connectedComponentIn_subset _ _
  have mem_bot_of_is_algebraic : Continuous g := continuous_iff_continuousAt.2 fun c =>
    (hf.continuousAt (h_loc_22196 _ (h_le_822 c.2))).comp (continuous_inclusion h_le_822).continuousAt
  intro x hx
  obtain ⟨inst, U, hxU, hU, -, H, hH⟩ := hf x hx
  set V := connectedComponentIn (U ∩ Ω) x
  have hVo : IsOpen V := is_open_connected_component_2 hloc (hU.inter h_mem_2487) inter_subset_right x
  have hxV : x ∈ V := mem_connectedComponentIn ⟨hxU, hx⟩
  have hVU : V ⊆ U ∩ Ω := connectedComponentIn_subset _ _
  have h_loc_13578 : IsPreconnected V := isPreconnected_connectedComponentIn
  let s : (P.domRestrict f ⁻¹' {x}) → V → P := fun j v => (H.symm (⟨v.1, (hVU v.2).1⟩, j)).1
  have h_loc_1552 : ∀ j v, f (s j v).1 = v.1 := fun j v => by
    have := hH (H.symm (⟨v.1, (hVU v.2).1⟩, j))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have h_loc_21004 : ∀ j v h, (H ⟨s j v, h⟩).2 = j := fun j v h => by
    change (H (H.symm (⟨v.1, (hVU v.2).1⟩, j))).2 = j
    rw [Homeomorph.apply_symm_apply]
  have h_cont_53 : ∀ j, Continuous fun v => (s j v).1 := fun j => continuous_subtype_val.comp
    (continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk
      ((continuous_subtype_val).subtype_mk _) continuous_const)))
  have analytic_family_specialization_1 : ∀ j (v w : V), (s j v).1 ∈ C → (s j w).1 ∈ C := by
    intro j v w wed_100
    have : PreconnectedSpace V := Subtype.preconnectedSpace h_loc_13578
    have hR : IsPreconnected (range fun v => (s j v).1) := isPreconnected_range (h_cont_53 j)
    rw [hC, connectedComponentIn_eq wed_100]
    exact hR.subset_connectedComponentIn (mem_range_self v) (range_subset_iff.2 fun v => (s j v).2)
      (mem_range_self w)
  have det_weight_two_submatrix : ∀ (y : P) (hy : f y ∈ V), s (H ⟨y, (hVU hy).1⟩).2 ⟨f y, hy⟩ = y := by
    intro y hy
    have h1 : H ⟨y, (hVU hy).1⟩ = (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2) :=
      Prod.ext (Subtype.ext (hH _)) rfl
    change (H.symm (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2)).1 = y
    rw [← h1, Homeomorph.symm_apply_apply]
  let J : Set (P.domRestrict f ⁻¹' {x}) := {j | (s j ⟨x, hxV⟩).1 ∈ C}
  have blo_104 : ∀ (c : C) (hc : f c.1 ∈ V), (H ⟨⟨c.1, h_le_822 c.2⟩, (hVU hc).1⟩).2 ∈ J := fun c hc =>
    analytic_family_specialization_1 _ ⟨f c.1, hc⟩ ⟨x, hxV⟩
      ((congrArg (· ∈ C) (congrArg Subtype.val (det_weight_two_submatrix ⟨c.1, h_le_822 c.2⟩ hc))).mpr c.2)
  have : DiscreteTopology J := by have := inst; infer_instance
  let H' : g ⁻¹' V ≃ₜ V × J :=
    { toFun := fun c => (⟨g c.1, c.2⟩, ⟨(H ⟨⟨c.1.1, h_le_822 c.1.2⟩, (hVU c.2).1⟩).2, blo_104 c.1 c.2⟩)
      invFun := fun p => ⟨⟨(s p.2.1 p.1).1, analytic_family_specialization_1 _ ⟨x, hxV⟩ p.1 p.2.2⟩,
        show f (s _ _).1 ∈ V by rw [h_loc_1552]; exact p.1.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        apply Subtype.ext
        have h := congrArg Subtype.val (det_weight_two_submatrix ⟨c.1.1, h_le_822 c.1.2⟩ c.2)
        exact h
      right_inv := fun p => Prod.ext (Subtype.ext (h_loc_1552 _ _)) (Subtype.ext (h_loc_21004 _ _ _))
      continuous_toFun := by
        refine Continuous.prodMk ((mem_bot_of_is_algebraic.comp continuous_subtype_val).subtype_mk _) ?_
        exact (continuous_snd.comp (H.continuous.comp
          (((continuous_inclusion h_le_822).comp continuous_subtype_val).subtype_mk _))).subtype_mk _
      continuous_invFun := by
        refine ((continuous_subtype_val.comp (continuous_subtype_val.comp (H.symm.continuous.comp
          (Continuous.prodMk ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
            (continuous_subtype_val.comp continuous_snd))))).subtype_mk _).subtype_mk _ }
  exact (show IsEvenlyCovered g x J from
    ⟨inferInstance, V, hxV, hVo, hVo.preimage mem_bot_of_is_algebraic, H', fun _ => rfl⟩).to_isEvenlyCovered_preimage

private lemma is_covering_map_on_comp_of_finite_fiber (hU : U.radial_contraction_condition) (x : X) :
    IsCoveringMapOn ((U.comp x).Ω.domRestrict (U.comp x).p) {ξ | MvPolynomial.eval ξ (U.comp x).Δ ≠ 0} := by
  have hopen : IsOpen {ξ : Hyperbolic_1.Space_1 n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  refine covering_map_on_local_restriction U.p U.Ω _ hopen (fun ξ _ N hN => ?_) hU.2.2.1 hU.2.1 x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  exact ⟨Metric.ball ξ ε, hball, (convex_ball ξ ε).isPreconnected, Metric.ball_mem_nhds ξ hε⟩

private lemma differentiability_on_component (hU : U.radial_contraction_condition) (hx : x ∈ U.Ω) : (U.comp x).radial_contraction_and_connected := by
  have hsub : (U.comp x).Ω ⊆ U.Ω := connectedComponentIn_subset _ _
  refine ⟨⟨hU.1, fun y hy => hU.2.1 y (hsub hy), is_covering_map_on_comp_of_finite_fiber hU x, fun ξ => ?_⟩,
    isConnected_connectedComponentIn_iff.2 hx⟩
  exact (hU.2.2.2 ξ).subset (inter_subset_inter_left _ hsub)

end polynomial_size_arithmetic_bound_1

private lemma meromorphic_unit_at_cusp_of_regular {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {φ : X → ℝ}
    (h : U.regular_real_function φ) : U.IsMeromorphicUnitAtCusp φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma scaled_binomial_bounds (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have hei_109 : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have h_loc_13721 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert h_loc_13721 using 2
    field_simp

private lemma tendsto_normalized_binomial_one (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have height_linear_forms_le : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds height_linear_forms_le ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (scaled_binomial_bounds n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (scaled_binomial_bounds n μ hμ).2

theorem differentiability_estimate : wronskian_bounds_of_chart_conditions := by
  intro exists_bihomogeneous_coordinates finite_condition_of_radial_contraction levels polynomial_measure_eq star components n X _ A U ψ L h_loc_8305 hbound h_arg_572 hψ hL η hη
  obtain ⟨c, hc⟩ := polynomial_measure_eq n X A U h_loc_8305 h_arg_572
  set φ₀ : X → ℝ := L - (1 / 2 : ℝ) • ψ with hφ₀
  have h_le_7039 : U.IsMeromorphicUnitAtCusp L := meromorphic_unit_at_cusp_of_regular hL
  obtain ⟨-, -, -, -, -, -, h_loc_6282, -⟩ := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm (n + 1) X U h_loc_8305.1
  have hαt : U.IsMeromorphicUnitAtCusp U.α := Submodule.subset_span h_loc_6282
  have h_loc_2782 : U.IsMeromorphicUnitAtCusp φ₀ := Submodule.sub_mem _ h_le_7039 (Submodule.smul_mem _ _ hψ)
  have htend : Tendsto (fun t : ℕ => ((c : ℝ) + 1) / t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_gt_atTop 0).mono fun t ht => Set.mem_Ioi.2 (div_pos (by positivity) (Nat.cast_pos.2 ht))⟩
  have h_loc_3833 : ∀ᶠ t : ℕ in atTop, 0 < t ∧ U.compact_chart_density_gluing (φ₀ + (((c : ℝ) + 1) / t) • U.α) < U.compact_chart_density_gluing φ₀ + η / 3 :=
    (eventually_gt_atTop 0).and
      (((finite_condition_of_radial_contraction.differential_continuity_4 n X U φ₀ h_loc_8305 h_loc_2782).2.2.1.comp htend).eventually (gt_mem_nhds (by linarith)))
  obtain ⟨t, ht, htV⟩ := h_loc_3833.exists
  set φ : X → ℝ := φ₀ + (((c : ℝ) + 1) / t) • U.α with hφ
  have hφt : U.IsMeromorphicUnitAtCusp φ := Submodule.add_mem _ h_loc_2782 (Submodule.smul_mem _ _ hαt)
  have h_loc_11416 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.compact_chart_density_gluing φ < U.compact_chart_density_gluing φ + η / 3 := by
    refine (eventually_gt_atTop 0).and ?_
    have h := (tendsto_normalized_binomial_one n).mul_const (U.compact_chart_density_gluing φ)
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, h_loc_21540⟩ := h_loc_11416.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1) with hK
  obtain ⟨i, z, hz, h_loc_15574⟩ := hc (t * μ)
  set V := (U.pull (A.proj i)).comp z with hV
  obtain ⟨-, h_arg_4028, -⟩ := levels X A i
  have hcov := exists_bihomogeneous_coordinates.cover (n + 1) X (A.IterateUpperBound i) U (A.proj i) _ h_loc_8305.1 (h_arg_4028 (n + 1) U)
  have h_loc_14454 : V.radial_contraction_and_connected := differentiability_on_component hcov.1 hz
  have h_loc_3452 : MapsTo (A.proj i) V.Ω U.Ω := fun w hw => connectedComponentIn_subset (A.proj i ⁻¹' U.Ω) z hw
  have h_loc_13166 : V.IsMeromorphicUnitAtCusp (ψ ∘ A.proj i) := BoundaryClosedFlags.IsMeromorphicUnitAtCusp.comp (hcov.2.2.2.2.2.1 ψ hψ)
  have h_subset_62 : V.regular_real_function (L ∘ A.proj i) := by
    obtain ⟨B, B', hB, hB', h_loc_12512⟩ := hL
    exact BoundaryClosedFlags.regular_real_function.comp ⟨B ∘ A.proj i, B' ∘ A.proj i, hcov.2.2.2.2.1 B hB, hcov.2.2.2.2.1 B' hB',
      by rw [h_loc_12512]; rfl⟩
  obtain ⟨r, hr, h_loc_12385⟩ := components n i X A U z h_loc_8305 hz
  set η' : ℝ := η / (3 * (n + 1).factorial) with h_arg_8028
  have complex_coordinates : 0 < η' := by positivity
  have h_loc_6437 := star n c μ t i X A U ψ V (L ∘ A.proj i) hbound h_loc_14454 h_loc_3452 rfl h_loc_13166 h_subset_62 hμ ht h_loc_15574 η' complex_coordinates
  have hw : L ∘ A.proj i - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (((c : ℝ) + 1) / t) • V.α = φ ∘ A.proj i := rfl
  have h_loc_6052 := finite_condition_of_radial_contraction.continuous_differential_condition_24 n X (A.IterateUpperBound i) U (A.proj i) _ φ h_loc_8305 (h_arg_4028 (n + 1) U) hφt
  have h_loc_12148 := (h_loc_12385 φ hφt).1
  filter_upwards [h_loc_6437, eventually_ge_atTop i] with j hj hij
  obtain ⟨-, -, -, -, -, h_arg_9906⟩ := levels X A j
  have h_loc_4113 : (L ∘ A.proj i) ∘ A.con_101 hij = L ∘ A.proj j := by
    rw [Function.comp_assoc, (h_arg_9906 i hij).1]
  have h_loc_1469 := hj hij
  rw [h_loc_4113, hw] at h_loc_1469
  have hdim := (h_loc_12385 L h_le_7039).2 j hij
  have hidx : (A.N j).relIndex (A.N i) * (A.N i).index = (A.N j).index :=
    Subgroup.relIndex_mul_index (A.anti hij)
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have h_loc_6423 : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [h_arg_8028]
    field_simp
  have hK0 : 0 ≤ ((n + 1).factorial : ℝ) * K := by positivity
  have hD : (dim ((U.pull (A.proj j)).derivation_coordinate_valuation (L ∘ A.proj j)) : ℝ) ≤
      r * dim ((V.pull (A.con_101 hij)).derivation_coordinate_valuation (L ∘ A.proj j)) := by exact_mod_cast hdim
  have h_loc_1499 : (r : ℝ) ≤ (A.N i).index := by exact_mod_cast hr
  calc ((n + 1).factorial * dim ((U.pull (A.proj j)).derivation_coordinate_valuation (L ∘ A.proj j)) : ℝ)
      ≤ (n + 1).factorial * (r * dim ((V.pull (A.con_101 hij)).derivation_coordinate_valuation (L ∘ A.proj j))) :=
        mul_le_mul_of_nonneg_left hD hF.le
    _ ≤ (n + 1).factorial * (r * ((A.N j).relIndex (A.N i) * (K * V.compact_chart_density_gluing (φ ∘ A.proj i) + η'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_1469 (Nat.cast_nonneg r)) hF.le
    _ = (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * (r * V.compact_chart_density_gluing (φ ∘ A.proj i)) +
        r * ((n + 1).factorial * η')) := by ring
    _ ≤ (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * ((A.N i).index * U.compact_chart_density_gluing φ) +
        (A.N i).index * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left (h_loc_12148.trans h_loc_6052) hK0
        · rw [h_loc_6423]
          exact mul_le_mul_of_nonneg_right h_loc_1499 (by positivity)
    _ = ((A.N j).relIndex (A.N i) * (A.N i).index : ℕ) * ((n + 1).factorial * K * U.compact_chart_density_gluing φ + η / 3) := by
        push_cast
        ring
    _ ≤ (A.N j).index * (U.compact_chart_density_gluing (L - (1 / 2 : ℝ) • ψ) + η) := by
        rw [hidx]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end w_arith.PolynomialLinearAlgebra_1.Core
