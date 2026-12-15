module
public import P.LocalValuationCondition_M30898

@[expose] public section

noncomputable section

namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.number_field_valuation_condition_130

open AlgebraicGeometry Module w_arith.V.SchemeSetting_1 ProperIntegralVariety

theorem alternating_map_eq_det_smul {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R M)
    (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) : f v = e.det v • f e := by
  have hf : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun i h => ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = e.det.smulRight (f e) (e ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  conv_lhs => rw [hf]
  rfl

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

theorem plucker_coordinates_eq_smul (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) (d : Fin V.dim → Derivation k V.K V.K)
    (y : Fin V.dim → V.K) (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (u : Fin V.dim → V.K) :
    plucker_coordinates u = exists_section_derivative_matrix d u • plucker_coordinates y := by
  have hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (y l) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (d i).liftKaehlerDifferential hg
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, hd] using this
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat hrank
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp [finrank_eq_of_rank_eq hrank])
  have hb : ⇑b = fun l => KaehlerDifferential.D k V.K (y l) := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have h_loc_10914 : ∀ w l, b.repr w l = (d l).liftKaehlerDifferential w := by
    intro w l
    have : b.coord l = (d l).liftKaehlerDifferential := by
      refine b.ext fun i => ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, congrFun hb i, Derivation.liftKaehlerDifferential_comp_D,
        hd, Finsupp.single_apply]
    exact congrArg (fun φ : Ω[V.K⁄k] →ₗ[V.K] V.K => φ w) this
  unfold plucker_coordinates
  rw [alternating_map_eq_det_smul b, hb, Module.Basis.det_apply, exists_section_derivative_matrix, ← Matrix.det_transpose]
  congr 2
  ext i j
  simp [Module.Basis.toMatrix_apply, h_loc_10914, Derivation.liftKaehlerDifferential_comp_D]

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.number_field_valuation_condition_130

namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations

open AlgebraicGeometry Module IsLocalRing CategoryTheory w_arith.V.SchemeSetting_1 ProperIntegralVariety number_field_valuation_condition_130

theorem number_field_valuation_law : number_field_valuation_condition_130 := by
  intro hDiv h_loc_23090 h_arg_7521 h_arg_14714 h_loc_19247 k _ _ V Y hY
  obtain ⟨D, h_loc_11894, hnc, -⟩ := hDiv k V Y hY
  obtain ⟨K, ω, hω⟩ := (h_loc_23090 k V).2
  have h_ne_zero_726 : Y ≠ ⊥ := by
    rintro rfl
    obtain ⟨x⟩ := (inferInstance : Nonempty V.X)
    obtain ⟨-, U, hx, -⟩ := hY x
    have h := h_loc_11894 U 0 x hx (by simp [Scheme.IdealSheafData.ideal_bot])
    simp [is_unit_at] at h
  refine ⟨h_ne_zero_726, fun htop => h_ne_zero_726 (le_bot_iff.mp (htop ▸ le_top)), ?_⟩
  intro x O hO hreg _ η hη j hj
  obtain ⟨-, U₀, hx₀, n, p, J, -, hU₀⟩ := hY x
  obtain ⟨W, hxW, hW⟩ := K.locally x
  obtain ⟨r, h_loc_1937, hxr⟩ := U₀.2.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx₀
  set U := V.X.affineBasicOpen r
  have hxU : x ∈ U.1 := hxr
  have hUle : U ≤ U₀ := V.X.affineBasicOpen_le r
  set a : Γ(V.X, U.1) := (V.X.presheaf.map (homOfLE hUle).op).hom (∏ i ∈ J, p i)
  have h_mem_1629 : Y.ideal U = Ideal.span {a} := by
    rw [← Y.map_ideal hUle, hU₀, Ideal.map_span, Set.image_singleton]
  set h : V.K := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)
  have h_loc_18476 : ∀ y (hy : y ∈ U.1), algebraMap _ V.K (V.X.presheaf.germ U.1 y hy a) = h := by
    intro y hy
    have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
    simp [h]
  have h_loc_17854 : D.regular_on_affine U h := fun y hy => h_loc_18476 y hy ▸ h_loc_11894 U a y hy h_mem_1629
  have h_le_1784 : K.regular_on_affine U (K.eqn x) := fun y hy => hW y (h_loc_1937 hy)
  have hκ : K.eqn x ≠ 0 := fun h0 => (h_le_1784 x hxU).1 (by simp [h0])
  obtain ⟨s, t, ht⟩ := h_arg_7521 k V U ⟨x, hxU⟩
  have hcont : rationals_and_tuple_mem_valuation_subring O t := by
    refine ⟨fun q => ?_, fun l => hreg _ ((ht (t l)).2 (Algebra.subset_adjoin ⟨l, rfl⟩) x hxU)⟩
    rw [← map_ratCast (algebraMap k V.K)]
    exact hO.1 _
  obtain ⟨I, d, u, hd, ⟨c, h_mem_1318, hc⟩, -, com_102⟩ :=
    h_loc_19247 k V U s t K D ω (K.eqn x) h O ⟨x, hxU⟩ ht hω h_le_1784 hnc h_loc_17854 hcont
  have hA : h * exists_section_derivative_matrix d u / ∏ i, u i ≠ 0 := by
    intro h0
    rw [h0, map_zero] at com_102
    exact absurd com_102 (by simp)
  have h_loc_5046 : (h * exists_section_derivative_matrix d u / ∏ i, u i)⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ com_102
  obtain ⟨⟨log_height_linear_family, h_loc_16021⟩, hu0⟩ : (h ≠ 0 ∧ exists_section_derivative_matrix d u ≠ 0) ∧ ∏ i, u i ≠ 0 := by
    simpa only [ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] using hA
  have hwe := plucker_coordinates_eq_smul (h_arg_14714 k V) d (t ∘ I) hd
  obtain ⟨T, b, z, -, -, h_loc_6097⟩ := id hη
  set F := ∑ e, b e * exists_section_derivative_matrix d (z e)
  have h_ne_zero_1283 : η = F • plucker_coordinates (t ∘ I) := by
    rw [h_loc_6097, show F = ∑ e, b e * exists_section_derivative_matrix d (z e) from rfl, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e _ => by rw [hwe (z e), smul_smul]
  have h_loc_10146 : ω = (K.eqn x * c) • plucker_coordinates (t ∘ I) := by
    rw [mul_smul, ← hc, smul_inv_smul₀ hκ]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hω.1 (by simp [h_loc_10146])
  have h_loc_6456 : η = (F / (K.eqn x * c)) • ω := by
    rw [h_loc_10146, smul_smul, div_mul_cancel₀ _ (mul_ne_zero hκ hc0), h_ne_zero_1283]
  have h_mem_1113 : F / (K.eqn x * c) * K.eqn x ∈ O := hreg _ ((hω.2 x _).1 (h_loc_6456 ▸ hη))
  have h_mem_1935 : j ∈ O := by
    obtain ⟨U', hx', a', -, rfl⟩ := hj
    exact hreg _ ⟨_, rfl⟩
  refine ⟨u, F * (∏ i, u i) / exists_section_derivative_matrix d u, h, ⟨U, hxU, a, h_mem_1629 ▸ Ideal.mem_span_singleton_self a, rfl⟩, log_height_linear_family, ?_, ?_⟩
  · rw [hwe u, smul_smul, h_ne_zero_1283]
    congr 1
    field_simp
  · have key : (j * (F * (∏ i, u i) / exists_section_derivative_matrix d u)) ^ (1 : ℚ≥0).den / h ^ (1 : ℚ≥0).num =
        j * (F / (K.eqn x * c) * K.eqn x) * c * (h * exists_section_derivative_matrix d u / ∏ i, u i)⁻¹ := by
      simp only [NNRat.den_one, NNRat.num_one, pow_one]
      field_simp
    rw [key]
    exact mul_mem (mul_mem (mul_mem h_mem_1935 h_mem_1113) h_mem_1318) h_loc_5046

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
