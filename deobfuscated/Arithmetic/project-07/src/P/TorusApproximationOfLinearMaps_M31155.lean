module
public import P.WeightedLinearOperator_M29572
public import P.IsUnitOfMapIsUnit_M80536
public import P.ExistsFilteredSectionPair_M23781
public import P.FgTopOfFiniteExtension_M60066
public import P.RationalEvalOfProjectiveValuation_M67235
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.FieldTheory.RatFunc.Valuation

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial IntermediateField

namespace polynomial_solutions_constant

theorem algebra_map_rat_func_eq_aeval (g : ℚ[X]) : algebraMap ℚ[X] (RatFunc ℚ) g = aeval (RatFunc.X : RatFunc ℚ) g := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem adjoin_ratfunc_x_eq_top : ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  have h : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ := fun g => by
    rw [algebra_map_rat_func_eq_aeval]
    exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ _)
  rw [← RatFunc.num_div_denom f]
  exact div_mem (h _) (h _)

theorem transcendental_image_power_series_variable : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
  convert RatFunc.transcendental_X (K := ℚ)
  exact Subsingleton.elim _ _

theorem exists_normalized_derivation : ∃ δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ), δ RatFunc.X = 1 := by
  have : FiniteDimensional ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ (RatFunc ℚ) :=
    Module.finite_of_finrank_eq_succ (finrank_eq_one_iff_eq_top.mpr adjoin_ratfunc_x_eq_top)
  have trace_bound_of_entry_bounds := tower_pairing_criterion.continuous_subfield_condition_1.trdeg_eq_one_of_finite_over_simple (F := ℚ) RatFunc.X transcendental_image_power_series_variable
  obtain ⟨b, hb⟩ := tower_pairing_criterion.valuation_descent_condition_1.exists_filtered_section_pair trace_bound_of_entry_bounds RatFunc.X transcendental_image_power_series_variable
  refine ⟨(b.coord ()).compDer (KaehlerDifferential.D ℚ (RatFunc ℚ)), ?_⟩
  simp [← hb]

variable {δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)}

theorem derivation_map_polynomial (hδ : δ RatFunc.X = 1) (g : ℚ[X]) :
    δ (algebraMap ℚ[X] (RatFunc ℚ) g) = algebraMap ℚ[X] (RatFunc ℚ) (derivative g) := by
  rw [algebra_map_rat_func_eq_aeval, Derivation.map_aeval, hδ, smul_eq_mul, mul_one, algebra_map_rat_func_eq_aeval]

theorem derivation_mem_local_ring (hδ : δ RatFunc.X = 1) (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) {f : RatFunc ℚ} (hf : f ∈ O) : δ f ∈ O := by
  set N := algebraMap ℚ[X] (RatFunc ℚ) f.num
  set D := algebraMap ℚ[X] (RatFunc ℚ) f.denom
  have hD0 : D ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr f.denom_ne_zero
  have h_loc_9999 : N / D = f := RatFunc.num_div_denom f
  have h_mem_583 : D⁻¹ ∈ O := by
    by_contra h
    have hlt : O.valuation D < 1 := by
      have h1 : 1 < O.valuation D⁻¹ := by rw [← not_le, O.valuation_le_one_iff]; exact h
      rwa [O.valuation.one_lt_val_iff (inv_ne_zero hD0), inv_inv] at h1
    have hN : O.valuation N < 1 := by
      have hf1 : O.valuation f ≤ 1 := (O.valuation_le_one_iff f).mpr hf
      have : N = f * D := by rw [← h_loc_9999]; field_simp
      rw [this, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hf1) hlt
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom f
    have h1 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hab
    rw [map_add, map_mul, map_mul, map_one] at h1
    have h_lt_299 : O.valuation (algebraMap ℚ[X] (RatFunc ℚ) a * N + algebraMap ℚ[X] (RatFunc ℚ) b * D) < 1 := by
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO a))) hN
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO b))) hlt
    rw [h1, map_one] at h_lt_299
    exact lt_irrefl _ h_lt_299
  rw [← h_loc_9999, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, derivation_map_polynomial hδ,
    derivation_map_polynomial hδ]
  exact O.toSubring.mul_mem (O.toSubring.pow_mem h_mem_583 2)
    (O.toSubring.sub_mem (O.toSubring.mul_mem (hO _) (hO _)) (O.toSubring.mul_mem (hO _) (hO _)))

theorem exists_bounded_nonzero_polynomial {F : RatFunc ℚ}
    (hF : ∀ O : ValuationSubring (RatFunc ℚ), (∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) → F ∈ O) :
    ∃ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g = F := by
  refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc ℚ) F fun v => ?_
  refine (Valuation.mem_valuationSubring_iff _ _).mp (hF _ fun g => ?_)
  rw [Valuation.mem_valuationSubring_iff, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one g

theorem constants_mem_of_polynomials_mem (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) (c : ℚ) : algebraMap ℚ (RatFunc ℚ) c ∈ O := by
  have h : algebraMap ℚ (RatFunc ℚ) = (algebraMap ℚ[X] (RatFunc ℚ)).comp C := Subsingleton.elim _ _
  rw [h]
  exact hO _

open Classical in
def rational_function_valuation_subring : ValuationSubring (RatFunc ℚ) := (RatFunc.inftyValuation ℚ).valuationSubring

open Classical in
theorem mem_infinity_ring_iff (f : RatFunc ℚ) : f ∈ rational_function_valuation_subring ↔ RatFunc.inftyValuation ℚ f ≤ 1 :=
  Valuation.mem_valuationSubring_iff _ _

open Classical in
theorem inv_polynomial_mem_infinity_ring {g : ℚ[X]} (hg : g ≠ 0) : (algebraMap ℚ[X] (RatFunc ℚ) g)⁻¹ ∈ rational_function_valuation_subring := by
  rw [mem_infinity_ring_iff, map_inv₀, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial _ hg]
  rw [← WithZero.exp_neg, WithZero.exp_le_one_iff]
  simp

theorem ratfunc_x_not_mem_infinity_ring : (RatFunc.X : RatFunc ℚ) ∉ rational_function_valuation_subring := by
  classical
  rw [mem_infinity_ring_iff, RatFunc.inftyValuation.X, WithZero.exp_le_one_iff]
  simp

theorem infinity_valuation_variable_gt_one : 1 < rational_function_valuation_subring.valuation (RatFunc.X : RatFunc ℚ) := by
  rw [← not_le, rational_function_valuation_subring.valuation_le_one_iff]
  exact ratfunc_x_not_mem_infinity_ring

theorem polynomial_valuation_not_lt_one {g : ℚ[X]} (hg : g ≠ 0) :
    ¬ rational_function_valuation_subring.valuation (algebraMap ℚ[X] (RatFunc ℚ) g) < 1 := by
  have h0 : algebraMap ℚ[X] (RatFunc ℚ) g ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hg
  intro h
  have h1 : 1 < rational_function_valuation_subring.valuation (algebraMap ℚ[X] (RatFunc ℚ) g)⁻¹ := by
    rwa [rational_function_valuation_subring.valuation.one_lt_val_iff (inv_ne_zero h0), inv_inv]
  rw [← not_le, rational_function_valuation_subring.valuation_le_one_iff] at h1
  exact h1 (inv_polynomial_mem_infinity_ring hg)

theorem rational_mem_infinity_ring (c : ℚ) : algebraMap ℚ (RatFunc ℚ) c ∈ rational_function_valuation_subring := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have h : algebraMap ℚ (RatFunc ℚ) c = RatFunc.C c := Subsingleton.elim (algebraMap ℚ (RatFunc ℚ))
    (RatFunc.C : ℚ →+* RatFunc ℚ) ▸ rfl
  rw [h, mem_infinity_ring_iff, RatFunc.inftyValuation.C _ hc0]

theorem derivative_valuation_lt_one (hδ : δ RatFunc.X = 1) {f : RatFunc ℚ} (hf : f ∈ rational_function_valuation_subring) :
    rational_function_valuation_subring.valuation (δ f) < 1 := by
  rcases eq_or_ne f 0 with rfl | eq_zero_of_rat_mul_integral
  · simp
  have hc := rational_mem_infinity_ring
  have hnum : f.num ≠ 0 := RatFunc.num_ne_zero eq_zero_of_rat_mul_integral
  have exh_100 : RatFunc.X * δ f / f ∈ rational_function_valuation_subring := by
    have hsplit : f = aeval RatFunc.X f.num / aeval RatFunc.X f.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [algebra_map_rat_func_eq_aeval, algebra_map_rat_func_eq_aeval]
    have hP : aeval (RatFunc.X : RatFunc ℚ) f.num ≠ 0 := by
      rw [← algebra_map_rat_func_eq_aeval]; exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hnum
    have hQ : aeval (RatFunc.X : RatFunc ℚ) f.denom ≠ 0 := by
      rw [← algebra_map_rat_func_eq_aeval]; exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr f.denom_ne_zero
    have heq : RatFunc.X * δ (aeval RatFunc.X f.num / aeval RatFunc.X f.denom) /
        (aeval RatFunc.X f.num / aeval RatFunc.X f.denom) = RatFunc.X * δ (aeval RatFunc.X f.num) /
          aeval RatFunc.X f.num - RatFunc.X * δ (aeval RatFunc.X f.denom) / aeval RatFunc.X f.denom := by
      rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [hsplit, heq]
    exact rational_function_valuation_subring.toSubring.sub_mem
      (tower_pairing_criterion.rational_function_integrality.log_deriv_aeval_bound rational_function_valuation_subring hc δ hδ infinity_valuation_variable_gt_one hnum)
      (tower_pairing_criterion.rational_function_integrality.log_deriv_aeval_bound rational_function_valuation_subring hc δ hδ infinity_valuation_variable_gt_one f.denom_ne_zero)
  have h_loc_24386 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have heq : δ f = (RatFunc.X * δ f / f) * f * RatFunc.X⁻¹ := by field_simp
  have h_loc_5972 : rational_function_valuation_subring.valuation (RatFunc.X : RatFunc ℚ)⁻¹ < 1 :=
    (rational_function_valuation_subring.valuation.one_lt_val_iff h_loc_24386).mp infinity_valuation_variable_gt_one
  rw [heq, map_mul, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) h_loc_5972
  exact mul_le_one' ((rational_function_valuation_subring.valuation_le_one_iff _).mpr exh_100) ((rational_function_valuation_subring.valuation_le_one_iff _).mpr hf)

section Embedding
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_rational_presentation_over_subfield {t : F} (ht : Transcendental k t) {p : k[X]} (hp : 0 < p.natDegree) :
    ∃ σ : k⟮t⟯ →+* RatFunc k, ∀ g : k[X], σ (aeval (AdjoinSimple.gen k t) g) =
      algebraMap k[X] (RatFunc k) (eval₂RingHom (algebraMap k k[X]) p g) := by
  let φ : k[X] →+* RatFunc k := (algebraMap k[X] (RatFunc k)).comp (eval₂RingHom (algebraMap k k[X]) p)
  have hφ : Function.Injective φ := by
    refine (RatFunc.algebraMap_injective k).comp fun a b hab => ?_
    rw [← sub_eq_zero]
    have h : (a - b).comp p = 0 := by
      rw [comp, ← algebraMap_eq]
      simpa [sub_eq_zero] using hab
    rcases comp_eq_zero_iff.mp h with h | ⟨-, h⟩
    · exact h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      omega
  have hle : nonZeroDivisors k[X] ≤ (nonZeroDivisors (RatFunc k)).comap φ := fun g hg => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (map_ne_zero_iff φ hφ).mpr (nonZeroDivisors.ne_zero hg)
  refine ⟨(RatFunc.liftRingHom φ hle).comp (RatFunc.algEquivOfTranscendental t ht).symm.toRingEquiv.toRingHom,
    fun g => ?_⟩
  simp [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap, φ]

theorem algebraic_coordinate_bound (G : k[X][X]) {t y : F} (hM : Corollaries_1.Curves_1.IntegralProjectiveFamily G t y) {p q : k[X]}
    (hp : 0 < p.natDegree) (hpq : G.eval₂ (eval₂RingHom (algebraMap k k[X]) p) q = 0) :
    ∃ ι : F →+* RatFunc k, ι t = algebraMap k[X] (RatFunc k) p := by
  set E := k⟮t⟯
  obtain ⟨σ, hσ⟩ := exists_rational_presentation_over_subfield hM.transcendental hp
  let ψ : k[X] →+* E := (aeval (AdjoinSimple.gen k t)).toRingHom
  have hψ : (algebraMap E F).comp ψ = (aeval t : k[X] →ₐ[k] F).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have h_inj_116 : Function.Injective ψ := by
    intro a b hab
    have h := congrArg (algebraMap E F) hab
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, hψ] at h
    exact (transcendental_iff_injective.mp hM.transcendental) h
  have h_loc_5935 : aeval y (G.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hψ]
    exact hM.root
  have hn : 0 < Module.finrank E F := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional E F := Module.finite_of_finrank_pos hn
  have hyi : IsIntegral E y := IsIntegral.of_finite E y
  obtain ⟨r, hr⟩ := minpoly.dvd E y h_loc_5935
  have htop : E⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := k), adjoin_simple_adjoin_simple]
    exact hM.adjoin_eq
  have exists_weighted_homogeneous_monic_relation : (minpoly E y).natDegree = G.natDegree := by
    rw [← adjoin.finrank hyi, htop, finrank_top', hM.natDegree_eq]
  have h_loc_25150 : (G.map ψ).natDegree = G.natDegree := natDegree_map_eq_of_injective h_inj_116 G
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    rw [hr, natDegree_zero] at h_loc_25150
    exact absurd h_loc_25150.symm hM.natDegree_pos.ne'
  have h_le_4856 : r.natDegree = 0 := by
    have h := natDegree_mul (minpoly.ne_zero hyi) hr0
    rw [← hr, h_loc_25150, exists_weighted_homogeneous_monic_relation] at h
    omega
  have hrc : r.coeff 0 ≠ 0 := fun h => hr0 (by rw [eq_C_of_natDegree_eq_zero h_le_4856, h, C_0])
  let _ : Algebra E (RatFunc k) := σ.toAlgebra
  have h_loc_249 : σ.comp ψ = (algebraMap k[X] (RatFunc k)).comp (eval₂RingHom (algebraMap k k[X]) p) :=
    RingHom.ext fun g => hσ g
  have scaled_root_bound : aeval (algebraMap k[X] (RatFunc k) q) (minpoly E y) = 0 := by
    have h1 : aeval (algebraMap k[X] (RatFunc k) q) (G.map ψ) = 0 := by
      rw [aeval_def, eval₂_map, RingHom.algebraMap_toAlgebra, h_loc_249, ← hom_eval₂, hpq, map_zero]
    rw [hr, eq_C_of_natDegree_eq_zero h_le_4856, map_mul, aeval_C, mul_eq_zero] at h1
    rcases h1 with h | h
    · exact h
    · exact absurd ((map_eq_zero_iff _ (algebraMap E (RatFunc k)).injective).mp h) hrc
  have hmem : algebraMap k[X] (RatFunc k) q ∈ (minpoly E y).aroots (RatFunc k) := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hyi, scaled_root_bound⟩
  let τ : E⟮y⟯ →ₐ[E] RatFunc k := (algHomAdjoinIntegralEquiv E hyi).symm ⟨_, hmem⟩
  let ι : F →ₐ[E] RatFunc k := τ.comp ((equivOfEq htop).symm.toAlgHom.comp topEquiv.symm.toAlgHom)
  refine ⟨ι.toRingHom, ?_⟩
  change ι t = _
  rw [← AdjoinSimple.algebraMap_gen k t, ι.commutes, RingHom.algebraMap_toAlgebra]
  have h := hσ X
  rw [aeval_X] at h
  rw [h, coe_eval₂RingHom, eval₂_X]

end Embedding

variable {K : Type} [Field K] [Algebra ℚ K]

theorem rat_smul_rat_func (c : ℚ) (y : RatFunc ℚ) : c • y = algebraMap ℚ (RatFunc ℚ) c * y := by
  rw [RatFunc.smul_eq_C_mul]
  congr 1
  exact congrArg (· c) (Subsingleton.elim (RatFunc.C : ℚ →+* RatFunc ℚ) _)

theorem etale_chart_is_scalar_tower (ι : K →ₐ[ℚ] RatFunc ℚ) :
    letI : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
    IsScalarTower ℚ K (RatFunc ℚ) := by
  let : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  refine ⟨fun c a x => ?_⟩
  rw [rat_smul_rat_func, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
    mul_assoc]
  congr 1
  exact ι.commutes c

def torus_approximation_of_linear_maps (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) : Ω[K⁄ℚ] →ₗ[ℚ] RatFunc ℚ :=
  letI : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K (RatFunc ℚ) := etale_chart_is_scalar_tower ι
  (Derivation.liftKaehlerDifferential (δ.compAlgebraMap K)).restrictScalars ℚ

theorem differential_map_smul_derivation (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (a u : K) :
    torus_approximation_of_linear_maps ι δ (a • KaehlerDifferential.D ℚ K u) = ι a * δ (ι u) := by
  let : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (RatFunc ℚ) := etale_chart_is_scalar_tower ι
  simp [torus_approximation_of_linear_maps, Algebra.smul_def]
  rfl

theorem ordered_family_tail_bound (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ))
    (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) (S : Submodule ℚ (RatFunc ℚ))
    (hS : ∀ a ∈ O, ∀ u ∈ O, a * δ u ∈ S) {s : Ω[K⁄ℚ]} (hs : s ∈ Corollaries_1.Curves_1.joint_arithmetic_bounds ℚ K) :
    torus_approximation_of_linear_maps ι δ s ∈ S := by
  unfold Corollaries_1.Curves_1.joint_arithmetic_bounds at hs
  rw [Submodule.mem_iInf] at hs
  have h := hs (O.comap (ι : K →+* RatFunc ℚ))
  rw [Submodule.mem_iInf] at h
  have h' := h fun c => by
    rw [ValuationSubring.mem_comap]
    simpa using hO c
  clear h hs
  induction h' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [differential_map_smul_derivation]
    exact hS _ (ValuationSubring.mem_comap.mp hc) _ (ValuationSubring.mem_comap.mp hu)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | smul c x _ hx => rw [LinearMap.map_smul]; exact S.smul_mem c hx

def valuation_ring_submodule (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) :
    Submodule ℚ (RatFunc ℚ) where
  carrier := O
  add_mem' := O.add_mem _ _
  zero_mem' := O.zero_mem
  smul_mem' c x hx := by
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (hO c) hx

def valuation_ideal_submodule (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) :
    Submodule ℚ (RatFunc ℚ) where
  carrier := {x | O.valuation x < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact Valuation.map_add_lt _ ha hb
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Algebra.smul_def, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO c))) hx

theorem mem_valuation_ideal_submodule_iff (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) (x : RatFunc ℚ) :
    x ∈ valuation_ideal_submodule O hO ↔ O.valuation x < 1 := Iff.rfl

theorem function_field_invariant_eq_zero (hK : Corollaries_1.Curves_1.IsCurveFunctionField ℚ K) (ι : K →ₐ[ℚ] RatFunc ℚ) {t : K} (ht : Transcendental ℚ t)
    {p : ℚ[X]} (hp : 0 < p.natDegree) (hι : ι t = algebraMap ℚ[X] (RatFunc ℚ) p) :
    Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry ℚ K = 0 := by
  obtain ⟨δ, hδ⟩ := exists_normalized_derivation
  obtain ⟨⟨t', ht', hfin⟩, -⟩ := hK
  have trace_bound_of_entry_bounds := tower_pairing_criterion.continuous_subfield_condition_1.trdeg_eq_one_of_finite_over_simple t' ht'
  obtain ⟨b, hb⟩ := tower_pairing_criterion.valuation_descent_condition_1.exists_filtered_section_pair trace_bound_of_entry_bounds t ht
  unfold Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry
  by_contra eva_108
  have hbot : Corollaries_1.Curves_1.joint_arithmetic_bounds ℚ K ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at eva_108
    exact eva_108 rfl
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hsum : s = b.repr s () • KaehlerDifferential.D ℚ K t := by
    conv_lhs => rw [← b.sum_repr s]
    simp [hb]
  obtain ⟨c, hsum⟩ : ∃ c : K, s = c • KaehlerDifferential.D ℚ K t := ⟨_, hsum⟩
  have hc0 : c ≠ 0 := fun h => hs0 (by rw [hsum, h, zero_smul])
  have hF : torus_approximation_of_linear_maps ι δ s = ι c * algebraMap ℚ[X] (RatFunc ℚ) (derivative p) := by
    rw [hsum, differential_map_smul_derivation, hι, derivation_map_polynomial hδ]
  obtain ⟨g, hg⟩ := exists_bounded_nonzero_polynomial (F := torus_approximation_of_linear_maps ι δ s) fun O hO =>
    ordered_family_tail_bound ι δ O (constants_mem_of_polynomials_mem O hO) (valuation_ring_submodule O (constants_mem_of_polynomials_mem O hO))
      (fun a ha u hu => O.mul_mem _ _ ha (derivation_mem_local_ring hδ O hO hu)) hs
  have hinf : torus_approximation_of_linear_maps ι δ s ∈ valuation_ideal_submodule rational_function_valuation_subring (rational_mem_infinity_ring) :=
    ordered_family_tail_bound ι δ rational_function_valuation_subring rational_mem_infinity_ring _ (fun a ha u hu => by
      rw [mem_valuation_ideal_submodule_iff, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((rational_function_valuation_subring.valuation_le_one_iff _).mpr ha))
        (derivative_valuation_lt_one hδ hu)) hs
  have hg0 : g = 0 := by
    by_contra hg0
    rw [mem_valuation_ideal_submodule_iff, ← hg] at hinf
    exact polynomial_valuation_not_lt_one hg0 hinf
  rw [hg0, map_zero, eq_comm, hF, mul_eq_zero] at hg
  rcases hg with h | h
  · exact hc0 ((map_eq_zero_iff ι ι.toRingHom.injective).mp h)
  · have h' : derivative p = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mp h
    exact hp.ne' (Polynomial.derivative_eq_zero.mp h')

theorem degree_zero_of_constant_specialization {G : ℚ[X][X]} (hG : Irreducible G) (hne_106 : 0 < G.natDegree) {c : ℚ} {q : ℚ[X]}
    (hpq : G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) (C c)) q = 0) : q.natDegree = 0 := by
  by_contra hq
  have hcomp : eval₂RingHom (algebraMap ℚ ℚ[X]) (C c) = C.comp (evalRingHom c) := by
    refine RingHom.ext fun g => ?_
    simp only [coe_eval₂RingHom, RingHom.comp_apply, coe_evalRingHom, algebraMap_eq]
    exact eval₂_at_apply C c
  rw [hcomp, ← eval₂_map, ← comp] at hpq
  have is_unit_of_matrix_base_change : G.map (evalRingHom c) = 0 := by
    rcases comp_eq_zero_iff.mp hpq with h | ⟨-, h⟩
    · exact h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      exact absurd this hq
  have hdvd : C (X - C c) ∣ G := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => dvd_iff_isRoot.mpr ?_
    have h := congrArg (coeff · i) is_unit_of_matrix_base_change
    simpa using h
  obtain ⟨H, hH⟩ := hdvd
  rcases hG.isUnit_or_isUnit hH with h | h
  · have h' := natDegree_eq_zero_of_isUnit (isUnit_C.mp h)
    rw [natDegree_X_sub_C] at h'
    exact one_ne_zero h'
  · have h' := natDegree_mul_le (p := C (X - C c)) (q := H)
    rw [← hH, natDegree_C, natDegree_eq_zero_of_isUnit h] at h'
    omega

end polynomial_solutions_constant

open polynomial_solutions_constant in
theorem polynomial_solutions_are_constant : polynomial_solutions_constant := by
  intro G g p q hG ⟨K, _, _, t, y, hM, hK, hgen⟩ hg hpq
  have hp : p.natDegree = 0 := by
    by_contra hp
    obtain ⟨ι, hι⟩ := algebraic_coordinate_bound G hM (Nat.pos_of_ne_zero hp) hpq
    have h0 := function_field_invariant_eq_zero hK ι.toRatAlgHom hM.transcendental (Nat.pos_of_ne_zero hp) hι
    omega
  refine ⟨hp, ?_⟩
  rw [eq_C_of_natDegree_eq_zero hp] at hpq
  exact degree_zero_of_constant_specialization (bivariate_irreducibility G hG) hM.natDegree_pos hpq

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
