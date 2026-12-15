module
public import P.NumberFieldBoundParameters_M94702
public import P.TorsionDeterminantCyclotomicAction_M33117
public import P.NumberFieldCondition_M73365
public import P.UniformizationChartDegreeBound_M09565
public import P.InjectiveTorsionMapBaseChange_M61010
public import P.TorsionCoordinatesOfNonsingularCurve_M94646
public import P.ModularActionNeZero_M87089
public import P.MatrixReductionExpansion_M64237
public import P.DetMapIntCastReal_M13376

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem modular_function_valuation_criterion (hU : sharp_szpiro_conjecture_4) (h_subset_71 : serre_uniformity_question_1) (h_loc_17789 : torsion_basis_product_formula)
    (hF : sharp_szpiro_conjecture_3) (differential_condition : galois_root_action_eq_torsion_det_pow) (h_le_8273 : polynomial_valuation_condition_10)
    (h_loc_8905 : valuation_condition) (h_loc_19450 : modular_torsion_coordinate_invariance) (h_loc_18205 : torsion_coordinate_fourier_expansion) (h_loc_3615 : torsion_separation_and_pair_fourier_expansions)
    (blo_104 : modular_discriminant_surj_and_orbit_fibers) (h_loc_1625 : modular_value_eq_discriminant) (polynomial_degree_bound_of_dimension_and_order : dedekind_domain_and_field_condition) : NumberFieldBoundParameters := by
  intro K _ _ W₁ W₂ σ₀ p _ hΔ₁ h_loc_5479 hp
  obtain ⟨W, rfl, rfl⟩ : ∃ W : Fin 2 → WeierstrassCurve K, W 0 = W₁ ∧ W 1 = W₂ :=
    ⟨![W₁, W₂], rfl, rfl⟩
  have hW : ∀ i, (W i).Δ ≠ 0 := Fin.forall_fin_two.2 ⟨hΔ₁, h_loc_5479⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨L, _, _, _, _, _, ι, rfl, ⟨ζ, hζ⟩, h_loc_18213⟩ :=
    uniformization_chart_degree_bound hU h_subset_71 h_loc_17789 K W hW σ₀ p hp3
  have hV : ∀ i, ((W i).map (ι.comp (algebraMap K L))).Δ ≠ 0 := fun i => by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 (hW i)
  choose h_loc_12227 aeval_tower_eq_eval_map hc using fun (V : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) =>
    exists_oriented_period_pair hU h_subset_71 V hV p
  choose e he using fun i : Fin 2 => injective_torsion_map_base_change (W i) ι p (aeval_tower_eq_eval_map _ (hV i))
    (hc _ (hV i)).2.2.1 (hc _ (hV i)).2.2.2.1 (h_loc_18213 i)
  let τ : Fin 2 → ℍ := fun i => ⟨(h_loc_12227 _ (hV i)).ω₁ / (h_loc_12227 _ (hV i)).ω₂, (hc _ (hV i)).2.1⟩
  have h_loc_16132 : IsPrimitiveRoot ζ p := by
    have h1 : IsPrimitiveRoot (prime_complex_parameter p) p := by
      have h := ZMod.stdAddChar_coe (N := p) 1
      simp only [Int.cast_one, mul_one] at h
      rw [prime_complex_parameter, h]
      exact Complex.isPrimitiveRoot_exp p (NeZero.ne p)
    rw [← hζ] at h1
    exact h1.of_map_of_injective ι.injective
  have hcyc : ∀ x ∈ prime_complex_subring p, x ∈ ι.fieldRange := by
    intro x hx
    have hle : prime_complex_subring p ≤ ι.fieldRange.toSubring :=
      Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨ζ, hζ⟩)
    exact hle hx
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, ζ, W,
    e, τ, rfl, rfl, h_loc_16132, rfl, ?_, fun i => ⟨(he i).2.1, (he i).2.2⟩, ?_, ?_, ?_⟩
  · intro hei_103
    have key : ∀ (V V' : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) (hV' : V'.Δ ≠ 0), V = V' →
        h_loc_12227 V hV = h_loc_12227 V' hV' ∧ ∀ v, (aeval_tower_eq_eval_map V hV v).xRep 0 = (aeval_tower_eq_eval_map V' hV' v).xRep 0 := by
      rintro V _ hV hV' rfl
      exact ⟨rfl, fun _ => rfl⟩
    have hk := key _ _ (hV 0) (hV 1) (by rw [hei_103])
    refine ⟨UpperHalfPlane.ext ?_, fun v => ι.injective ?_⟩
    · change (h_loc_12227 _ (hV 0)).ω₁ / (h_loc_12227 _ (hV 0)).ω₂ = (h_loc_12227 _ (hV 1)).ω₁ / (h_loc_12227 _ (hV 1)).ω₂
      rw [hk.1]
    · rw [(he 0).1, (he 1).1]
      exact hk.2 v
  · intro i
    refine ⟨h_loc_12227 _ (hV i), (hc _ (hV i)).1, rfl, fun v wed_100 => ?_⟩
    rw [(he i).1 v, (hc _ (hV i)).2.2.2.2 v wed_100, WeierstrassCurve.map_b₂]
    rfl
  · intro σ i M hM
    exact torsion_coordinates_of_nonsingular_curve differential_condition h_loc_17789 (W i) (hW i) p hp3 (e i) ⟨(he i).2.1, (he i).2.2⟩ ζ
      h_loc_16132 σ M hM
  · intro t N A r b β n m R hL ψ hψ
    have hj : ∀ i, modular_discriminant (τ i) = ι (algebraMap K L (jInv_1 (W i))) := by
      intro i
      obtain ⟨h2, h3⟩ := (hc _ (hV i)).1
      have hd : (W i).Δ = ((W i).c₄ ^ 3 - (W i).c₆ ^ 2) / 1728 := by
        rw [eq_div_iff (by norm_num), mul_comm]
        exact (W i).c_relation
      rw [modular_discriminant_eq_invariant_ratio h_loc_1625 (h_loc_12227 _ (hV i)) (τ i) rfl, h2, h3, WeierstrassCurve.map_c₄,
        WeierstrassCurve.map_c₆, jInv_1, hd]
      simp only [RingHom.comp_apply, map_div₀, map_sub, map_pow, map_ofNat]
      ring
    have hw : ∀ i k (v : Fin 2 → ZMod p), v ≠ 0 → modular_torsion_coordinate k p v (τ i) ∈ ι.fieldRange := by
      intro i k v wed_100
      obtain ⟨h0, h1, h2⟩ := modular_torsion_coordinate_formula p (h_loc_12227 _ (hV i)) (τ i) rfl v
      obtain ⟨hg2, hg3⟩ := (hc _ (hV i)).1
      obtain ⟨a, ha⟩ : ∃ a : L, 12 * (h_loc_12227 _ (hV i)).g₂ = ι a :=
        ⟨algebraMap K L (W i).c₄, by rw [hg2, WeierstrassCurve.map_c₄, RingHom.comp_apply]; ring⟩
      obtain ⟨c, hc'⟩ : ∃ c : L, 216 * (h_loc_12227 _ (hV i)).g₃ = ι c :=
        ⟨algebraMap K L (W i).c₆, by rw [hg3, WeierstrassCurve.map_c₆, RingHom.comp_apply]; ring⟩
      obtain ⟨x, hx⟩ : ∃ x : L,
          (h_loc_12227 _ (hV i)).weierstrassP (torsion_representative p (h_loc_12227 _ (hV i)) v) = ι x := by
        refine ⟨(e i v).xRep 0 + algebraMap K L (W i).b₂ / 12, ?_⟩
        rw [map_add, map_div₀, map_ofNat, (he i).1 v, (hc _ (hV i)).2.2.2.2 v wed_100,
          WeierstrassCurve.map_b₂, RingHom.comp_apply]
        ring
      fin_cases k
      · change modular_torsion_coordinate 0 p v (τ i) ∈ _
        rw [h0, ha, hc', hx]
        exact ⟨a * c * x / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change modular_torsion_coordinate 1 p v (τ i) ∈ _
        rw [h1, ha, hc', hx]
        exact ⟨a ^ 2 * x ^ 2 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change modular_torsion_coordinate 2 p v (τ i) ∈ _
        rw [h2, ha, hc', hx]
        exact ⟨c * x ^ 3 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
    have hb : ∀ i (k : Fin r), b k (τ i) ∈ ι.fieldRange := fun i k =>
      CompatibleReductionLift.modular_bound_of_szpiro h_loc_8905 h_le_8273 h_loc_19450 h_loc_18205 h_loc_3615 blo_104 h_loc_1625 hF ι hp hcyc (τ i)
        ⟨_, (hj i).symm⟩ (hw i) hL k
    have hR : R ψ (τ 0) (τ 1) ∈ ι.fieldRange := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
      rw [eq_div_of_mul_eq hn ((mul_comm _ _).trans (hL.tensor ψ (τ 0) (τ 1) hψ))]
      refine Subfield.div_mem _ (Subfield.sum_mem _ fun k _ => Subfield.sum_mem _ fun k' _ =>
        Subfield.mul_mem _ (Subfield.mul_mem _ (hcyc _ (m ψ k k').2) (hb 0 k)) (hb 1 k')) ?_
      exact ⟨n, map_natCast ι n⟩
    obtain ⟨ρ, hρ⟩ := hR
    let θ : prime_complex_subring p →+* L := (ι.rangeRestrictFieldEquiv.symm : ι.fieldRange →+* L).comp
      ((prime_complex_subring p).subtype.codRestrict ι.fieldRange fun x => hcyc x x.2)
    have hθ : ∀ x, ι (θ x) = x := fun x => ι.rangeRestrictFieldEquiv_apply_symm_apply _
    refine ⟨ρ, hρ, fun w => ?_, fun σ => ?_⟩
    · exact CompatibleReductionLift.matrix_reduction_expansion polynomial_degree_bound_of_dimension_and_order ι θ hθ hL (τ 0) (τ 1) _ _ (hj 0).symm (hj 1).symm
        ψ hψ ρ hρ w
    · exact CompatibleReductionLift.matrix_expansion_of_valuation_conditions h_loc_8905 h_le_8273 blo_104 ι hcyc hL (τ 0) (τ 1) (fun k => ⟨hb 0 k, hb 1 k⟩)
        _ _ (hj 0).symm (hj 1).symm ψ hψ ρ hρ σ

end Corollaries_1
