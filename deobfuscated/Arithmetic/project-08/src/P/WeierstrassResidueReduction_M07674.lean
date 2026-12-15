module
public import P.TorsionPeriodValue_M87500
public import P.SemilinearDegreeTransfer_M75244

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane Matrix CongruenceSubgroup
open dedekind_weierstrass_condition_14 dedekind_weierstrass_condition_14.Torsion_1
open scoped MatrixGroups ModularForm Classical

theorem weierstrass_residue_reduction : weierstrass_integrality_condition_17 := by
  intro h_arg_4026 h_loc_21809 h_arg_3568 h_arg_6990 h_arg_1597 F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hκ hρ hM
  have hμ : μ ≠ 0 := hM.1
  have hp3 : 3 ≤ p := by omega
  have h_loc_25167 : Even k := by
    rcases hT.2.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  have h2 : ∀ a : Fin 2 → ZMod p, a + a = 0 → a = 0 := by
    have h_le_6587 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    intro a ha
    funext i
    have : (2 : ZMod p) * a i = 0 := by rw [two_mul]; exact congrFun ha i
    exact (mul_eq_zero.1 this).resolve_left h_le_6587
  obtain ⟨lift_compatibility_of_intertwining, hg3, hc3⟩ := h_loc_21809 p 3 le_rfl
  obtain ⟨polynomial_bound_of_joint_filtration, h_loc_5091, h_loc_9592⟩ := h_loc_21809 p 5 (by norm_num)
  choose h_arg_5950 h_loc_20848 h_loc_12093 using fun x => uniform_multiple_field_point_existence.exists_modular_function h_arg_3568 p n s k κ ρ hp hT hκ hρ x
  have h_loc_24489 : ∀ x (γ : SL(2, ℤ)), (h_arg_5950 x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (h_arg_5950 y : ℍ → ℂ)) := by
    intro x γ
    rw [torsion_modular_representation h_arg_3568 n s k κ ρ hp hT hκ hρ h_arg_5950 h_loc_20848 x γ]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  set integer_ring_criterion_of_saturation := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set valuation_extension_of_approximation := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hf : ∀ x, μ ^ k * h_arg_5950 x τ ∈ Set.range ι := by
    intro x
    refine bombieri_lang_height_hypothesis.finite_orbit_algebraicity ι _ (Set.range fun g : SL(2, ZMod p) =>
      tensor_action_1 ρ g (fun y => μ ^ k * h_arg_5950 y τ) x) (Set.finite_range _) fun σ hσ => ?_
    obtain ⟨t, ht, hζ⟩ := theta_series_specialization (p := p) σ
    obtain ⟨γ, -, -, hγ⟩ := galois_add_char_compatibility h_arg_4026 k lift_compatibility_of_intertwining hg3 hc3 polynomial_bound_of_joint_filtration h_loc_5091 h_loc_9592 h_arg_5950 h_loc_24489 h_loc_12093 σ t ht hζ integer_ring_criterion_of_saturation valuation_extension_of_approximation τ μ hM
      (hσ _) (hσ _)
    exact ⟨_, (modular_representation_estimate_1 h_arg_3568 n s k κ ρ hp hT hκ hρ h_arg_5950 h_loc_20848 x γ τ μ).symm.trans (hγ x).symm⟩
  choose f h_loc_22119 using hf
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine bombieri_lang_height_hypothesis.finite_orbit_algebraicity ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := theta_series_specialization (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, h_arg_4127⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let generator_mem_piece : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := submodule_fg_of_finite_dimensional_containment.period_subgroup τ μ hμ with h_loc_21268
  have hL : is_period_pair (W.baseChange ℂ) L := by
    constructor
    · rw [submodule_fg_of_finite_dimensional_containment.period_subgroup_g_two_eq_eisenstein]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      change _ = integer_ring_criterion_of_saturation / 12
      rw [hM.2.1]
    · rw [submodule_fg_of_finite_dimensional_containment.period_subgroup_g_three_eq_eisenstein]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      change _ = valuation_extension_of_approximation / 216
      rw [hM.2.2]
  obtain ⟨φ, h_surj_15, exists_det_difference_representation, hx⟩ := h_arg_6990 (W.baseChange ℂ) L hL
  set ψ := period_torsion_hom (p := p) τ μ hμ φ exists_det_difference_representation
  have h_inj_64 := torsion_param_injective (p := p) τ μ hμ φ exists_det_difference_representation
  obtain ⟨e', lie_bracket_eq_zero_of_ne, -⟩ := h_arg_1597 F W p hΔ hp3
  set h_loc_12536 := WeierstrassCurve.Affine.Point.map (W' := W) generator_mem_piece
  have h_inj_16 : Function.Injective h_loc_12536 := WeierstrassCurve.Affine.Point.map_injective generator_mem_piece
  have hrange : ∀ b, ∃ a, ψ a = h_loc_12536 (e' b) := fun b => AddMonoidHom.mem_range.1
    (torsion_mem_range τ μ hμ φ h_surj_15 exists_det_difference_representation _ (by
      rw [← map_nsmul, ← map_nsmul]
      have : p • b = 0 := by
        funext i
        simp [nsmul_eq_mul]
      rw [this, map_zero, map_zero]))
  choose M h_loc_15649 using hrange
  have h_loc_3405 : ∀ b c, M (b + c) = M b + M c := fun b c =>
    h_inj_64 (by rw [map_add, h_loc_15649, h_loc_15649, h_loc_15649, map_add, map_add])
  have h_loc_12217 : Function.Injective M := fun b c h => lie_bracket_eq_zero_of_ne.1 (h_inj_16 (by rw [← h_loc_15649, ← h_loc_15649, h]))
  let h_loc_14912 : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' M h_loc_3405
  have hMb : Function.Bijective h_loc_14912 := ⟨h_loc_12217, Finite.injective_iff_surjective.1 h_loc_12217⟩
  let h_loc_17856 := AddEquiv.ofBijective h_loc_14912 hMb
  let e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W := e'.comp h_loc_17856.symm.toAddMonoidHom
  have h_loc_15868 : ∀ a, h_loc_12536 (e a) = ψ a := by
    intro a
    change h_loc_12536 (e' (h_loc_17856.symm a)) = ψ a
    rw [← h_loc_15649]
    congr 1
    exact h_loc_17856.apply_symm_apply a
  have he : torsion_basis_condition_1 W p e := by
    refine ⟨lie_bracket_eq_zero_of_ne.1.comp h_loc_17856.symm.injective, fun T hT => ?_⟩
    obtain ⟨b, rfl⟩ := lie_bracket_eq_zero_of_ne.2 T hT
    exact ⟨h_loc_17856 b, by change e' (h_loc_17856.symm (h_loc_17856 b)) = e' b; rw [h_loc_17856.symm_apply_apply]⟩
  have h_ne_zero_999 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h => ha (h_inj_64 (h.trans (map_zero ψ).symm))
  have h_mem_2075 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → scaled_period_vector τ μ a ∉ L.lattice := fun a ha h =>
    ha ((torsion_mem_lattice_iff_zero τ μ hμ a).1 h)
  have hd : ∀ a : Fin 2 → ZMod p, a ≠ 0 → L.derivWeierstrassP (scaled_period_vector τ μ a) ≠ 0 := by
    intro a ha h0
    have h_loc_8089 := weierstrass_x_of_not_mem_lattice _ L hL φ exists_det_difference_representation hx _ (h_mem_2075 a ha) h0
    apply ha (h2 a (h_inj_64 _))
    rw [map_add, map_zero]
    change φ (scaled_period_vector τ μ a) + φ (scaled_period_vector τ μ a) = 0
    rw [← map_add, ← two_mul, exists_det_difference_representation]
    exact h_loc_8089
  have h_loc_14498 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → (ψ a).xRep 0 =
      L.weierstrassP (scaled_period_vector τ μ a) - (W.baseChange ℂ).b₂ / 12 := fun a ha => hx _ (h_mem_2075 a ha)
  have h_analytic_15 : ∀ L' : PeriodPair, L'.ω₁ = 2 * π / μ * τ → L'.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) =
        L'.weierstrassP (torsion_period_value L' p a) - ι (algebraMap F (AlgebraicClosure F) W.b₂) / 12 := by
    intro L' h1 h2 a ha
    have h_le_2234 : L' = L := by
      obtain ⟨tez_100, twm_100, hi⟩ := L'
      simp only at h1 h2
      subst h1 h2
      rw [h_loc_21268, submodule_fg_of_finite_dimensional_containment.period_subgroup, PeriodPair.mk.injEq]
      constructor <;> ring
    have h_loc_7203 : e a ≠ 0 := fun h => ha (he.1 (h.trans (map_zero e).symm))
    have h3 := map_point_ne_zero generator_mem_piece (e a) h_loc_7203
    have h4 : torsion_period_value L p a = scaled_period_vector τ μ a := by
      rw [torsion_period_value, scaled_period_vector, h_loc_21268, submodule_fg_of_finite_dimensional_containment.period_subgroup]
      ring
    rw [h_le_2234, h4]
    change generator_mem_piece ((e a).xRep 0) = _
    rw [← h3, h_loc_15868, h_loc_14498 a ha]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    rfl
  refine ⟨e, f, ζ, he, fun x => by rw [h_loc_22119, h_loc_20848], h_arg_4127, fun σ => ?_, h_analytic_15⟩
  obtain ⟨σ', hσ'⟩ := bombieri_lang_height_hypothesis.extend_automorphism_to_complex ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, h_loc_19577⟩ := theta_series_specialization (p := p) σ'
  obtain ⟨γ, h3, h5, hθ⟩ := galois_add_char_compatibility h_arg_4026 k lift_compatibility_of_intertwining hg3 hc3 polynomial_bound_of_joint_filtration h_loc_5091 h_loc_9592 h_arg_5950 h_loc_24489 h_loc_12093 σ' t ht h_loc_19577 integer_ring_criterion_of_saturation valuation_extension_of_approximation τ μ
    hM (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ with hG
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => semilinear_degree_transfer t a ᵥ* G.1) fun a b => by rw [semilinear_degree_add, Matrix.add_vecMul]
  have h_le_8091 : Function.Injective A := fun a b h =>
    (nonzero_scalar_equiv t ht).injective (vec_mul_injective G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, h_loc_12536 (galois_action_on_points W σ P) = WeierstrassCurve.Affine.Point.map (W' := W) σA (h_loc_12536 P) := by
    intro P
    have hc : generator_mem_piece.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) = σA.comp generator_mem_piece := by
      ext y
      exact (hσ' y).symm
    simp only [galois_action_on_points, h_loc_12536, WeierstrassCurve.Affine.Point.map_map, hc]
  have h_loc_25190 : ∀ a, (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = ψ.comp A a ∨
      (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = -ψ.comp A a := by
    intro a
    by_cases ha : a = 0
    · left
      subst ha
      simp
    have hAa : A a ≠ 0 := fun h => ha (h_le_8091 (h.trans (map_zero A).symm))
    apply eq_or_eq_neg_of_x_eq_2
    · exact fun h => h_ne_zero_999 a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
    · exact h_ne_zero_999 _ hAa
    change (WeierstrassCurve.Affine.Point.map (W' := W) σA (ψ a)).xRep 0 = (ψ (A a)).xRep 0
    rw [map_point_ne_zero σA _ (h_ne_zero_999 a ha), h_loc_14498 a ha, h_loc_14498 _ hAa]
    obtain ⟨r1, -⟩ := weight_five_modular_form_relation τ μ hμ lift_compatibility_of_intertwining hg3 polynomial_bound_of_joint_filtration h_loc_5091 a (h_mem_2075 a ha) (hd a ha)
    obtain ⟨r2, power_growth_estimate_of_le_pow⟩ := weight_five_modular_form_relation τ μ hμ lift_compatibility_of_intertwining hg3 polynomial_bound_of_joint_filtration h_loc_5091 (A a) (h_mem_2075 _ hAa) (hd _ hAa)
    have hnA : semilinear_degree_transfer t (-a) ᵥ* G.1 = -A a := by
      rw [transfer_comp_neg_eq_id, Matrix.neg_vecMul]
      rfl
    have spe_100 : σ' (μ ^ 3 * lift_compatibility_of_intertwining (-a) τ) = μ ^ 3 * lift_compatibility_of_intertwining (-A a) τ := by rw [h3, hnA]
    have integral_polynomial_hypothesis_of_aux_conditions : σ' (μ ^ 5 * polynomial_bound_of_joint_filtration (-a) τ) = μ ^ 5 * polynomial_bound_of_joint_filtration (-A a) τ := by rw [h5, hnA]
    have key : σ' (L.weierstrassP (scaled_period_vector τ μ a)) = L.weierstrassP (scaled_period_vector τ μ (A a)) := by
      have := congrArg σ' r1
      rw [map_mul, spe_100, map_mul, map_neg, map_pow, map_natCast, integral_polynomial_hypothesis_of_aux_conditions] at this
      exact mul_right_cancel₀ power_growth_estimate_of_le_pow (this.trans r2.symm)
    change σ' (L.weierstrassP (scaled_period_vector τ μ a) - (W.baseChange ℂ).b₂ / 12) =
      L.weierstrassP (scaled_period_vector τ μ (A a)) - (W.baseChange ℂ).b₂ / 12
    rw [map_sub, map_div₀, key, map_ofNat]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    exact hfix _
  have h_loc_1946 : σ ζ = ζ ^ t.val := ι.injective (by
    rw [← hσ', h_arg_4127, h_loc_19577, map_pow, h_arg_4127, std_add_char_eq_pow])
  have h_loc_24996 : (fun y => ι (f y)) = fun y => μ ^ k * h_arg_5950 y τ := funext h_loc_22119
  rcases global_sign_of_pointwise_sign ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A) (h_inj_64.comp h_le_8091) h2
      h_loc_25190 with hpos | hneg
  · refine ⟨t, G, h_loc_1946, fun a => h_inj_16 ?_, fun x => ?_⟩
    · rw [hcomm, h_loc_15868, h_loc_15868]
      exact hpos a
    · rw [← hσ', h_loc_22119, hθ x, h_loc_24996, modular_representation_estimate_1 h_arg_3568 n s k κ ρ hp hT hκ hρ h_arg_5950 h_loc_20848 x γ τ μ]
  · have h_loc_17088 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-γ) = -G := by
      ext i j
      simp [hG]
    refine ⟨t, -G, h_loc_1946, fun a => h_inj_16 ?_, fun x => ?_⟩
    · rw [hcomm, h_loc_15868, h_loc_15868]
      refine (hneg a).trans ?_
      change -ψ (A a) = ψ (semilinear_degree_transfer t a ᵥ* (-G).1)
      rw [← map_neg]
      congr 1
      change -(semilinear_degree_transfer t a ᵥ* G.1) = semilinear_degree_transfer t a ᵥ* (-G).1
      rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]
    · rw [← hσ', h_loc_22119, hθ x, ← slash_neg_of_even _ k h_loc_25167 γ, h_loc_24996,
        modular_representation_estimate_1 h_arg_3568 n s k κ ρ hp hT hκ hρ h_arg_5950 h_loc_20848 x (-γ) τ μ, h_loc_17088]

end Corollaries_1
