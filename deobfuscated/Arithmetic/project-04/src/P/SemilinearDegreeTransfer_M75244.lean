module
public import P.ModularResidueValue_M31420
public import P.FiniteOrbitAlgebraicity_M77491
public import P.PeriodSubgroupGTwoEqEisenstein_M37687
public import P.ExistsModularFunction_M44519
public import P.FiniteNumberFieldEstimate_M76402

@[expose] public section

namespace Corollaries_1.dedekind_weierstrass_condition_14

open AbcStatement_1 UpperHalfPlane Matrix CongruenceSubgroup
open _root_.Corollaries_1.dedekind_weierstrass_condition_14.Torsion_1
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

def semilinear_degree_transfer (t : ZMod p) (a : Fin 2 → ZMod p) : Fin 2 → ZMod p := ![a 0, t * a 1]

lemma semilinear_degree_add (t : ZMod p) (a b : Fin 2 → ZMod p) : semilinear_degree_transfer t (a + b) = semilinear_degree_transfer t a + semilinear_degree_transfer t b := by
  funext i
  fin_cases i <;> simp [semilinear_degree_transfer, mul_add]

lemma transfer_comp_neg_eq_id (t : ZMod p) (a : Fin 2 → ZMod p) : semilinear_degree_transfer t (-a) = -semilinear_degree_transfer t a := by
  funext i
  fin_cases i <;> simp [semilinear_degree_transfer]

def nonzero_scalar_equiv (t : ZMod p) (ht : t ≠ 0) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun := semilinear_degree_transfer t
  invFun := semilinear_degree_transfer t⁻¹
  left_inv a := by
    funext i
    fin_cases i <;> simp [semilinear_degree_transfer, inv_mul_cancel_left₀ ht]
  right_inv a := by
    funext i
    fin_cases i <;> simp [semilinear_degree_transfer, mul_inv_cancel_left₀ ht]

lemma theta_series_specialization (σ : ℂ ≃+* ℂ) :
    ∃ t : ZMod p, t ≠ 0 ∧ σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hζ : ZMod.stdAddChar (1 : ZMod p) = Complex.exp (2 * Real.pi * Complex.I / p) := by
    have := ZMod.stdAddChar_coe (N := p) 1
    simpa using this
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
    rw [hζ]
    exact Complex.isPrimitiveRoot_exp p hp0
  have ten_101 : σ (ZMod.stdAddChar (1 : ZMod p)) ^ p = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one ten_101
  refine ⟨(i : ZMod p), ?_, ?_⟩
  · intro h0
    have mul_vec_mem_kernel : i = 0 := by
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact Nat.eq_zero_of_dvd_of_lt h0 hi
    subst mul_vec_mem_kernel
    have : σ (ZMod.stdAddChar (1 : ZMod p)) = σ 1 := by rw [← hi', pow_zero, map_one]
    have h1 := σ.injective this
    have := hprim.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    have hp1 : p ∣ 1 := this.1 h1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hp1)
  · rw [← hi', ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

lemma std_add_char_eq_pow (t : ZMod p) :
    ZMod.stdAddChar t = ZMod.stdAddChar (1 : ZMod p) ^ t.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

lemma torsion_modular_representation (hMod : weierstrass_character_condition_1) (n s k : ℕ) (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hp : 20 ≤ p) (hT : torsion_bound_condition_1 p n s k)
    (hκ : modular_weight_condition_1 n κ) (hρ : representation_condition ρ) (h_arg_5950 : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (h_loc_20848 : ∀ x, ⇑(h_arg_5950 x) = fun τ => torsion_coordinate_value κ s τ x) (x : Fin 3 → ZMod p) (γ : SL(2, ℤ)) :
    (h_arg_5950 x : ℍ → ℂ) ∣[(k : ℤ)] γ = ∑ y, (∏ i, ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (x i) (y i)) • (h_arg_5950 y : ℍ → ℂ) := by
  funext τ
  rw [h_loc_20848, (hMod p n s k κ ρ hp hT hκ hρ).1 γ τ x, tensor_action_1, Finset.sum_apply]
  simp [h_loc_20848]

lemma modular_representation_estimate_1 (hMod : weierstrass_character_condition_1) (n s k : ℕ) (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hp : 20 ≤ p) (hT : torsion_bound_condition_1 p n s k)
    (hκ : modular_weight_condition_1 n κ) (hρ : representation_condition ρ) (h_arg_5950 : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (h_loc_20848 : ∀ x, ⇑(h_arg_5950 x) = fun τ => torsion_coordinate_value κ s τ x) (x : Fin 3 → ZMod p) (γ : SL(2, ℤ)) (τ : ℍ)
    (μ : ℂ) :
    μ ^ k * ((h_arg_5950 x : ℍ → ℂ) ∣[(k : ℤ)] γ) τ = tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun y => μ ^ k * h_arg_5950 y τ) x := by
  rw [torsion_modular_representation hMod n s k κ ρ hp hT hκ hρ h_arg_5950 h_loc_20848 x γ, tensor_action_1, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma galois_add_char_compatibility (h_arg_4026 : modular_form_conjugation_condition) (k : ℕ) (lift_compatibility_of_intertwining : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * lift_compatibility_of_intertwining a τ = finite_number_field_estimate_1 3 a τ)
    (hc3 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (lift_compatibility_of_intertwining a)).coeff m) = (qExpansion p (lift_compatibility_of_intertwining ![a 0, t * a 1])).coeff m)
    (polynomial_bound_of_joint_filtration : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (h_loc_5091 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * polynomial_bound_of_joint_filtration a τ = finite_number_field_estimate_1 5 a τ)
    (h_loc_9592 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (polynomial_bound_of_joint_filtration a)).coeff m) = (qExpansion p (polynomial_bound_of_joint_filtration ![a 0, t * a 1])).coeff m)
    (h_arg_5950 : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (h_loc_24489 : ∀ x (γ : SL(2, ℤ)), (h_arg_5950 x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (h_arg_5950 y : ℍ → ℂ)))
    (h_loc_12093 : ∀ x m, ∃ c : ℤ, (qExpansion p (h_arg_5950 x)).coeff m = c)
    (σ : ℂ ≃+* ℂ) (t : ZMod p) (ht : t ≠ 0) (hζ : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t)
    (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) (hM : vojta_estimate_condition c₄ c₆ τ μ) (h4 : σ c₄ = c₄) (abv_100 : σ c₆ = c₆) :
    ∃ γ : SL(2, ℤ),
      (∀ b, σ (μ ^ 3 * lift_compatibility_of_intertwining b τ) =
        μ ^ 3 * lift_compatibility_of_intertwining (semilinear_degree_transfer t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      (∀ b, σ (μ ^ 5 * polynomial_bound_of_joint_filtration b τ) =
        μ ^ 5 * polynomial_bound_of_joint_filtration (semilinear_degree_transfer t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      ∀ x, σ (μ ^ k * h_arg_5950 x τ) = μ ^ k * ((h_arg_5950 x : ℍ → ℂ) ∣[(k : ℤ)] γ) τ := by
  let wt : (Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) ⊕ (Fin 3 → ZMod p) → ℕ :=
    Sum.elim (fun _ => 3) (Sum.elim (fun _ => 5) fun _ => k)
  let G : ∀ i, ModularForm (Gamma p) (wt i) := fun i => match i with
    | .inl a => lift_compatibility_of_intertwining a
    | .inr (.inl a) => polynomial_bound_of_joint_filtration a
    | .inr (.inr x) => h_arg_5950 x
  let u : Equiv.Perm ((Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) ⊕ (Fin 3 → ZMod p)) :=
    Equiv.sumCongr (nonzero_scalar_equiv t ht) (Equiv.sumCongr (nonzero_scalar_equiv t ht) (Equiv.refl _))
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨γ, hγ⟩ := h_arg_4026 p _ wt G σ u hp1 (by rintro (a | a | x) <;> rfl) (by
    rintro (a | a | x) γ
    · refine Submodule.subset_span ⟨.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1),
        rfl, ?_⟩
      exact slash_eq_residue_action 3 lift_compatibility_of_intertwining hg3 a γ
    · refine Submodule.subset_span ⟨.inr (.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)),
        rfl, ?_⟩
      exact slash_eq_residue_action 5 polynomial_bound_of_joint_filtration h_loc_5091 a γ
    · refine Submodule.span_mono ?_ (h_loc_24489 x γ)
      rintro _ ⟨y, rfl⟩
      exact ⟨.inr (.inr y), rfl, rfl⟩) (by
    rintro (a | a | x) m
    · exact hc3 σ t hζ a m
    · exact h_loc_9592 σ t hζ a m
    · obtain ⟨c, hc⟩ := h_loc_12093 x m
      change σ ((qExpansion p (h_arg_5950 x)).coeff m) = (qExpansion p (h_arg_5950 x)).coeff m
      rw [hc, map_intCast]) c₄ c₆ τ τ μ μ hM (by rw [h4, abv_100]; exact hM)
  refine ⟨γ, fun b => ?_, fun b => ?_, fun x => hγ (.inr (.inr x))⟩
  · exact (hγ (.inl b)).trans
      (congrArg (fun f => μ ^ 3 * f τ) (slash_eq_residue_action 3 lift_compatibility_of_intertwining hg3 (semilinear_degree_transfer t b) γ))
  · exact (hγ (.inr (.inl b))).trans
      (congrArg (fun f => μ ^ 5 * f τ) (slash_eq_residue_action 5 polynomial_bound_of_joint_filtration h_loc_5091 (semilinear_degree_transfer t b) γ))

lemma weight_five_modular_form_relation (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0)
    (lift_compatibility_of_intertwining : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * lift_compatibility_of_intertwining a τ = finite_number_field_estimate_1 3 a τ)
    (polynomial_bound_of_joint_filtration : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (h_loc_5091 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * polynomial_bound_of_joint_filtration a τ = finite_number_field_estimate_1 5 a τ) (a : Fin 2 → ZMod p)
    (hz : scaled_period_vector τ μ a ∉ (submodule_fg_of_finite_dimensional_containment.period_subgroup τ μ hμ).lattice)
    (hd : (submodule_fg_of_finite_dimensional_containment.period_subgroup τ μ hμ).derivWeierstrassP (scaled_period_vector τ μ a) ≠ 0) :
    (submodule_fg_of_finite_dimensional_containment.period_subgroup τ μ hμ).weierstrassP (scaled_period_vector τ μ a) * (μ ^ 3 * lift_compatibility_of_intertwining (-a) τ) =
      -(p : ℂ) ^ 2 * (μ ^ 5 * polynomial_bound_of_joint_filtration (-a) τ) ∧ μ ^ 3 * lift_compatibility_of_intertwining (-a) τ ≠ 0 := by
  set L := submodule_fg_of_finite_dimensional_containment.period_subgroup τ μ hμ
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : ∀ (k : ℕ) (g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k),
      (∀ a τ, (2 * Real.pi * Complex.I) ^ k * g a τ = finite_number_field_estimate_1 k a τ) →
      L.sumInvPow (scaled_period_vector τ μ a) k = (μ * p * Complex.I) ^ k * g (-a) τ := by
    intro k g hg
    rw [scaled_period_vector, submodule_fg_of_finite_dimensional_containment.torsion_sum_eq_scaled_residue_series]
    change (μ * p / (2 * Real.pi)) ^ k * finite_number_field_estimate_1 k (-a) τ = _
    rw [← hg, ← mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have hrel := submodule_fg_of_finite_dimensional_containment.weierstrass_p_mul_sum_inv_cube L _ hz hd
  have root_relations : L.sumInvPow (scaled_period_vector τ μ a) 3 ≠ 0 := by
    intro h0
    apply hd
    rw [submodule_fg_of_finite_dimensional_containment.deriv_weierstrass_eq_inverse_cube_sum, h0, mul_zero]
  have imaginary_unit_cube : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have h_integrable_11 : Complex.I ^ 5 = Complex.I := by
    rw [show (5 : ℕ) = 2 + 2 + 1 from rfl, pow_succ, pow_add, Complex.I_sq]
    ring
  rw [hS 3 lift_compatibility_of_intertwining hg3, hS 5 polynomial_bound_of_joint_filtration h_loc_5091] at hrel
  rw [hS 3 lift_compatibility_of_intertwining hg3] at root_relations
  simp only [mul_pow, imaginary_unit_cube, h_integrable_11] at hrel root_relations
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (pow_ne_zero 3 hp))
    linear_combination hrel
  · intro h0
    apply root_relations
    linear_combination (-(p : ℂ) ^ 3 * Complex.I) * h0

lemma map_point_ne_zero {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    {W : WeierstrassCurve F} (f : K →ₐ[F] K') (P : (W.baseChange K).toAffine.Point) (hP : P ≠ 0) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

lemma eq_or_eq_neg_of_x_eq_2 {K : Type*} [Field K] {W : WeierstrassCurve K} (P Q : W.toAffine.Point)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hxy =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' hxy' =>
      have hx : x = x' := h
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · left
        subst hy
        rfl
      · right
        rw [WeierstrassCurve.Affine.Point.neg_some]
        subst hy
        rfl

end Corollaries_1.dedekind_weierstrass_condition_14

namespace Corollaries_1

open dedekind_weierstrass_condition_14 dedekind_weierstrass_condition_14.Torsion_1 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

theorem dedekind_weierstrass_condition_holds_2 : dedekind_weierstrass_condition_14 := by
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
  set L := submodule_fg_of_finite_dimensional_containment.period_subgroup τ μ hμ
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
  refine ⟨e, f, ζ, he, fun x => by rw [h_loc_22119, h_loc_20848], h_arg_4127, fun σ => ?_⟩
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
