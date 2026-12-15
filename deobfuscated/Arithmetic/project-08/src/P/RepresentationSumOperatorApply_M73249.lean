module
public import P.RepresentationSumOperator_M78556
public import P.WeightOfColumnSums_M78755

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 UpperHalfPlane Matrix CongruenceSubgroup Function Filter
open scoped MatrixGroups ModularForm Manifold

private theorem representation_sum_operator_apply {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    representation_sum_operator ρ S φ x = ∑ g ∈ S, tensor_action_1 ρ g φ x := by
  simp [representation_sum_operator, Finset.sum_apply]

open weierstrass_good_reduction in
theorem dedekind_weierstrass_bound_2 : weierstrass_log_height_condition := by
  intro h_le_1485 h_arg_3889 p n s k _ κ ρ S x h_le_7115 hT hS hW
  obtain ⟨h_loc_6759, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := h_le_1485 p n s k κ ρ h_le_7115 hT hS hW
  choose f hf _ _ _ using h_arg_3889 p n s k κ ρ h_le_7115 hT hS hW
  choose a b hab _ using parabolic_lie_automorphism_exp_of_nilpotent_ad
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) → (Fin 3 → ZMod p) → ℂ, ∀ γ z, c γ z =
      ∑ h ∈ S,
        ∏ i, ρ (h * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (z i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin 3 → ZMod p) → ℍ → ℂ, ∀ z τ,
      B z τ = period_coordinate_value κ τ z / Periodic.qParam (24 * p) τ ^ n := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℍ → ℂ, ∀ τ,
      g₀ τ = (p : ℂ) ^ 144 * representation_sum_operator ρ S (period_coordinate_value κ τ) x ^ 24 := ⟨_, fun _ => rfl⟩
  have hη : ∀ τ : ℍ, ModularForm.eta τ ≠ 0 := fun τ => ModularForm.eta_ne_zero τ.2
  have h_loc_1025 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) τ =
      (p : ℂ) ^ 144 * (∑ z, c γ z * period_coordinate_value κ τ z) ^ 24 := by
    intro γ τ
    rw [ModularForm.SL_slash_apply, hg₀]
    have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
    have weierstrass_root_parameters : torsion_coordinate_value κ s (γ • τ) = fun y => tensor_action_1 ρ
        (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
        (fun y => period_coordinate_value κ τ y * ModularForm.eta τ ^ s) y * denom γ τ ^ k := by
      funext y
      have h := h_loc_6759 γ τ y
      rw [ModularForm.SL_slash_apply] at h
      rw [show (fun y => period_coordinate_value κ τ y * ModularForm.eta τ ^ s) = torsion_coordinate_value κ s τ from rfl, ← h,
        _root_.zpow_neg, zpow_natCast]
      field_simp
    have hC : representation_sum_operator ρ S (period_coordinate_value κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
        (∑ z, c γ z * period_coordinate_value κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k := by
      have L : representation_sum_operator ρ S (period_coordinate_value κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
          representation_sum_operator ρ S (torsion_coordinate_value κ s (γ • τ)) x := by
        rw [representation_sum_operator_apply, representation_sum_operator_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => (tensor_action_mul_right ρ h _ _ x).symm
      rw [L, weierstrass_root_parameters, representation_sum_operator_apply]
      simp_rw [tensor_action_mul_right, tensor_action_mul_2]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      simp only [tensor_action_1, hc, Finset.sum_mul]
      exact Finset.sum_comm
    have hΔ := eta_pow_transform γ τ
    have hw := weight_of_column_sums hT
    have key : representation_sum_operator ρ S (period_coordinate_value κ (γ • τ)) x ^ 24 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) =
        (∑ z, c γ z * period_coordinate_value κ τ z) ^ 24 * denom γ τ ^ 36 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) := by
      calc representation_sum_operator ρ S (period_coordinate_value κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s))
          = representation_sum_operator ρ S (period_coordinate_value κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ 12 * ModularForm.eta τ ^ 24) ^ s := by ring
        _ = representation_sum_operator ρ S (period_coordinate_value κ (γ • τ)) x ^ 24 * (ModularForm.eta ↑(γ • τ) ^ 24) ^ s := by
          rw [hΔ]
        _ = (representation_sum_operator ρ S (period_coordinate_value κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s) ^ 24 := by ring
        _ = ((∑ z, c γ z * period_coordinate_value κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k) ^ 24 := by
          rw [hC]
        _ = (∑ z, c γ z * period_coordinate_value κ τ z) ^ 24 * ModularForm.eta τ ^ (24 * s) *
            denom γ τ ^ (24 * k) := by ring
        _ = _ := by rw [hw]; ring
    have h_loc_19667 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (hη τ))) key
    rw [h_loc_19667, _root_.zpow_neg, zpow_natCast]
    field_simp
  have h_loc_17786 : ∀ τ, representation_sum_operator ρ S (period_coordinate_value κ τ) x = ∑ z, c 1 z * period_coordinate_value κ τ z := by
    intro τ
    rw [representation_sum_operator_apply]
    simp only [hc, map_one, mul_one, tensor_action_1, Finset.sum_mul]
    exact Finset.sum_comm
  have h_loc_21144 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (p : ℂ) ^ 144 * (∑ z, c γ z * period_coordinate_value κ τ z) ^ 24 =
      Periodic.qParam p τ ^ n * (∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ) ^ 24 := by
    intro γ τ
    have hq : Periodic.qParam (24 * p) τ ≠ 0 := Periodic.qParam_ne_zero _
    have h2 : ∑ z, c γ z * period_coordinate_value κ τ z =
        Periodic.qParam (24 * p) τ ^ n * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hB]
      field_simp
    have h3 : ∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ = (p : ℂ) ^ 6 * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h2, h3, ← q_param_pow_twenty_four]
    ring
  have h_loc_24996 : ∀ γ : SL(2, ℤ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) =
      (fun τ : ℍ => Periodic.qParam p τ ^ n) * (∑ z, ((p : ℂ) ^ 6 * c γ z) • B z) ^ 24 := by
    intro γ
    funext τ
    rw [h_loc_1025, h_loc_21144]
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcR : ∀ γ z, (p : ℂ) ^ 6 * c γ z ∈ prime_complex_subring p := by
    intro γ z
    rw [hc, Finset.mul_sum]
    refine Subring.sum_mem _ fun h _ => ?_
    rw [show (p : ℂ) ^ 6 = ∏ _i : Fin 3, (p : ℂ) ^ 2 by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul],
      ← Finset.prod_mul_distrib]
    exact Subring.prod_mem _ fun i _ => hW.2.1 _ _ _
  have h_diff_53 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Periodic.qParam p τ ^ n) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (((Periodic.differentiable_qParam (h := (p : ℝ))).pow n).differentiableOn).congr
      fun w hw => by
      simp [ofComplex_apply_of_im_pos hw]
  have h_diff_59 : ∀ z, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (B z) := by
    intro z
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h1 := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo (f z))
    have h2 : DifferentiableOn ℂ (fun w => ModularForm.eta w ^ s * Periodic.qParam (24 * p) w ^ n)
        {w : ℂ | 0 < w.im} := fun w hw =>
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow s).mul
        ((Periodic.differentiable_qParam w).pow n)).differentiableWithinAt
    refine (h1.div h2 fun w hw => mul_ne_zero (pow_ne_zero _ (ModularForm.eta_ne_zero hw))
      (pow_ne_zero _ (Periodic.qParam_ne_zero _))).congr fun w hw => ?_
    have e1 := ModularForm.eta_ne_zero hw
    have e2 : Periodic.qParam (24 * p) w ≠ 0 := Periodic.qParam_ne_zero _
    simp only [Pi.div_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw, hB, hf, torsion_coordinate_value]
    field_simp
  have hint : ∀ γ : SL(2, ℤ), upper_half_plane_function_condition_at_prime p (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) := by
    intro γ
    rw [h_loc_24996 γ]
    have hq : upper_half_plane_function_condition_at_prime p (fun τ : ℍ => Periodic.qParam p τ ^ n) :=
      analytic_of_q_series (fun m => if m = n then 1 else 0)
        (fun m => by split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]) h_diff_53 fun τ => by
          convert hasSum_ite_eq n (Periodic.qParam p τ ^ n) using 1
          funext m
          split_ifs with h <;> simp [h]
    have hBint : ∀ z, upper_half_plane_function_condition_at_prime p (B z) := fun z =>
      analytic_of_q_series (fun m => (b z m : ℂ)) (fun m => intCast_mem _ _) (h_diff_59 z)
        fun τ => by rw [hB]; exact (hab z τ).2
    exact hq.mul ((prime_analytic_condition_sum _ _ fun z _ => (hBint z).smul (hcR γ z)).pow 23)
  have h_le_3771 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₀ := by
    have e : g₀ = (fun τ : ℍ => Periodic.qParam p τ ^ n) *
        (∑ z, ((p : ℂ) ^ 6 * c 1 z) • B z) ^ 24 := by
      rw [← h_loc_24996 1]
      funext τ
      rw [h_loc_1025, hg₀, h_loc_17786]
    rw [e]
    exact mdifferentiable_mul h_diff_53 (mdifferentiable_pow (mdifferentiable_sum_smul _ _ _ h_diff_59) 24)
  refine ⟨{ toFun := g₀
            slash_action_eq' := ?_
            holo' := h_le_3771
            bdd_at_cusps' := fun hc' => ?_ }, hg₀, fun γ i => (hint γ).2.2 i⟩
  · intro A hA
    obtain ⟨γ, hγ, rfl⟩ := hA
    have hγ' : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 := Gamma_mem'.mp hγ
    funext τ
    have e := h_loc_1025 γ τ
    rw [ModularForm.SL_slash] at e
    refine e.trans ?_
    rw [hg₀, h_loc_17786]
    simp only [hc, hγ', map_one]
  · rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc'
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
    exact fun γ _ => (hint γ).2.1

end w_arith.Variants_1.is_surjective_mod_prime
