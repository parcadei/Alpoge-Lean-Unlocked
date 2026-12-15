module
public import P.WeierstrassDegreeBound_M35681
public import P.ExistsPrimeNotMemSq_M95993

@[expose] public section

namespace Corollaries_1

open NumberField Matrix
open scoped MatrixGroups Classical

namespace weierstrass_arithmetic_of_reduction

section Torsion

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]

theorem galois_action_trans (σ σ' : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_representation_space W) :
    galois_action_on_points W (σ.trans σ') P = galois_action_on_points W σ' (galois_action_on_points W σ P) := by
  simp only [galois_action_on_points]
  rw [WeierstrassCurve.Affine.Point.map_map]
  rfl

theorem projective_matrix_descent {e₁ : (Fin 2 → ZMod p) →+ weierstrass_representation_space W} (h₁ : torsion_basis_condition_1 W p e₁)
    (e₂ : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) :
    ∃ C : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ a, e₂ a = e₁ (C *ᵥ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = e₂ a := by
    intro a
    apply h₁.2
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, this, map_zero]
  choose f hf using hmem
  let φ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := f
      map_zero' := h₁.1 (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => h₁.1 (by rw [hf, map_add, map_add, hf, hf]) }
  refine ⟨LinearMap.toMatrix' (φ.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hf a).symm

theorem scaled_vec_mul_eq_transpose_mul_vec (t : ZMod p) (a : Fin 2 → ZMod p) (G : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ![a 0, t * a 1] ᵥ* G = (Gᵀ * diagonal ![1, t]) *ᵥ a := by
  rw [← mulVec_mulVec, mulVec_transpose]
  congr 1
  ext i
  fin_cases i <;> simp [mulVec_diagonal]

theorem exists_torsion_bound_parameters (q : ℕ) (hq : q.Prime) (h_le_6587 : 20 ≤ q) : ∃ n s k, torsion_bound_condition_1 q n s k := by
  have h2 : q % 2 = 1 := by
    by_contra h
    have := hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : q % 3 ≠ 0 := by
    intro h
    have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold torsion_bound_condition_1
  have h_loc_9582 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with h_loc_24669 | h_loc_24669 <;> rcases h_loc_9582 with h_loc_9582 | h_loc_9582 | h_loc_9582 | h_loc_9582
  · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

end Torsion

end weierstrass_arithmetic_of_reduction

open weierstrass_arithmetic_of_reduction NumberFieldIntegers_2 in
theorem weierstrass_number_field_condition_holds : weierstrass_arithmetic_of_reduction := by
  intro h_loc_22745 h_arg_3568 h_arg_8610 hMod F _ _ W p hΔ hp h_le_7115 hd contains_special_linear_2
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, s, k, h_loc_3528⟩ := exists_torsion_bound_parameters p hp h_le_7115
  obtain ⟨κ, hκ⟩ := h_arg_3568 n h_loc_3528.1
  obtain ⟨ρ, hρ⟩ := h_arg_8610 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, orbit_height, -⟩ := hMod _ _ hc
  obtain ⟨eg, f₀, ζ, hbg, -, hζ, hact⟩ := h_loc_22745 F W p n s k κ ρ ι τ μ hΔ (by omega) h_loc_3528 hκ hρ orbit_height
  have hprim : IsPrimitiveRoot ζ p := by
    refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
    rw [hζ, ← Int.cast_one, ZMod.stdAddChar_coe, Int.cast_one, mul_one]
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨e, he, exists_bounded_automorphy_factor_1⟩ := contains_special_linear_2
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨C, hC⟩ := projective_matrix_descent hbg e
  obtain ⟨D, hD⟩ := projective_matrix_descent he eg
  have hCD : C * D = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    apply hbg.1
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, one_mulVec, ← mulVec_mulVec, ← hC, ← hD]
  have h_loc_5432 : C.det * D.det = 1 := by rw [← det_mul, hCD, det_one]
  set u : ZMod p := (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det with hu
  have hunit : IsUnit u := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have hcop : u.val.Coprime p := by
    have := ZMod.val_coe_unit_coprime hunit.unit
    rwa [IsUnit.unit_spec] at this
  obtain ⟨σ₀, h_ne_zero_819⟩ := exists_cyclotomic_automorphism p hp hd hprim hcop
  obtain ⟨t, g₀, h_loc_19577, hg₀, -⟩ := hact σ₀
  have ht : t = u := by
    rw [h_ne_zero_819] at h_loc_19577
    exact ZMod.val_injective p (hprim.pow_inj (ZMod.val_lt u) (ZMod.val_lt t) h_loc_19577).symm
  set N := D * (((g₀.1)ᵀ * diagonal ![1, t]) * C) with h_loc_22791
  have hN : ∀ v, galois_action_on_points W σ₀ (e v) = e (N *ᵥ v) := by
    intro v
    rw [hC, hg₀, scaled_vec_mul_eq_transpose_mul_vec, hD, h_loc_22791]
    simp only [mulVec_mulVec]
  have h_loc_21998 : N.det = u := by
    rw [h_loc_22791, det_mul, det_mul, det_mul, det_transpose, g₀.2, det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [ht]
    linear_combination u * h_loc_5432
  have h_loc_22072 : IsUnit N.det := h_loc_21998 ▸ hunit
  let h : SL(2, ZMod p) := ⟨N⁻¹ * g, by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', h_loc_21998, ← hu]
    exact inv_mul_cancel₀ hunit.ne_zero⟩
  obtain ⟨σ₁, h_loc_6297⟩ := exists_bounded_automorphy_factor_1 h
  refine ⟨σ₁.trans σ₀, fun v => ?_⟩
  rw [galois_action_trans, h_loc_6297, hN, mulVec_mulVec]
  congr 2
  exact mul_nonsing_inv_cancel_left _ _ h_loc_22072

end Corollaries_1
