module
public import P.PolynomialCutoff_M19553
public import P.SiegelTransformActionLaws_M48005

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private def weighted_affine_operator (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ)
    (k : ℕ) : ((Fin g → ℂ) → ℂ) →ₗ[ℂ] ((Fin g → ℂ) → ℂ) where
  toFun f z := exp (k * q z) * f (A *ᵥ z + ε)
  map_add' f h := by
    funext z
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma weighted_transform_mul_1 (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ)
    (q : (Fin g → ℂ) → ℂ) (a b : ℕ) (f h : (Fin g → ℂ) → ℂ) :
    weighted_affine_operator A ε q (a + b) (f * h) = weighted_affine_operator A ε q a f * weighted_affine_operator A ε q b h := by
  funext z
  simp only [weighted_affine_operator, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Nat.cast_add, add_mul,
    Complex.exp_add]
  ring

private lemma weighted_transform_inverse (A : Matrix (Fin g) (Fin g) ℂ) (hA : IsUnit A.det)
    (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ) (k : ℕ) (F : (Fin g → ℂ) → ℂ) :
    weighted_affine_operator A ε q k
      (fun w => exp (-(k * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))) = F := by
  funext z
  have hz : A⁻¹ *ᵥ (A *ᵥ z + ε - ε) = z := by
    rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  simp only [weighted_affine_operator, LinearMap.coe_mk, AddHom.coe_mk, hz, ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem real_coordinate_polynomial_identity : RealPolynomialCoordinates.polynomial_estimate_condition_1 := by
  intro c₀ L h_arg_4449 h_loc_9872 h_loc_15176 h_arg_12723 g
  obtain ⟨hc, h_loc_10644⟩ := h_loc_9872 g
  have hN := h_loc_15176 g _ hc
  beta_reduce
  generalize L g (c₀ g) = N₀ at hN ⊢
  generalize c₀ g = c at hc h_loc_10644 hN
  intro a b ha hb τ hτ F hF
  have ha0 : 0 < a := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right ha)
  have analytic_polynomial_condition_of_special_linear : 0 < b := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hb)
  obtain ⟨γ, hγ, h_arg_13933⟩ := h_loc_10644 τ hτ
  have h_loc_7053 : Siegel_1 (siegel_transform γ τ) := (h_arg_4449 g γ hγ τ hτ).2.1
  obtain ⟨A, ε, q, hA, hT⟩ := h_arg_12723 g γ hγ τ hτ
  set T := weighted_affine_operator A ε q
  set F' : (Fin g → ℂ) → ℂ :=
    fun w => exp (-(((a + b : ℕ) : ℂ) * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))
  have h_loc_23648 : T (a + b) F' = F := weighted_transform_inverse A hA ε q (a + b) F
  have hF' : theta_transformation_law_2 (a + b) (siegel_transform γ τ) F' := by
    refine (hT (a + b) (Nat.add_pos_left ha0 b) F').2 ?_
    have : (fun z => exp (((a + b : ℕ) : ℂ) * q z) * F' (A *ᵥ z + ε)) = T (a + b) F' := rfl
    rw [this, h_loc_23648]
    exact hF
  have hmem : F' ∈ intermediate_field_span a b (siegel_transform γ τ) :=
    hN a b (le_of_max_le_left ha) (le_of_max_le_left hb) _ h_loc_7053 h_arg_13933 F' hF'
  have hle : intermediate_field_span a b (siegel_transform γ τ) ≤
      (intermediate_field_span a b τ).comap (T (a + b)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, h, hf, hh, rfl⟩
    refine Submodule.subset_span ⟨T a f, T b h, (hT a ha0 f).1 hf, (hT b analytic_polynomial_condition_of_special_linear h).1 hh, ?_⟩
    exact weighted_transform_mul_1 A ε q a b f h
  have := hle hmem
  rwa [Submodule.mem_comap, h_loc_23648] at this

end w_arith.AbelianHeights_1
