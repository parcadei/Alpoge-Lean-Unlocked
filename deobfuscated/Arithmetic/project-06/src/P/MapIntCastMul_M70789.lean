module
public import P.PrimePowerFiberScaling_M78551
public import P.ExistsIntegralPairExpansion_M30465
public import P.LatticeAddOrSubOfWpEq_M02546
public import P.ModularTorsionValueSmul_M53456
public import P.UpperHalfPlaneValueNeZero_M43155
public import P.TorsionCoordinateFourierExpansion_M29212

@[expose] public section

namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private abbrev prime_polynomial_index (p : ℕ) : Type :=
  {x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) // x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2}

private instance (p : ℕ) [Fact (1 < p)] : Fintype (prime_polynomial_index p) := Subtype.fintype _

private instance (p : ℕ) : DecidableEq (prime_polynomial_index p) := Subtype.instDecidableEq

private lemma map_int_cast_mul (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma special_linear_one_map_cast (p : ℕ) : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma mul_vec_mod_injective (p : ℕ) (g : SL(2, ℤ)) :
    Function.Injective ((g.1.map ((↑) : ℤ → ZMod p)).mulVec) := by
  intro u w h
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_int_cast_mul, inv_mul_cancel, special_linear_one_map_cast,
    Matrix.one_mulVec, Matrix.one_mulVec] at h'

private def modular_index_action (p : ℕ) (g : SL(2, ℤ)) (x : prime_polynomial_index p) : prime_polynomial_index p :=
  ⟨((g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.2), by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
    have hi := mul_vec_mod_injective p g
    refine ⟨fun h => h₁ (hi (h.trans (Matrix.mulVec_zero _).symm)),
      fun h => h₂ (hi (h.trans (Matrix.mulVec_zero _).symm)), fun h => h₃ (hi h),
      fun h => h₄ (hi (by rw [Matrix.mulVec_neg]; exact h))⟩⟩

private instance modular_pair_action (p : ℕ) : MulAction SL(2, ℤ) (prime_polynomial_index p) where
  smul := modular_index_action p
  one_smul x := by
    change modular_index_action p 1 x = x
    apply Subtype.ext
    simp only [modular_index_action, special_linear_one_map_cast, Matrix.one_mulVec]
  mul_smul g h x := by
    change modular_index_action p (g * h) x = modular_index_action p g (modular_index_action p h x)
    apply Subtype.ext
    simp only [modular_index_action, map_int_cast_mul, Matrix.mulVec_mulVec]

private lemma smul_residue_pair_index (p : ℕ) (g : SL(2, ℤ)) (x : prime_polynomial_index p) :
    (g • x).1 = ((g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.1,
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.2) := rfl

private lemma residue_pair_value_smul (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    residue_pair_modular_value p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b)
      (g • τ) = residue_pair_modular_value p a b τ := by
  have hΔ := (upper_half_plane_transformation g τ).2.2
  have hF : automorphy_factor g τ ≠ 0 := by
    intro h
    have := upper_half_plane_value_ne_zero_1 (g • τ)
    rw [hΔ, h] at this
    simp at this
  have hD := upper_half_plane_value_ne_zero_1 τ
  simp only [residue_pair_modular_value, modular_torsion_value_smul, hΔ]
  field_simp

private lemma theta_normalization_criterion (p : ℕ) [Fact (1 < p)] (x : prime_polynomial_index p) (τ : ℍ) :
    (p : ℂ) ^ 24 * residue_pair_modular_value p x.1.1 x.1.2 τ ≠ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prime_power_fiber_scaling_of_one_lt p).ne_zero
  refine mul_ne_zero (pow_ne_zero _ hp) (div_ne_zero (pow_ne_zero _ ?_)
    (pow_ne_zero _ (upper_half_plane_value_ne_zero_1 τ)))
  exact sub_ne_zero.2 (torsion_value_ne_of_ne_sign p _ _ h₁ h₂ h₃ h₄ τ)

private lemma eval_eq_constant_of_no_roots (P : Polynomial ℂ) (h : ∀ z, P.eval z ≠ 0) (z : ℂ) :
    P.eval z = P.coeff 0 := by
  have hd : P.degree ≤ 0 := by
    by_contra hd
    obtain ⟨w, hw⟩ := Complex.exists_root (lt_of_not_ge hd)
    exact h w hw
  rw [Polynomial.eq_C_of_degree_le_zero hd]
  simp

private lemma orbit_polynomial_product_identity {ι : Type} [Fintype ι] (A : Subring ℂ)
    (f : ι → ℍ → ℂ) (E : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
      MvPolynomial.C (f (e a) τ)) = MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (modular_discriminant τ)) H)
    (blo_104 : ∀ z : ℂ, ∃ τ : ℍ, modular_discriminant τ = z) (eva_108 : ∀ y τ, f y τ ≠ 0) (y : ι) :
    ∃ c : ℂ, ∀ τ, ∏ e ∈ E, f (e y) τ = c := by
  classical
  let v : Option ι → ℂ := fun i => if i = some y then 1 else 0
  let P : Polynomial ℂ := MvPolynomial.eval₂ (Polynomial.mapRingHom A.subtype)
    (fun i => Polynomial.C (v i)) H
  have hP : ∀ τ, ∏ e ∈ E, -f (e y) τ = P.eval (modular_discriminant τ) := by
    intro τ
    have h := congrArg (MvPolynomial.eval v) (hH τ)
    rw [map_prod, MvPolynomial.eval_map] at h
    have hL : ∀ e : Equiv.Perm ι, MvPolynomial.eval v (MvPolynomial.X none -
        ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) = -f (e y) τ := by
      intro e
      simp [v, Finset.sum_ite_eq']
    rw [Finset.prod_congr rfl (fun e _ => hL e)] at h
    rw [h, Polynomial.eval, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext q <;> simp
    · ext i
      simp
  have h_ne_107 : ∀ z, P.eval z ≠ 0 := by
    intro z
    obtain ⟨τ, rfl⟩ := blo_104 z
    rw [← hP τ, Finset.prod_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.2 fun e _ => eva_108 (e y) τ)
  refine ⟨(-1) ^ E.card * P.coeff 0, fun τ => ?_⟩
  rw [← eval_eq_constant_of_no_roots P h_ne_107 (modular_discriminant τ), ← hP τ, Finset.prod_neg, ← mul_assoc, ← mul_pow]
  simp

private lemma prod_pow_card_eq_prod_constants {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (E : Finset (Equiv.Perm ι))
    (c : ι → ℂ) (hc : ∀ y τ, ∏ e ∈ E, f (e y) τ = c y) (τ : ℍ) :
    (∏ y, f y τ) ^ E.card = ∏ y, c y := by
  rw [← Finset.prod_const, ← Finset.prod_congr rfl (fun e _ => Equiv.prod_comp e (f · τ)),
    Finset.prod_comm]
  exact Finset.prod_congr rfl fun y _ => hc y τ

private lemma one_mem_action_permutations {ι : Type} [MulAction SL(2, ℤ) ι] {F : Fintype (Equiv.Perm ι)}
    {D : DecidablePred fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a} :
    (1 : Equiv.Perm ι) ∈
      @Finset.filter _ (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a) D
        (@Finset.univ _ F) :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩

theorem residue_pair_expansion (hS : valuation_condition) (blo_104 : modular_discriminant_surj_and_orbit_fibers) (p : ℕ) [Fact (1 < p)]
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k : ℕ) (c : ℂ),
      (a, b) ∈ s ∧ 0 < k ∧ (∀ x ∈ s, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2) ∧
      ∀ τ, (∏ x ∈ s, (p : ℂ) ^ 24 * residue_pair_modular_value p x.1 x.2 τ) ^ k = c := by
  have hp : 0 < p := (prime_power_fiber_scaling_of_one_lt p).pos
  let f : prime_polynomial_index p → ℍ → ℂ := fun x τ => (p : ℂ) ^ 24 * residue_pair_modular_value p x.1.1 x.1.2 τ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x : prime_polynomial_index p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ prime_complex_subring p) ∧
      has_fourier_expansion_2 p (2 * p) (f x) β := by
    intro x
    obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
    obtain ⟨β, -, -, -, hβ, h_loc_20671, -⟩ := exists_integral_pair_expansion p x.1.1 x.1.2 h₁ h₂ h₃ h₄
    exact ⟨fun n => PowerSeries.coeff n β, hβ, h_loc_20671.mdifferentiable_apply hp, h_loc_20671⟩
  have h_loc_11455 : ∀ (g : SL(2, ℤ)) x τ, f (g • x) (g • τ) = f x τ := fun g x τ => by
    simp only [f, smul_residue_pair_index, residue_pair_value_smul]
  obtain ⟨H, hH⟩ := hS (prime_complex_subring p) (prime_polynomial_index p) p (2 * p) f hp parabolic_lie_automorphism_exp_of_nilpotent_ad h_loc_11455
  choose c hc using orbit_polynomial_product_identity _ f _ H hH blo_104.1 (fun y τ => theta_normalization_criterion p y τ)
  obtain ⟨k, h_cont_126, hk⟩ : ∃ k, (∀ τ, (∏ y, f y τ) ^ k = ∏ y, c y) ∧ 0 < k :=
    ⟨_, prod_pow_card_eq_prod_constants f _ c hc, Finset.card_pos.2 ⟨1, one_mem_action_permutations (ι := prime_polynomial_index p)⟩⟩
  refine ⟨(Finset.univ : Finset (prime_polynomial_index p)).map (Function.Embedding.subtype _), k, ∏ y, c y,
    Finset.mem_map.2 ⟨⟨(a, b), ha, hb, hab, hab'⟩, Finset.mem_univ _, rfl⟩, hk, ?_, fun τ => ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact y.2
  · rw [Finset.prod_map]
    exact h_cont_126 τ

end Corollaries_1.IterateUpperBound
