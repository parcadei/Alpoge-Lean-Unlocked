module
public import P.WeierstrassLevelStructure_M66912
public import P.ModularTorsionCoordinate_M25666
public import P.NumberFieldCondition_M73365
import P.ExistsFiniteTorsionPairWitness_M75733
import P.ExistsIntegralPairExpansion_M98548
import P.ModularTorsionValueSmul_M34984
import P.UpperHalfPlaneValueNeZero_M43155
import P.PlaneInterpolationBound_M76427
import P.ValuationConditionOfDedekind_M17096
import P.ModularValuationConditionHolds_M09011

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix
open scoped MatrixGroups Manifold

section Helpers

private lemma map_sl_mul (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

@[instance_reducible]
private noncomputable def modular_pair_action (p : ℕ) :
    MulAction SL(2, ℤ) ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) where
  smul g x := ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1, (g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2)
  one_smul x := by
    show (((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1,
      ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) = x
    simp
  mul_smul g h x := by
    show (((g * h).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1, ((g * h).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) =
      ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ((h.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1),
        (g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ((h.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2))
    rw [map_sl_mul, mulVec_mulVec, mulVec_mulVec]

private lemma mul_vec_mod_injective (p : ℕ) (g : SL(2, ℤ)) :
    Function.Injective ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ·) := by
  intro u w h
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simp only at h'
  rwa [mulVec_mulVec, mulVec_mulVec, ← map_sl_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec,
    one_mulVec] at h'

private lemma residue_pair_modular_value_invariant (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    residue_pair_modular_value p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ a) ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ b)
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

private lemma is_integral_scaled_residue_pair_value (hS : valuation_condition) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) {τ : ℍ}
    (hτ : modular_discriminant τ ∈ prime_complex_subring p) :
    IsIntegral (prime_complex_subring p) ((p : ℂ) ^ 24 * residue_pair_modular_value p a b τ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ := modular_pair_action p
  set R := prime_complex_subring p with hR
  let good : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → Prop :=
    fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => if good x then (p : ℂ) ^ 24 * residue_pair_modular_value p x.1 x.2 σ else 0
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ R) ∧ fourier_expansion_condition p (2 * p) (f x) β := by
    intro x
    by_cases hx : good x
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
      obtain ⟨β, -, -, -, hβ, h_loc_20671, -⟩ := exists_integral_pair_expansion p x.1 x.2 h₁ h₂ h₃ h₄
      have e : f x = fun σ => (p : ℂ) ^ 24 * residue_pair_modular_value p x.1 x.2 σ :=
        funext fun σ => ite_eq_left (⟨h₁, h₂, h₃, h₄⟩)
      rw [e]
      exact ⟨fun n => PowerSeries.coeff n β, hβ, h_loc_20671.mdifferentiable_apply hp, h_loc_20671⟩
    · have e : f x = fun _ => 0 := funext fun σ => ite_eq_right (hx)
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
  have hlo_168 : ∀ (g : SL(2, ℤ)) x, good (g • x) ↔ good x := by
    intro g x
    set G := g.1.map ((↑) : ℤ → ZMod p) with hG
    have hi : Function.Injective (G *ᵥ ·) := mul_vec_mod_injective p g
    have h0 : ∀ u, G *ᵥ u = 0 ↔ u = 0 := fun u =>
      ⟨fun h => hi (h.trans (mulVec_zero _).symm), fun h => by rw [h, mulVec_zero]⟩
    have h1 : ∀ u u', G *ᵥ u = G *ᵥ u' ↔ u = u' := fun u u' => hi.eq_iff
    have h2 : ∀ u u', G *ᵥ u = -(G *ᵥ u') ↔ u = -u' := fun u u' => by
      rw [← mulVec_neg]
      exact hi.eq_iff
    change good (G *ᵥ x.1, G *ᵥ x.2) ↔ _
    simp only [good, ne_eq, h0, h1, h2]
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    by_cases hx : good x
    · simp only [f]
      rw [ite_eq_left (((hlo_168 g x).2 hx)), ite_eq_left (hx)]
      change (p : ℂ) ^ 24 * residue_pair_modular_value p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1)
        ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) (g • σ) = _
      rw [residue_pair_modular_value_invariant]
    · simp only [f]
      rw [ite_eq_right ((mt (hlo_168 g x).1 hx)), ite_eq_right (hx)]
  obtain ⟨H, hH⟩ := hS R ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) p (2 * p) f hp parabolic_lie_automorphism_exp_of_nilpotent_ad hinv
  set x₀ : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) := (a, b) with hx₀
  let ψ : Polynomial R →+* R := Polynomial.eval₂RingHom (RingHom.id R) ⟨modular_discriminant τ, hτ⟩
  have hψ : R.subtype.comp ψ = Polynomial.eval₂RingHom R.subtype (modular_discriminant τ) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  let directional_data_of_sequence : Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) → Polynomial R :=
    fun o => o.elim Polynomial.X fun y => if y = x₀ then 1 else 0
  let scaled_degree_difference_correction : Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun y => if y = x₀ then 1 else 0
  let Q : Polynomial R := MvPolynomial.eval₂Hom Polynomial.C directional_data_of_sequence (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) R,
      (MvPolynomial.eval₂Hom Polynomial.C directional_data_of_sequence Hc).map R.subtype =
        MvPolynomial.eval₂Hom Polynomial.C scaled_degree_difference_correction (MvPolynomial.map R.subtype Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [directional_data_of_sequence, scaled_degree_difference_correction]
      | some y => by_cases h : y = x₀ <;> simp [directional_data_of_sequence, scaled_degree_difference_correction, h]
  have hfac : ∀ e : Equiv.Perm ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)),
      MvPolynomial.eval₂Hom Polynomial.C scaled_degree_difference_correction (MvPolynomial.X none -
        ∑ y, MvPolynomial.X (some y) * MvPolynomial.C (f (e y) τ)) =
        Polynomial.X - Polynomial.C (f (e x₀) τ) := by
    intro e
    simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, scaled_degree_difference_correction,
      Option.elim, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hQ := key (MvPolynomial.map ψ H)
  rw [MvPolynomial.map_map, hψ, ← hH τ, map_prod] at hQ
  simp only [hfac] at hQ
  have h_monic_17 : (Q.map R.subtype).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have h_monic_31 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective h_monic_17
  have scaled_root_bound : (Q.map R.subtype).eval (f x₀ τ) = 0 := by
    rw [hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, fun y => one_smul _ y⟩
  have hfx : f x₀ τ = (p : ℂ) ^ 24 * residue_pair_modular_value p a b τ :=
    ite_eq_left (⟨ha, hb, hab, hab'⟩)
  refine ⟨Q, h_monic_31, ?_⟩
  rw [← hfx, ← Polynomial.eval_map]
  exact scaled_root_bound

end Helpers

theorem integral_prime_power_div_modular_value (h_loc_3705 : number_field_dedekind_condition) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) {τ : ℍ}
    (hτ : modular_discriminant τ ∈ prime_complex_subring p) :
    ∃ m : ℕ, IsIntegral (prime_complex_subring p) ((p : ℂ) ^ m / residue_pair_modular_value p a b τ) := by
  classical
  have hS := valuation_condition_of_dedekind h_loc_3705
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨s, k, m, c, y, is_unit_of_invertible_change, hk, hs, hc0, hy, h_mem_2362, height_bound_prod⟩ :=
    exists_finite_torsion_pair_witness hS modular_valuation_condition_holds p a b ha hb hab hab'
  set t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℂ :=
    fun x => (p : ℂ) ^ 24 * residue_pair_modular_value p x.1 x.2 τ with ht
  have hpτ : (∏ x ∈ s, t x) ^ k = c := height_bound_prod τ
  have hint : ∀ x ∈ s, IsIntegral (prime_complex_subring p) (t x) := fun x hx => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs x hx
    exact is_integral_scaled_residue_pair_value hS h₁ h₂ h₃ h₄ hτ
  have hsplit : ∏ x ∈ s, t x = t (a, b) * ∏ x ∈ s.erase (a, b), t x :=
    (Finset.mul_prod_erase s t is_unit_of_invertible_change).symm
  have h_loc_11017 : t (a, b) ≠ 0 := by
    intro h0
    apply hc0
    rw [← hpτ, hsplit, h0, zero_mul, zero_pow hk.ne']
  have hlo_102 : (p : ℂ) ^ m / t (a, b) ^ k = y * (∏ x ∈ s.erase (a, b), t x) ^ k := by
    rw [div_eq_iff (pow_ne_zero _ h_loc_11017), ← h_mem_2362, ← hpτ, hsplit, mul_pow]
    ring
  have hyI : IsIntegral (prime_complex_subring p) y := isIntegral_algebraMap (x := (⟨y, hy⟩ : prime_complex_subring p))
  have hI1 : IsIntegral (prime_complex_subring p) ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [hlo_102]
    exact hyI.mul ((IsIntegral.prod _ fun x hx => hint x (Finset.mem_of_mem_erase hx)).pow k)
  have hpI : ∀ n : ℕ, IsIntegral (prime_complex_subring p) ((p : ℂ) ^ n) := fun n => by
    exact_mod_cast isIntegral_natCast (R := prime_complex_subring p) (B := ℂ) (p ^ n)
  have ten_101 : ((p : ℂ) ^ m / t (a, b)) ^ k = ((p : ℂ) ^ m) ^ (k - 1) * ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [div_pow, mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hk]
  have hz : IsIntegral (prime_complex_subring p) ((p : ℂ) ^ m / t (a, b)) := by
    refine IsIntegral.of_pow hk ?_
    rw [ten_101, ← pow_mul]
    exact (hpI _).mul hI1
  have hU : residue_pair_modular_value p a b τ ≠ 0 := fun h => h_loc_11017 (by simp [ht, h])
  refine ⟨m, ?_⟩
  have e : (p : ℂ) ^ m / residue_pair_modular_value p a b τ = (p : ℂ) ^ 24 * ((p : ℂ) ^ m / t (a, b)) := by
    simp only [ht]
    field_simp
  rw [e]
  exact (hpI 24).mul hz

end Corollaries_1
