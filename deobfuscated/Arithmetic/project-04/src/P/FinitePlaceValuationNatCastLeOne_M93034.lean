module
public import P.IsScalarMatrix_M39924
public import P.CombinedArithmeticConditions_M53852
import all P.IntegralPrimePowerDivModularValue_M03446
import P.ExistsFiniteTorsionPairWitness_M75733
import P.ExistsIntegralPairExpansion_M98548
import P.PlaneInterpolationBound_M76427
import P.UpperHalfPlaneValueNeZero_M43155
import P.ModularPolynomialConditionHolds_M39187
import P.ModularValuationConditionHolds_M09011

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open UpperHalfPlane Matrix
open scoped NNReal MatrixGroups Manifold

private lemma valuation_le_one_of_is_integral_of_bounded {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K)
    (hx : IsIntegral (v'.integer.map K.subtype) (x : ℂ)) : v' x ≤ 1 := by
  obtain ⟨q, hqm, hq⟩ := hx
  let e := Subring.equivMapOfInjective v'.integer K.subtype K.subtype_injective
  have he : ∀ s, (((e.symm s : v'.integer) : K) : ℂ) = s := fun s => by
    conv_rhs => rw [← e.apply_symm_apply s]
    rfl
  refine (Valuation.integer.integers v').mem_of_integral ⟨q.map e.symm.toRingHom, hqm.map _, ?_⟩
  apply K.subtype_injective
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, ← hq]
  congr 1
  ext s
  exact he s

private lemma right_eq_one_of_mul_eq_one {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 :=
  le_antisymm ha (by
    calc 1 = a * b := h.symm
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hb zero_le
      _ = a := mul_one a)

private lemma finite_place_valuation_nat_cast_le_one {K : Subfield ℂ} (v' : Valuation K ℝ≥0) (n : ℕ) :
    v' (n : K) ≤ 1 :=
  (Valuation.mem_integer_iff _ _).1 (natCast_mem _ n)

private lemma valuation_units_of_six_prime {K : Subfield ℂ} {v' : Valuation K ℝ≥0} {p : ℕ}
    (h_loc_6545 : v' ((6 * p : ℕ) : K) = 1) : v' (2 : K) = 1 ∧ v' (p : K) = 1 := by
  have h2 : v' (2 : K) ≤ 1 := by simpa using finite_place_valuation_nat_cast_le_one v' 2
  have h_loc_11285 : v' ((3 * p : ℕ) : K) ≤ 1 := finite_place_valuation_nat_cast_le_one v' _
  have abv_100 : v' (6 : K) ≤ 1 := by simpa using finite_place_valuation_nat_cast_le_one v' 6
  refine ⟨right_eq_one_of_mul_eq_one h2 h_loc_11285 ?_,
    right_eq_one_of_mul_eq_one (finite_place_valuation_nat_cast_le_one v' p) abv_100 ?_⟩ <;>
  · rw [← map_mul, ← h_loc_6545]
    congr 1
    push_cast
    ring

private lemma mem_map_integer_of_le_one {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K) (hx : v' x ≤ 1) :
    (x : ℂ) ∈ v'.integer.map K.subtype :=
  ⟨x, hx, rfl⟩

private lemma prime_complex_subring_le_map_integer {p : ℕ} [Fact p.Prime] {K : Subfield ℂ}
    {v' : Valuation K ℝ≥0} (hcyc : ∀ x ∈ prime_complex_subring p, x ∈ K) :
    prime_complex_subring p ≤ v'.integer.map K.subtype := by
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hz : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := hcyc _ (Subring.subset_closure rfl)
  refine mem_map_integer_of_le_one ⟨_, hz⟩ ?_
  have ten_101 : (⟨_, hz⟩ : K) ^ p = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have h := congrArg v' ten_101
  rw [map_pow, v'.map_one] at h
  exact ((pow_eq_one_iff_of_nonneg (by positivity) (Fact.out : p.Prime).ne_zero).1 h).le

private lemma modular_torsion_coordinate_zero_1 (k : Fin 3) (p : ℕ) (τ : ℍ) : modular_torsion_coordinate k p 0 τ = 0 := by
  fin_cases k <;> simp [modular_torsion_coordinate, modular_torsion_value, scaled_period_vector, PeriodPair.weierstrassP_zero]

private lemma integrality_of_modular_family {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : prime_complex_subring p ≤ S) {ι : Type} [Fintype ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ)
    (M : ℕ) (hf : ∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ prime_complex_subring p) ∧ fourier_expansion_condition p M (f a) β)
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) (τ : ℍ) (hj : modular_discriminant τ ∈ S) (a : ι) :
    IsIntegral S (f a τ) := by
  classical
  obtain ⟨H, hH⟩ := valuation_condition_holds (prime_complex_subring p) ι p M f (Fact.out : p.Prime).pos hf hinv
  let φ : MvPolynomial (Option ι) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun o => Option.elim o Polynomial.X fun b => if b = a then 1 else 0
  let Q := MvPolynomial.map (Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant τ)) H
  have hQ : φ Q = ∏ e ∈ Finset.univ.filter
      (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
      (Polynomial.X - Polynomial.C (f (e a) τ)) := by
    rw [show Q = _ from (hH τ).symm, map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [φ, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
  have hcoeff : ∀ m, Q.coeff m ∈ S := by
    intro m
    rw [MvPolynomial.coeff_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    exact S.sum_mem fun i _ => S.mul_mem (hRS ((H.coeff m).coeff i).2) (S.pow_mem hj _)
  have hmem : φ Q ∈ Polynomial.lifts S.subtype := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Subsemiring.sum_mem _ fun d _ => Subsemiring.mul_mem _ ?_ ?_
    · exact ⟨Polynomial.C ⟨_, hcoeff d⟩, by simp⟩
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp only [Option.elim, hb, ite_true]; exact Subsemiring.one_mem _
        · simp only [Option.elim, hb, ite_false]; exact Subsemiring.zero_mem _
  have h_monic_17 : (φ Q).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hmem h_monic_17
  refine ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map]
  change (q.map S.subtype).eval (f a τ) = 0
  rw [hq, hQ, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := 1) ?_ (by simp)
  simpa using ⟨1, fun b => one_smul _ b⟩

theorem integrality_of_modular_value {p : ℕ} [Fact p.Prime] (K : Subfield ℂ) (v' : Valuation K ℝ≥0)
    (hcyc : ∀ x ∈ prime_complex_subring p, x ∈ K) (h_loc_6545 : v' ((6 * p : ℕ) : K) = 1) (τ : ℍ)
    (hj : modular_discriminant τ ∈ K) (h_ne_41 : v' ⟨_, hj⟩ ≤ 1) (k : Fin 3) (a : Fin 2 → ZMod p)
    (ha : modular_torsion_coordinate k p a τ ∈ K) : v' ⟨_, ha⟩ ≤ 1 := by
  classical
  let _ := modular_pair_action p
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p x.1 σ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ prime_complex_subring p) ∧
      fourier_expansion_condition p p (f x) β := by
    intro x
    by_cases hx : x.1 = 0
    · have e : f x = fun _ => 0 := funext fun σ => by simp [f, hx, modular_torsion_coordinate_zero_1]
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
    · exact prime_residue_properties.2.2.1 k p x.1 hx
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    change (valuation_exponent_1 k p : ℂ) *
      modular_torsion_coordinate k p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1) (g • σ) = _
    rw [prime_residue_properties.2.1]
  have hI := integrality_of_modular_family _ (prime_complex_subring_le_map_integer (v' := v') hcyc) f p parabolic_lie_automorphism_exp_of_nilpotent_ad hinv
    τ (mem_map_integer_of_le_one ⟨_, hj⟩ h_ne_41) (a, a)
  have hm : v' ((valuation_exponent_1 k p : ℕ) : K) = 1 := by
    have e : ((valuation_exponent_1 k p : ℕ) : K) = (2 * ((6 * p : ℕ) : K)) ^ (k.val + 1) := by
      simp only [valuation_exponent_1]
      push_cast
      ring
    rw [e, map_pow, map_mul, (valuation_units_of_six_prime h_loc_6545).1, h_loc_6545, one_mul, one_pow]
  have hle : v' (((valuation_exponent_1 k p : ℕ) : K) * ⟨_, ha⟩) ≤ 1 :=
    valuation_le_one_of_is_integral_of_bounded _ (by simpa [f] using hI)
  rwa [map_mul, hm, one_mul] at hle

private lemma integral_scaled_residue_pair (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    (modular_torsion_coordinate 0 p a τ - modular_torsion_coordinate 0 p b τ) ^ 12 =
      modular_discriminant τ ^ 4 * (modular_discriminant τ - 1728) ^ 6 * residue_pair_modular_value p a b τ := by
  have hΔ := upper_half_plane_value_ne_zero_1 τ
  have hj : modular_discriminant τ = upper_half_plane_function τ ^ 3 / upper_half_plane_value τ := (modular_polynomial_condition_holds τ).symm
  have h_loc_24320 : upper_half_plane_value τ = (upper_half_plane_function τ ^ 3 - upper_half_plane_function_1 τ ^ 2) / 1728 := rfl
  have hj' : modular_discriminant τ - 1728 = upper_half_plane_function_1 τ ^ 2 / upper_half_plane_value τ := by
    rw [hj, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    rw [h_loc_24320]
    ring
  rw [hj', hj]
  simp only [modular_torsion_coordinate, residue_pair_modular_value]
  field_simp

private lemma scaled_residue_value_integral {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : prime_complex_subring p ≤ S) {τ : ℍ} (hj : modular_discriminant τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    IsIntegral S ((p : ℂ) ^ 24 * residue_pair_modular_value p a b τ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ := modular_pair_action p
  let good : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → Prop :=
    fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => if good x then (p : ℂ) ^ 24 * residue_pair_modular_value p x.1 x.2 σ else 0
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ prime_complex_subring p) ∧
      fourier_expansion_condition p (2 * p) (f x) β := by
    intro x
    by_cases hx : good x
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
      obtain ⟨β, -, -, -, hβ, h_loc_20671, -⟩ := exists_integral_pair_expansion p x.1 x.2 h₁ h₂ h₃ h₄
      have e : f x = fun σ => (p : ℂ) ^ 24 * residue_pair_modular_value p x.1 x.2 σ :=
        funext fun σ => ite_eq_left (⟨h₁, h₂, h₃, h₄⟩)
      rw [e]
      exact ⟨fun n => PowerSeries.coeff n β, hβ, h_loc_20671.mdifferentiable_apply hp, h_loc_20671⟩
    · have e : f x = fun _ => 0 := funext fun σ => ite_eq_right hx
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
      rw [ite_eq_left ((hlo_168 g x).2 hx), ite_eq_left hx]
      change (p : ℂ) ^ 24 * residue_pair_modular_value p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1)
        ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) (g • σ) = _
      rw [residue_pair_modular_value_invariant]
    · simp only [f]
      rw [ite_eq_right (mt (hlo_168 g x).1 hx), ite_eq_right hx]
  have h := integrality_of_modular_family S hRS f (2 * p) parabolic_lie_automorphism_exp_of_nilpotent_ad hinv τ hj (a, b)
  have hfx : f (a, b) τ = (p : ℂ) ^ 24 * residue_pair_modular_value p a b τ :=
    ite_eq_left (⟨ha, hb, hab, hab'⟩)
  rwa [hfx] at h

private lemma exists_integral_prime_pow_div_pair {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : prime_complex_subring p ≤ S) {τ : ℍ} (hj : modular_discriminant τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ m : ℕ, IsIntegral S ((p : ℂ) ^ m / residue_pair_modular_value p a b τ) := by
  classical
  obtain ⟨s, k, m, c, y, is_unit_of_invertible_change, hk, hs, hc0, hy, h_mem_2362, height_bound_prod⟩ :=
    exists_finite_torsion_pair_witness valuation_condition_holds modular_valuation_condition_holds p a b ha hb hab hab'
  set t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℂ :=
    fun x => (p : ℂ) ^ 24 * residue_pair_modular_value p x.1 x.2 τ with ht
  have hpτ : (∏ x ∈ s, t x) ^ k = c := height_bound_prod τ
  have hint : ∀ x ∈ s, IsIntegral S (t x) := fun x hx => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs x hx
    exact scaled_residue_value_integral S hRS hj h₁ h₂ h₃ h₄
  have hsplit : ∏ x ∈ s, t x = t (a, b) * ∏ x ∈ s.erase (a, b), t x :=
    (Finset.mul_prod_erase s t is_unit_of_invertible_change).symm
  have h_loc_11017 : t (a, b) ≠ 0 := by
    intro h0
    apply hc0
    rw [← hpτ, hsplit, h0, zero_mul, zero_pow hk.ne']
  have hlo_102 : (p : ℂ) ^ m / t (a, b) ^ k = y * (∏ x ∈ s.erase (a, b), t x) ^ k := by
    rw [div_eq_iff (pow_ne_zero _ h_loc_11017), ← h_mem_2362, ← hpτ, hsplit, mul_pow]
    ring
  have hyI : IsIntegral S y := isIntegral_algebraMap (x := (⟨y, hRS hy⟩ : S))
  have hpI : ∀ n : ℕ, IsIntegral S ((p : ℂ) ^ n) := fun n => by
    exact_mod_cast isIntegral_natCast (R := S) (B := ℂ) (p ^ n)
  have hI1 : IsIntegral S ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [hlo_102]
    exact hyI.mul ((IsIntegral.prod _ fun x hx => hint x (Finset.mem_of_mem_erase hx)).pow k)
  have ten_101 : ((p : ℂ) ^ m / t (a, b)) ^ k =
      ((p : ℂ) ^ m) ^ (k - 1) * ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [div_pow, mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hk]
  have hz : IsIntegral S ((p : ℂ) ^ m / t (a, b)) := by
    refine IsIntegral.of_pow hk ?_
    rw [ten_101, ← pow_mul]
    exact (hpI _).mul hI1
  have hU : residue_pair_modular_value p a b τ ≠ 0 := fun h => h_loc_11017 (by simp [ht, h])
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨m, ?_⟩
  have e : (p : ℂ) ^ m / residue_pair_modular_value p a b τ = (p : ℂ) ^ 24 * ((p : ℂ) ^ m / t (a, b)) := by
    simp only [ht]
    field_simp
  rw [e]
  exact (hpI 24).mul hz

theorem integrality_away_from_special_values {p : ℕ} [Fact p.Prime] (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ prime_complex_subring p, x ∈ K) (h_loc_6545 : v' ((6 * p : ℕ) : K) = 1)
    (τ : ℍ) (hj : modular_discriminant τ ∈ K) (h_loc_21321 : v' ⟨_, hj⟩ = 1) (h_arg_8643 : v' (⟨_, hj⟩ - 1728) = 1)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b)
    (hxa : modular_torsion_coordinate 0 p a τ ∈ K) (hxb : modular_torsion_coordinate 0 p b τ ∈ K) :
    v' (⟨_, hxa⟩ - ⟨_, hxb⟩) = 1 := by
  have hRS := prime_complex_subring_le_map_integer (v' := v') hcyc
  have h_mem_2158 : modular_discriminant τ ∈ v'.integer.map K.subtype := mem_map_integer_of_le_one ⟨_, hj⟩ h_loc_21321.le
  have hp1 := (valuation_units_of_six_prime h_loc_6545).2
  have h_loc_16021 : (⟨_, hj⟩ : K) ≠ 0 := fun h => by simp [h] at h_loc_21321
  have hJ1 : (⟨_, hj⟩ : K) - 1728 ≠ 0 := fun h => by simp [h] at h_arg_8643
  have h_loc_761 : modular_discriminant τ ≠ 0 := fun h => h_loc_16021 (Subtype.ext h)
  have h_ne_zero_215 : modular_discriminant τ - 1728 ≠ 0 := fun h => hJ1 (Subtype.ext (by push_cast; exact h))
  set u : K := (⟨_, hxa⟩ - ⟨_, hxb⟩) ^ 12 / ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6)
    with hu
  have hlo_105 : (u : ℂ) = residue_pair_modular_value p a b τ := by
    rw [hu]
    push_cast
    rw [integral_scaled_residue_pair, show ((1728 : K) : ℂ) = 1728 from map_ofNat K.subtype 1728]
    field_simp
  have h_loc_10578 : residue_pair_modular_value p a b τ ≠ 0 := by
    have hx := (prime_residue_properties.2.2.2.2.2.1 p a b ha hb hab hab').1 τ
    simp only [residue_pair_modular_value]
    exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hx)) (pow_ne_zero _ (upper_half_plane_value_ne_zero_1 τ))
  have hu0 : u ≠ 0 := fun h => h_loc_10578 (by rw [← hlo_105, h]; rfl)
  have h_le_3549 : v' ((p : K) ^ 24 * u) ≤ 1 := by
    refine valuation_le_one_of_is_integral_of_bounded _ ?_
    push_cast
    rw [hlo_105]
    exact scaled_residue_value_integral _ hRS h_mem_2158 ha hb hab hab'
  obtain ⟨m, hI⟩ := exists_integral_prime_pow_div_pair _ hRS h_mem_2158 ha hb hab hab'
  have h_loc_10168 : v' ((p : K) ^ m / u) ≤ 1 := by
    refine valuation_le_one_of_is_integral_of_bounded _ ?_
    push_cast
    rw [hlo_105]
    exact hI
  rw [map_mul, map_pow, hp1, one_pow, one_mul] at h_le_3549
  have has_independent_restrictions : 1 ≤ v' u := by
    have e : u * ((p : K) ^ m / u) = (p : K) ^ m := by field_simp
    have h := congrArg v' e
    rw [map_mul, map_pow, hp1, one_pow] at h
    calc 1 = v' u * v' ((p : K) ^ m / u) := h.symm
      _ ≤ v' u * 1 := mul_le_mul_of_nonneg_left h_loc_10168 zero_le
      _ = v' u := mul_one _
  have hD : (⟨_, hxa⟩ - ⟨_, hxb⟩ : K) ^ 12 =
      u * ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6) := by
    rw [hu]
    field_simp
  have h := congrArg v' hD
  rw [map_pow, map_mul, map_mul, map_pow, map_pow, le_antisymm h_le_3549 has_independent_restrictions, h_loc_21321, h_arg_8643] at h
  simp only [one_pow, mul_one] at h
  exact (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)).1 h

end Corollaries_1.SubspaceDegree
