module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace fueter_polya_reduction_condition

def binary_polynomial_map (K : Type) [CommRing K] [Algebra ℚ K] : BinaryPolynomial_1 →+* K[X][X] :=
  mapRingHom (mapRingHom (algebraMap ℚ K))

@[simp] theorem binary_polynomial_map_const_var (K : Type) [CommRing K] [Algebra ℚ K] : binary_polynomial_map K (C X) = C X := by
  simp [binary_polynomial_map]

@[simp] theorem binary_polynomial_map_var (K : Type) [CommRing K] [Algebra ℚ K] : binary_polynomial_map K X = X := by
  simp [binary_polynomial_map]

theorem binary_polynomial_hom_ext {A : Type*} [Semiring A] {u v : BinaryPolynomial_1 →+* A} (h₁ : u (C X) = v (C X))
    (h₂ : u X = v X) : u = v := by
  have hC : u.comp C = v.comp C :=
    Polynomial.ringHom_ext (fun a => RingHom.congr_fun
      (RingHom.ext_rat ((u.comp C).comp C) ((v.comp C).comp C)) a) h₁
  exact Polynomial.ringHom_ext (fun p => RingHom.congr_fun hC p) h₂

theorem aeval_aeval_binary_map {K A : Type} [Field K] [Algebra ℚ K] [CommRing A] [Algebra K A]
    (w : BinaryPolynomial_1 →+* A) (a b : A) (ha : w (C X) = a) (hb : w X = b) (g : BinaryPolynomial_1) :
    aevalAeval a b (binary_polynomial_map K g) = w g :=
  RingHom.congr_fun (binary_polynomial_hom_ext (u := (aevalAeval a b : K[X][X] →ₐ[K] A).toRingHom.comp (binary_polynomial_map K))
    (v := w) (by simp [ha]) (by simp [hb])) g

theorem eval_eval_binary_map {K : Type} [CommRing K] [Algebra ℚ K] (w : BinaryPolynomial_1 →+* K) (a b : K)
    (ha : w (C X) = a) (hb : w X = b) (g : BinaryPolynomial_1) : (binary_polynomial_map K g).evalEval a b = w g :=
  RingHom.congr_fun (binary_polynomial_hom_ext (u := (evalEvalRingHom a b).comp (binary_polynomial_map K)) (v := w)
    (by simp [ha]) (by simp [hb])) g

theorem algebraic_mem_valuation_subring_1 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (O : ValuationSubring Ω) (hO : ∀ c : K, algebraMap K Ω c ∈ O) {z : Ω}
    (hz : IsAlgebraic K z) : z ∈ O := by
  obtain ⟨p, hm, hp⟩ := hz.isIntegral
  let g : K →+* O := (algebraMap K Ω).codRestrict O hO
  have hg : (algebraMap O Ω).comp g = algebraMap K Ω := RingHom.ext fun _ => rfl
  have hint : IsIntegral O z := ⟨p.map g, hm.map g, by rw [eval₂_map, hg]; exact hp⟩
  have wed_100 : O.valuation.Integers O :=
    ⟨Subtype.val_injective, fun x => (O.valuation_le_one_iff x).2 x.2,
      fun {x} h => ⟨⟨x, (O.valuation_le_one_iff x).1 h⟩, rfl⟩⟩
  exact (O.valuation_le_one_iff z).1 (wed_100.mem_of_integral hint)

theorem exists_derivation_of_change_module {K : Type} [Field K] [CharZero K] (m m' : Module ℚ K)
    (D : @Derivation ℚ K K _ _ _ _ _ m) :
    ∃ D' : @Derivation ℚ K K _ _ _ _ _ m', ∀ z, D' z = D z := by
  obtain rfl : m = m' := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

theorem taylor_eq_constant_add_variable_of_deriv_one {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {x : K} (hx : D x = 1) : τ x = PowerSeries.C x + PowerSeries.X := by
  ext m
  rw [hτ]
  rcases m with _ | _ | m
  · simp
  · simp [hx]
  · rw [Function.iterate_succ_apply, hx, Function.iterate_succ_apply, D.map_one_eq_zero,
      Function.iterate_fixed (map_zero D)]
    simp [PowerSeries.coeff_X]

theorem taylor_eq_constant_of_deriv_zero {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {t : K} (ht : D t = 0) : τ t = PowerSeries.C t := by
  ext m
  rw [hτ]
  rcases m with _ | m
  · simp
  · rw [Function.iterate_succ_apply, ht, Function.iterate_fixed (map_zero D)]
    simp

theorem exists_rational_eval_ne_zero {g : BinaryPolynomial_1} (hg : g ≠ 0) : ∃ a b : ℚ, g.evalEval a b ≠ 0 := by
  by_contra! h
  apply hg
  ext m : 1
  apply Polynomial.funext
  intro a
  have h0 : g.map (evalRingHom a) = 0 := Polynomial.funext fun b => by
    rw [map_evalRingHom_eval, h, eval_zero]
  have := congrArg (fun p => p.coeff m) h0
  simpa [coeff_map] using this

theorem exists_common_denominator_in_algebra_adjoin (x' y' : E) :
    ∃ p q r : BinaryPolynomial_1, r ≠ 0 ∧ ι p = x' * ι r ∧ ι q = y' * ι r := by
  obtain ⟨p₁, r₁, hr₁, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomial_1) x'
  obtain ⟨q₁, r₂, hr₂, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomial_1) y'
  have h₁ : algebraMap BinaryPolynomial_1 E r₁ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₁
  have h₂ : algebraMap BinaryPolynomial_1 E r₂ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₂
  refine ⟨p₁ * r₂, q₁ * r₁, r₁ * r₂,
    mul_ne_zero (nonZeroDivisors.ne_zero hr₁) (nonZeroDivisors.ne_zero hr₂), ?_, ?_⟩ <;>
  · simp only [ι, map_mul]
    field_simp

theorem not_injective_of_distinct_generic_preimage (f : BinaryPolynomial_1) {x' y' : E} (h : (binary_polynomial_map E f).evalEval x' y' = ι f)
    (eva_108 : (x', y') ≠ (ι (C X), ι X)) : ¬ Function.Injective (ev f) := by
  obtain ⟨p, q, r, hr, hp, hq⟩ := exists_common_denominator_in_algebra_adjoin x' y'
  have h_loc_11298 : ι r ≠ 0 := fun h0 => hr (IsFractionRing.injective BinaryPolynomial_1 E (h0.trans (map_zero _).symm))
  have homogeneous_component_mem_move : r * (p - C X * r) ≠ 0 ∨ r * (q - X * r) ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨h₁, h₂⟩
    rw [mul_eq_zero, sub_eq_zero] at h₁ h₂
    apply eva_108
    have e₁ : x' = ι (C X) := by
      rcases h₁ with h₁ | h₁
      · exact absurd h₁ hr
      · apply mul_right_cancel₀ h_loc_11298
        rw [← hp, h₁]
        simp [ι]
    have e₂ : y' = ι X := by
      rcases h₂ with h₂ | h₂
      · exact absurd h₂ hr
      · apply mul_right_cancel₀ h_loc_11298
        rw [← hq, h₂]
        simp [ι]
    rw [e₁, e₂]
  obtain ⟨a, b, hra, hab⟩ : ∃ a b : ℚ, r.evalEval a b ≠ 0 ∧
      ((p - C X * r).evalEval a b ≠ 0 ∨ (q - X * r).evalEval a b ≠ 0) := by
    rcases homogeneous_component_mem_move with h0 | h0
    · obtain ⟨a, b, h1⟩ := exists_rational_eval_ne_zero h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inl h1.2⟩
    · obtain ⟨a, b, h1⟩ := exists_rational_eval_ne_zero h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inr h1.2⟩
  let M : Submonoid BinaryPolynomial_1 := Submonoid.powers r
  let L := Localization M
  have h_inj_69 : Function.Injective (algebraMap BinaryPolynomial_1 L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  have h_loc_2252 : ∀ s : M, IsUnit (algebraMap BinaryPolynomial_1 E s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ h_loc_11298).pow m
  have h_loc_7537 : ∀ s : M, IsUnit (evalEvalRingHom a b s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ hra).pow m
  let ψ : L →+* E := IsLocalization.lift (M := M) (S := L) h_loc_2252
  let σ : L →+* ℚ := IsLocalization.lift (M := M) (S := L) h_loc_7537
  have h_inj_116 : Function.Injective ψ :=
    (IsLocalization.lift_injective_iff h_loc_2252).2 fun u v =>
      h_inj_69.eq_iff.trans (IsFractionRing.injective BinaryPolynomial_1 E).eq_iff.symm
  let X' : L := IsLocalization.mk' L p (⟨r, Submonoid.mem_powers r⟩ : M)
  let Y' : L := IsLocalization.mk' L q (⟨r, Submonoid.mem_powers r⟩ : M)
  have h_loc_18362 : ψ X' = x' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hp)
  have h_loc_14386 : ψ Y' = y' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hq)
  have h_loc_23703 : σ X' = p.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have h_loc_23827 : σ Y' = q.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have hL : (binary_polynomial_map L f).evalEval X' Y' = algebraMap BinaryPolynomial_1 L f := by
    apply h_inj_116
    have h1 := eval_eval_binary_map (K := E) (ψ.comp ((evalEvalRingHom X' Y').comp (binary_polynomial_map L))) x' y'
      (by simp [h_loc_18362]) (by simp [h_loc_14386]) f
    rw [IsLocalization.lift_eq]
    exact h1.symm.trans h
  have h1 : f.evalEval (σ X') (σ Y') = σ ((binary_polynomial_map L f).evalEval X' Y') :=
    RingHom.congr_fun (binary_polynomial_hom_ext (u := evalEvalRingHom (σ X') (σ Y'))
      (v := σ.comp ((evalEvalRingHom X' Y').comp (binary_polynomial_map L))) (by simp) (by simp)) f
  have h2 : σ (algebraMap BinaryPolynomial_1 L f) = f.evalEval a b := IsLocalization.lift_eq h_loc_7537 f
  have com_102 : ev f (σ X', σ Y') = ev f (a, b) := by
    change f.evalEval (σ X') (σ Y') = f.evalEval a b
    rw [h1, hL, h2]
  intro hinj
  have h3 := Prod.ext_iff.1 (hinj com_102)
  simp only [h_loc_23703, h_loc_23827] at h3
  rw [div_eq_iff hra, div_eq_iff hra] at h3
  rcases hab with h4 | h4
  · apply h4
    simp [evalEval_C, h3.1]
  · apply h4
    simp [h3.2]

end fueter_polya_reduction_condition

open fueter_polya_reduction_condition in
theorem fueter_polya_of_jacobian_and_packing : fueter_polya_reduction_condition := by
  intro h_finite_24 h_arg_6150 hPR hQR h_le_532 hLP f φ hm hC h_loc_24806
  obtain ⟨hli, ⟨i₀, hi₀⟩, h_loc_23654⟩ := h_loc_24806
  have hd : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.2 fun h0 => (h0 ▸ i₀).elim0
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n + 1 := ⟨f.natDegree - 1, by omega⟩
  obtain ⟨D₀, h_arg_5472, -, h_arg_2260⟩ := h_finite_24 f hd hC
  obtain ⟨D, hD⟩ := exists_derivation_of_change_module (K := E) _ Algebra.toModule D₀
  have hne_103 : D (ι (C X)) = 1 := by rw [hD, h_arg_5472]
  have h_loc_18474 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := fun z => by rw [hD, h_arg_2260]
  let φ' : Fin (n + 1) → BinaryPolynomial_1 := fun i => φ (Fin.cast hn.symm i)
  have h_linIndep_29 : LinearIndependent ℚ⟮ι f⟯ fun i => ι (φ' i) :=
    hli.comp (Fin.cast hn.symm) (Fin.cast_injective _)
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := h_arg_6150 E D ℚ⟮ι f⟯ n (fun i => ι (φ' i)) h_loc_18474 h_linIndep_29
  obtain ⟨τ, hτ⟩ := h_le_532 E D
  have h_le_367 := taylor_eq_constant_add_variable_of_deriv_one D τ hτ hne_103
  have h_loc_24378 : τ (ι f) = PowerSeries.C (ι f) :=
    taylor_eq_constant_of_deriv_zero D τ hτ ((h_loc_18474 _).2 (mem_adjoin_simple_self ℚ (ι f)))
  have h_le_8696 : ∀ g : BinaryPolynomial_1, aevalAeval (τ (ι (C X))) (τ (ι X)) (binary_polynomial_map E g) = τ (ι g) := fun g =>
    aeval_aeval_binary_map (τ.comp (algebraMap BinaryPolynomial_1 E)) _ _ rfl rfl g
  have hη : PowerSeries.constantCoeff (τ (ι X)) = ι X := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ]
    simp
  let F : E[X][X] := binary_polynomial_map E f - C (C (ι f))
  let Φ : E[X][X] := ∑ i, C (C (c i)) * binary_polynomial_map E (φ' i)
  have h_loc_17229 : (binary_polynomial_map E f).Monic := hm.map _
  have h_loc_13957 : (binary_polynomial_map E f).natDegree = n + 1 := by
    rw [← hn]
    exact hm.natDegree_map _
  have h_le_5286 : F.natDegree = n + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, h_loc_13957]; omega), h_loc_13957]
  have h_monic_9 : F.Monic := h_loc_17229.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree h_loc_17229.ne_zero, h_loc_13957]
    exact_mod_cast Nat.succ_pos n))
  have hF0 : aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) F = 0 := by
    rw [← h_le_367]
    simp only [F, map_sub, h_le_8696, h_loc_24378, aevalAeval_C, aeval_C, PowerSeries.algebraMap_eq, sub_self]
  have has_deriv_at_radial_eval : (derivative F).evalEval (ι (C X)) (PowerSeries.constantCoeff (τ (ι X))) ≠ 0 := by
    have h1 : derivative F = binary_polynomial_map E (derivative f) := by
      simp [F, binary_polynomial_map, derivative_map]
    rw [hη, h1, eval_eval_binary_map (algebraMap BinaryPolynomial_1 E) (ι (C X)) (ι X) rfl rfl]
    intro h0
    have h2 := derivative_eq_zero.1
      (IsFractionRing.injective BinaryPolynomial_1 E (h0.trans (map_zero _).symm))
    omega
  have hcoeff : ∀ j, PowerSeries.coeff j (aevalAeval (τ (ι (C X))) (τ (ι X)) Φ) =
      (∑ i, c i * D^[j] (ι (φ' i))) / j.factorial := by
    intro j
    simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, h_le_8696, PowerSeries.algebraMap_eq,
      PowerSeries.coeff_C_mul, hτ, Finset.sum_div, mul_div_assoc]
  have h_loc_11950 : (aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) Φ).order = n := by
    rw [← h_le_367, PowerSeries.order_eq_nat]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hcoeff]
      exact div_ne_zero hc₂ (by exact_mod_cast n.factorial_ne_zero)
    · rw [hcoeff, hc₁ j hj, zero_div]
  have hunit : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω]
      (O : ValuationSubring Ω) (x₀ ρ : Ω), (∀ c : E, algebraMap E Ω c ∈ O) → x₀ ∉ O →
      aevalAeval x₀ ρ F = 0 → O.valuation (aevalAeval x₀ ρ Φ / x₀) = 1 := by
    intro Ω _ _ _ _ O x₀ ρ hO hx hF
    have hQ : ∀ g : BinaryPolynomial_1, aevalAeval x₀ ρ (binary_polynomial_map E g) = aevalAeval x₀ ρ g := fun g =>
      aeval_aeval_binary_map (aevalAeval x₀ ρ : BinaryPolynomial_1 →ₐ[ℚ] Ω).toRingHom x₀ ρ (by simp) (by simp) g
    have hfx : aevalAeval x₀ ρ f = algebraMap E Ω (ι f) := by
      rw [← hQ, ← sub_eq_zero]
      simpa [F] using hF
    have hx0 : x₀ ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    choose γ h_le_6446 h_loc_15973 using fun i : Fin (n + 1) =>
      hPR f (φ' i) hm hd (h_loc_23654 _) Ω O x₀ ρ hO hx hfx
    have h_ne_zero_669 : γ ≠ 0 := by
      intro h0
      have h1 := h_loc_15973 (Fin.cast hn i₀)
      have h2 : φ' (Fin.cast hn i₀) = C X := by
        simp only [φ']
        rw [← hi₀]
        rfl
      rw [h2, aevalAeval_X, div_self hx0, h0, Pi.zero_apply, sub_zero, map_one] at h1
      exact lt_irrefl _ h1
    have h_loc_8439 := hc₃ Ω γ h_ne_zero_669 h_le_6446
    set z := ∑ i, algebraMap E Ω (c i) * γ i with hz
    have h_loc_8389 : z ∈ algebraicClosure E Ω := sum_mem fun i _ =>
      mul_mem (IntermediateField.algebraMap_mem _ _)
        ((mem_algebraicClosure_iff (F := E)).2 ((h_le_6446 i).tower_top (L := E)))
    have h_mem_1253 : z ∈ O := algebraic_mem_valuation_subring_1 O hO ((mem_algebraicClosure_iff).1 h_loc_8389)
    have h_mem_222 : z⁻¹ ∈ O := algebraic_mem_valuation_subring_1 O hO ((mem_algebraicClosure_iff).1 (inv_mem h_loc_8389))
    have bounded_specialize_integer_variables : O.valuation z = 1 :=
      (O.valuation_eq_one_iff ⟨z, h_mem_1253⟩).1
        (IsUnit.of_mul_eq_one ⟨z⁻¹, h_mem_222⟩ (Subtype.ext (mul_inv_cancel₀ h_loc_8439)))
    have hsplit : aevalAeval x₀ ρ Φ / x₀ = z + ∑ i, algebraMap E Ω (c i) *
        (aevalAeval x₀ ρ (φ' i) / x₀ - γ i) := by
      simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, hQ, Finset.sum_div, hz,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hw : O.valuation (∑ i, algebraMap E Ω (c i) * (aevalAeval x₀ ρ (φ' i) / x₀ - γ i)) < 1 :=
      O.valuation.map_sum_lt one_ne_zero fun i _ => by
        rw [map_mul]
        exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).2 (hO _)) (h_loc_15973 i)
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (bounded_specialize_integer_variables ▸ hw), bounded_specialize_integer_variables]
  have hrank : Module.finrank E (E[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 :=
    (hQR E F Φ h_monic_9 hunit).trans h_le_5286
  obtain ⟨x', y', hxy, eva_108⟩ := hLP E F Φ (ι (C X)) (τ (ι X)) n hF0 has_deriv_at_radial_eval h_loc_11950 hrank
  rw [hη] at eva_108
  refine not_injective_of_distinct_generic_preimage f ?_ eva_108
  rw [← sub_eq_zero]
  simpa [F, evalEval_C] using hxy

end w_arith.Deduction_1.RationalValues_1
