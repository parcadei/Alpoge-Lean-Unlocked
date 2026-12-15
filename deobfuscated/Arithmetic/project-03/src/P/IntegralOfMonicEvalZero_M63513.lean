module
public import P.IsIntegralOfMemSubalgebra_M92193
public import P.OrderAtPlaceEqNegOrderDeriv_M44045
public import P.OrderAtPlaceEqZero_M21709
public import P.ValuationLeOneOfIsIntegral_M71587
public import P.CoeffLeDegreeOfNonneg_M60464

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module has_bounded_polynomial_representation.V IntermediateFieldArithmetic

namespace w_arith.scalar_extension_condition_1

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [Mie_100 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] {η : Frame F K}

namespace Frame

private theorem integral_of_monic_eval_zero {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (wed_100 : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, map_mod_principal⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at wed_100
  exact isIntegral_trans v ⟨q, map_mod_principal, wed_100⟩

private theorem integral_of_order_bounds {z u : K} (hz : Transcendental F z)
    (h : ∀ P : PadicComplexValuation k L, 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (algebraMap K L z) → 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set A := Algebra.adjoin F {z}
  have hA : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral A y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := A) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : A))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (is_integral_iff_mem_add_closure (algebra_map_condition_of_transcendental k L hz) _).2 h
  have hu : IsIntegral A (algebraMap K L u) :=
    integral_of_monic_eval_zero
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hA (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).1 hu

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem order_aeval_nonneg (P : PadicComplexValuation k L) {t : L} (ht : P.1 t ≤ 1) (Q : k[X]) :
    0 ≤ P.valuation_pow_degree_le_of_total_degree_le (aeval t Q) := by
  have hc (a : k) : P.1 (algebraMap k L a) ≤ 1 := (P.valuation_exponent_nonneg _).1 (by rw [P.order_constant_eq_zero])
  rw [PadicComplexValuation.valuation_exponent_nonneg]
  induction Q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hc a
  | add p q hp hq => rw [map_add]; exact (P.1.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow]
    exact mul_le_one' (hc a) (pow_le_one' ht _)

theorem local_value_of_order_bound {D : ℕ} {u : K}
    (h : ∀ P : PadicComplexValuation k L, D * min 0 (P.valuation_pow_degree_le_of_total_degree_le (algebraMap K L η.T)) ≤ P.valuation_pow_degree_le_of_total_degree_le (algebraMap K L u)) : η.local_value_condition D u := by
  have hT := η.transcendental
  have adj_101 : algebraMap K L η.T ≠ 0 := (_root_.map_ne_zero _).2 hT.ne_zero
  refine ⟨integral_of_order_bounds k L hT fun P hP => ?_, ?_⟩
  · have := h P
    rwa [min_eq_left hP, mul_zero] at this
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_div]
    exact isIntegral_zero
  refine integral_of_order_bounds k L (fun c => hT (IsAlgebraic.inv_iff.1 c)) fun P hP => ?_
  rw [map_inv₀, ← zpow_neg_one, PadicComplexValuation.valuation_exponent_zpow_1] at hP
  rw [map_div₀, map_pow, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
    P.valuation_exponent_mul ((_root_.map_ne_zero _).2 hu) (zpow_ne_zero _ adj_101), PadicComplexValuation.valuation_exponent_zpow_1]
  have := h P
  rw [min_eq_right (by linarith)] at this
  linarith

theorem differential_valuation_bound_1 {x g : K} (hx : Transcendental F x) (hμ : η.μ = g * rat_func_derivation F η.T x) {D : ℕ}
    (h : ∀ P : PadicComplexValuation k L, order_at_place k (algebraMap K L η.T) P + D * min 0 (P.valuation_pow_degree_le_of_total_degree_le (algebraMap K L η.T)) ≤
      P.valuation_pow_degree_le_of_total_degree_le (algebraMap K L g)) {w : ℕ} {s : K} (hs : s ∈ exists_polynomial_of_independent_ratios F k L x w) :
    η.local_value_condition (w * D) (η.triv w s) := by
  have hsep := algebra_map_condition_of_transcendental k L η.transcendental
  have hmem : algebraMap K L (s * rat_func_derivation F η.T x ^ w) ∈ power_span_1 k (algebraMap K L η.T) w :=
    symmetric_product_mem_polynomial_space.1 ((mem_iff_derivation_power_mul_mem hx η.transcendental).1 hs)
  have he : η.triv w s = s * rat_func_derivation F η.T x ^ w * g ^ w := by rw [triv_eq_mul_pow, hμ]; ring
  refine local_value_of_order_bound k L fun P => ?_
  rw [he, map_mul (algebraMap K L) _ (g ^ w), map_pow (algebraMap K L) g]
  rcases eq_or_ne (algebraMap K L (s * rat_func_derivation F η.T x ^ w) * algebraMap K L g ^ w) 0 with h0 | h0
  · rw [h0, show P.valuation_pow_degree_le_of_total_degree_le (0 : L) = 0 by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
  have hb := (mem_divisor_space_iff_2 h1).1 hmem P
  rw [Finsupp.smul_apply, smul_eq_mul, valuation_expansion_eq hsep] at hb
  rw [P.valuation_exponent_mul h1 h2, ← zpow_natCast (algebraMap K L g), PadicComplexValuation.valuation_exponent_zpow_1]
  have := mul_le_mul_of_nonneg_left (h P) (show (0 : ℤ) ≤ w by positivity)
  rw [Nat.cast_mul]
  nlinarith

theorem order_of_parameter_difference {x : K} (hx : Transcendental F x) {Λ : F[X]}
    (hμ : η.μ = aeval η.T Λ * rat_func_derivation F η.T x) {D : ℕ} (hD : Λ.natDegree ≤ D + 1)
    (h : ∀ P : PadicComplexValuation k L, P.1 (algebraMap K L η.T) ≤ 1 →
      P.valuation_pow_degree_le_of_total_degree_le (algebraMap K L η.T - algebraMap k L (P.ev (algebraMap K L η.T))) = 1 ∨
        aeval (P.ev (algebraMap K L η.T)) Λ = 0)
    {w : ℕ} {s : K} (hs : s ∈ exists_polynomial_of_independent_ratios F k L x w) : η.local_value_condition (w * D) (η.triv w s) := by
  have hT := η.transcendental
  have hsep := algebra_map_condition_of_transcendental k L hT
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  set t := algebraMap K L η.T with ht
  have trace_bound_of_entry_bounds : Transcendental k t := hsep.1
  have h_le_3902 : Λ ≠ 0 := by
    rintro rfl
    exact η.mu_ne_zero_1 (by rw [hμ, map_zero, zero_mul])
  set h_loc_12690 := Λ.map (algebraMap F k)
  have h_ne_zero_389 : h_loc_12690 ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F k).injective).2 h_le_3902
  have eva_108 : aeval t h_loc_12690 ≠ 0 := fun e => trace_bound_of_entry_bounds ⟨h_loc_12690, h_ne_zero_389, e⟩
  refine differential_valuation_bound_1 k L hx hμ (fun P => ?_) hs
  rw [← aeval_algebraMap_apply, ← ht, ← aeval_map_algebraMap k]
  rcases le_or_gt 0 (P.valuation_pow_degree_le_of_total_degree_le t) with h0 | h0
  · rw [min_eq_left h0, mul_zero, add_zero]
    have hle : P.1 t ≤ 1 := (P.valuation_exponent_nonneg t).1 h0
    have hsub : t - algebraMap k L (P.ev t) ≠ 0 := fun e =>
      trace_bound_of_entry_bounds (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    have hpos : 0 < P.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k L (P.ev t)) := (P.valuation_factor_pos_of_finite hsub).2 (P.from_spec_eval_of_is_affine_open hle)
    have hdx : order_at_place k t P = P.valuation_pow_degree_le_of_total_degree_le (t - algebraMap k L (P.ev t)) - 1 := by
      have hd : rat_func_derivation k P.u t = rat_func_derivation k P.u (t - algebraMap k L (P.ev t)) := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      rw [order_at_place, hd, (valuation_derivative_eq_sub_one P hsub (by exact_mod_cast hpos.ne')).2]
    rcases h P hle with h1 | h1
    · rw [hdx, h1, sub_self]
      exact order_aeval_nonneg k L P hle h_loc_12690
    have scaled_root_bound : h_loc_12690.IsRoot (P.ev t) := by rw [IsRoot, eval_map_algebraMap]; exact h1
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 scaled_root_bound
    have e : aeval t h_loc_12690 = (t - algebraMap k L (P.ev t)) * aeval t R := by
      rw [hR, map_mul, map_sub, aeval_X, aeval_C]
    rw [e] at eva_108 ⊢
    rw [P.valuation_exponent_mul hsub (mul_ne_zero_iff.1 eva_108).2, hdx]
    have := order_aeval_nonneg k L P hle R
    linarith
  rw [min_eq_right h0.le]
  have hdx : order_at_place k t P = P.valuation_pow_degree_le_of_total_degree_le t - 1 := by
    rw [order_at_place, (valuation_derivative_eq_sub_one P trace_bound_of_entry_bounds.ne_zero (by exact_mod_cast h0.ne)).2]
  have hΛ : (Λ.natDegree : ℤ) * P.valuation_pow_degree_le_of_total_degree_le t ≤ P.valuation_pow_degree_le_of_total_degree_le (aeval t h_loc_12690) := by
    rcases Nat.eq_zero_or_pos h_loc_12690.natDegree with hn | hn
    · rw [← natDegree_map (algebraMap F k), hn, Nat.cast_zero, zero_mul, eq_C_of_natDegree_eq_zero hn,
        aeval_C, P.order_constant_eq_zero]
    have := congrArg (fun D => D P) (pole_divisor_aeval t hn)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, local_order_eq_valuation_exponent] at this
    rw [max_eq_left (show (0 : ℤ) ≤ -P.valuation_pow_degree_le_of_total_degree_le t by linarith), natDegree_map] at this
    have := le_max_left (-P.valuation_pow_degree_le_of_total_degree_le (aeval t h_loc_12690)) 0
    nlinarith
  rw [hdx]
  have hD' : (Λ.natDegree : ℤ) ≤ D + 1 := by exact_mod_cast hD
  nlinarith

end Frame

end w_arith.scalar_extension_condition_1
