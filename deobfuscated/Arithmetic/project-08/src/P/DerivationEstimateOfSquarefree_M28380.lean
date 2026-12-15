module
public import P.BoundedDegreeValues_M35595
public import P.ExistsValuationParameter_M55220
public import P.RankPreservingEvaluationBound_M21616
public import P.ValuationEqOneOfOffBoundary_M85986
public import P.CurveIntegralityCorollary_M06321

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace DedekindDomainIdeal

open Polynomial IntermediateField
open w_arith.tower_pairing_criterion (is_uniformizer DifferentialPointConfiguration valuation_subring_condition_1 polynomial_pair_eval uniformizer_derivative_integral_holds
  different_ideal_property)
open scoped IntermediateField.algebraAdjoinAdjoin

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem exists_uniformizer_generating_values [CharZero F] {s : K} (hs : Transcendental F s)
    [FiniteDimensional F⟮s⟯ K] {O : ValuationSubring K} (hO : valuation_subring_condition_1 F K O) (h_loc_7349 : s ∈ O)
    (hx : ∃ x : K, x ∉ O) : ∃ π : K, is_uniformizer K O π ∧
      ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let A := Algebra.adjoin F ({s} : Set K)
  have : IsPrincipalIdealRing A := w_arith.tower_pairing_criterion.intermediate_valuation_condition.principal_ideal_ring_adjoin_transcendental hs
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (A := A) (K := F⟮s⟯) (L := K)
  have : IsFractionRing C K :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := F⟮s⟯) (L := K)
  have torsion_points : ∀ c : C, (c : K) ∈ O := fun c ↦
    (w_arith.tower_pairing_criterion.intermediate_valuation_condition.mem_iff_exists_polynomial_sum s c).2 c.2 O hO h_loc_7349
  let φ : C →+* O := (algebraMap C K).codRestrict O torsion_points
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hunit : ∀ c : C, c ∉ p → O.valuation (c : K) = 1 := fun c hc ↦ by
    have : IsUnit (φ c) := by
      simpa [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    exact (O.valuation_eq_one_iff (φ c)).1 this
  have hp : p ≠ ⊥ := by
    intro hp
    obtain ⟨x, h_loc_13692⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    apply h_loc_13692
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have polynomial_estimate_of_embedding_weights : b ∉ p := by rw [hp, Ideal.mem_bot]; exact analytic_polynomial_condition_of_special_linear
    rw [← O.valuation_le_one_iff, map_div₀,
      show O.valuation (algebraMap C K b) = 1 from hunit b polynomial_estimate_of_embedding_weights, div_one]
    exact (O.valuation_le_one_iff _).2 (torsion_points a)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp R
  have hψ : ∀ y : p.primeCompl, IsUnit (φ y) := fun y ↦
    not_not.1 fun hn ↦ y.2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
  let ψ : R →+* O := IsLocalization.lift hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have ten_101 : ∀ c : C, c ≠ 0 → ∃ n : ℕ, O.valuation (c : K) = O.valuation ((ψ ϖ : O) : K) ^ n := by
    intro c hc
    have hc' : algebraMap C R c ≠ 0 := fun h ↦ hc (IsLocalization.injective R
      p.primeCompl_le_nonZeroDivisors (by rw [h, map_zero]))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
    have hφ : φ c = ψ (algebraMap C R c) := (IsLocalization.lift_eq hψ c).symm
    have hK : (c : K) = ((ψ u : O) : K) * ((ψ ϖ : O) : K) ^ n := by
      change ((φ c : O) : K) = _
      rw [hφ, hu, map_mul, map_pow]
      rfl
    refine ⟨n, ?_⟩
    rw [hK, map_mul, map_pow, (O.valuation_eq_one_iff _).1 ((u.isUnit).map ψ), one_mul]
  set π : K := ((ψ ϖ : O) : K)
  have h_loc_19293 : ∀ x : K, x ≠ 0 →
      ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
    intro x hx0
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by rintro rfl; exact hx0 (by rw [map_zero, zero_div])
    obtain ⟨m, hm⟩ := ten_101 a ha0
    obtain ⟨n, hn⟩ := ten_101 b analytic_polynomial_condition_of_special_linear
    have hvb : O.valuation (algebraMap C K b) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 analytic_polynomial_condition_of_special_linear)
    refine ⟨m, n, ?_⟩
    rw [map_div₀, ← show O.valuation (algebraMap C K b) = _ from hn, div_mul_cancel₀ _ hvb]
    exact hm
  obtain ⟨c, hcp, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have h_lt_197 : O.valuation (c : K) < 1 := (O.valuation_lt_one_iff (φ c)).1 hcp
  obtain ⟨n, hn⟩ := ten_101 c hc0
  have h_loc_14981 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 (ψ ϖ).2
  have form_nonneg_of_mem : n ≠ 0 := by rintro rfl; rw [hn, pow_zero] at h_lt_197; exact lt_irrefl _ h_lt_197
  have h_ne_zero_669 : O.valuation π ≠ 0 := by
    intro h
    have h_le_6229 : (c : K) ≠ 0 := fun h' ↦ hc0 (Subtype.ext h')
    rw [h, zero_pow form_nonneg_of_mem] at hn
    exact h_le_6229 ((map_eq_zero _).1 hn)
  have hlt : O.valuation π < 1 := lt_of_le_of_ne h_loc_14981 fun h ↦ by
    rw [hn, h, one_pow] at h_lt_197; exact lt_irrefl _ h_lt_197
  exact ⟨π, w_arith.tower_pairing_criterion.function_field_uniformizer_existence.uniformizer_of_generating_values (ψ ϖ).2 hlt
    (fun h ↦ h_ne_zero_669 (by rw [h, map_zero])) h_loc_19293, h_loc_19293⟩

private theorem valuation_eq_pow_sub {O : ValuationSubring K} {π x : K} (uniformizer_ne_zero_1 : π ≠ 0)
    (hlt : O.valuation π < 1) (hx : x ∈ O) {a b : ℕ}
    (hab : O.valuation x * O.valuation π ^ b = O.valuation π ^ a) :
    O.valuation x = O.valuation π ^ (a - b) := by
  have height_cons_one_le_sum : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr uniformizer_ne_zero_1
  have hba : b ≤ a := by
    by_contra h
    have h1 : O.valuation π ^ b < O.valuation π ^ a :=
      pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr height_cons_one_le_sum) hlt (not_le.mp h)
    have h2 : O.valuation x * O.valuation π ^ b ≤ O.valuation π ^ b :=
      mul_le_of_le_one_left' ((O.valuation_le_one_iff x).mpr hx)
    rw [hab] at h2
    exact absurd h2 (not_le.mpr h1)
  rw [← Nat.sub_add_cancel hba, pow_add] at hab
  exact mul_right_cancel₀ (pow_ne_zero _ height_cons_one_le_sum) hab

private theorem valuation_nat_cast_eq_pow [CharZero F] {O : ValuationSubring K} (hO : valuation_subring_condition_1 F K O)
    {N : ℕ} (hN : N ≠ 0) : O.valuation (N : K) = 1 := by
  have hc : (N : K) = algebraMap F K (N : F) := (map_natCast _ _).symm
  rw [hc]
  refine w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.valuation_eq_one_of_off_boundary
    ((_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN)) (hO _) ?_
  rw [← map_inv₀]
  exact hO _

private theorem derivation_eq_mul_of_differential_ne_zero [CharZero F] {t : K} (ht : Transcendental F t)
    [FiniteDimensional F⟮t⟯ K] (D : Derivation F K K) {w : K}
    (hw : KaehlerDifferential.D F K w ≠ 0) (u : K) : D u = polynomial_pair_eval F K w u * D w := by
  rw [← D.liftKaehlerDifferential_comp_D u,
    w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.kaehler_differential_eq_smul ht hw u, map_smul,
    D.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem differential_uniformizer_ne_zero [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) {O : ValuationSubring K} (hO : valuation_subring_condition_1 F K O) {π : K}
    (hπ : is_uniformizer K O π) : KaehlerDifferential.D F K π ≠ 0 := by
  have h_ne_zero_799 := w_arith.tower_pairing_criterion.different_ideal_condition_4.transcendental_of_uniformizer hO hπ
  have := w_arith.tower_pairing_criterion.uniformizer_derivative_integral.finite_dimensional_change_parameter ht hfin h_ne_zero_799
  exact (w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.differential_ne_zero_and_spans h_ne_zero_799).1

private theorem uniformizer_at_differential_point [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) (hD : D t = 1) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : DifferentialPointConfiguration F K t p O) {π : K}
    (hπ : is_uniformizer K O π) :
    ∃ (e : ℕ) (w : K), 0 < e ∧ w ∈ O ∧ O.valuation w = 1 ∧ aeval t p = π ^ e * w ∧
      O.valuation (D π) * O.valuation π ^ e = O.valuation π := by
  have tan_101 : aeval t p ≠ 0 := fun h => ht ⟨p, hp.ne_zero, h⟩
  obtain ⟨m, w, h_loc_8144, hw1, hlo_148⟩ :=
    w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.exists_differentiable_factor_1 hO hp tan_101 hπ
  refine ⟨m + 1, w, m.succ_pos, h_loc_8144, hw1, hlo_148, ?_⟩
  have h_loc_9617 := (w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.differential_ne_zero_and_spans (K := K) ht).1
  have h_loc_9478 : D π = polynomial_pair_eval F K t π := by
    rw [derivation_eq_mul_of_differential_ne_zero ht D h_loc_9617 π, hD, mul_one]
  have uniformizer_ne_zero_1 : π ≠ 0 := hπ.2.1
  have height_cons_one_le_sum : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr uniformizer_ne_zero_1
  have hs0 : polynomial_pair_eval F K t π ≠ 0 := by
    intro h0
    apply differential_uniformizer_ne_zero ht hfin hO.1 hπ
    rw [w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.kaehler_differential_eq_smul ht h_loc_9617 π, h0, zero_smul]
  obtain ⟨h1, h2⟩ := different_ideal_property uniformizer_derivative_integral_holds F K t p O π ht hfin hp hO hπ
  have h_loc_24386 : polynomial_pair_eval F K t π * aeval t p / π ≠ 0 :=
    div_ne_zero (mul_ne_zero hs0 tan_101) uniformizer_ne_zero_1
  have hX := w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.valuation_eq_one_of_off_boundary h_loc_24386 h1 (by rwa [inv_div])
  rw [← h_loc_9478, hlo_148, map_div₀, map_mul, map_mul, map_pow, hw1, mul_one,
    div_eq_one_iff_eq height_cons_one_le_sum] at hX
  exact hX

private theorem derivation_valuation_bound [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) {O : ValuationSubring K}
    (hO : valuation_subring_condition_1 F K O) {π : K} (hπ : is_uniformizer K O π) {e : ℕ}
    (hlo_102 : O.valuation (D π) * O.valuation π ^ e = O.valuation π) {u : K} (hu : u ∈ O) :
    O.valuation (D u) * O.valuation π ^ e ≤ O.valuation π := by
  rw [derivation_eq_mul_of_differential_ne_zero ht D (differential_uniformizer_ne_zero ht hfin hO hπ) u, map_mul, mul_assoc, hlo_102]
  exact mul_le_of_le_one_left'
    ((O.valuation_le_one_iff _).mpr (uniformizer_derivative_integral_holds F K t ht hfin O π hO hπ u hu))

private theorem derivation_mem_of_mem_adjoin (D : Derivation F K K) {S : Set K} {B : Subalgebra F K}
    (hSB : Algebra.adjoin F S ≤ B) (hD : ∀ s ∈ S, D s ∈ B) {x : K}
    (hx : x ∈ Algebra.adjoin F S) : D x ∈ B := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap c => rw [D.map_algebraMap]; exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hSB hx') hy) (B.mul_mem (hSB hy') hx)

private theorem bivariate_eval_mem_adjoin (t y : K) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ Algebra.adjoin F ({t, y} : Set K) := by
  rw [eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)

private theorem eval_derivative_mul_mem (D : Derivation F K K) {t : K} (hD : D t = 1) (y : K)
    (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) -
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y ∈
        Algebra.adjoin F ({t, y} : Set K) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, derivative_add, eval₂_add, map_add]
    convert Subalgebra.add_mem _ hp hq using 1
    ring
  | monomial n c =>
    have h1 : D (aeval t c) = aeval t (derivative c) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have hmem : y ^ n * aeval t (derivative c) ∈ Algebra.adjoin F ({t, y} : Set K) :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
        (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t))
    rw [eval₂_monomial, derivative_monomial, eval₂_monomial]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast,
      Derivation.leibniz, Derivation.leibniz_pow, h1, smul_eq_mul, nsmul_eq_mul]
    convert hmem using 1
    ring

private theorem exists_polynomial_denominator_2 {t y : K} (hfin : FiniteDimensional F⟮t⟯ K)
    (h_loc_18247 : F⟮t, y⟯ = ⊤) (x : K) :
    ∃ b : F[X], b ≠ 0 ∧ aeval t b * x ∈ Algebra.adjoin F ({t, y} : Set K) := by
  have h_loc_2761 : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  have hadj : ∀ b : F[X], aeval t b ∈ Algebra.adjoin F ({t, y} : Set K) := fun b =>
    Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)
  have hx : x ∈ Algebra.adjoin F⟮t⟯ ({y} : Set K) := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic h_loc_2761.isAlgebraic, mem_toSubalgebra]
    have h : x ∈ (F⟮t⟯⟮y⟯).restrictScalars F := by
      rw [adjoin_simple_adjoin_simple, h_loc_18247]
      trivial
    exact h
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (by simp)⟩
  | algebraMap c =>
    obtain ⟨a, b, hab⟩ := (mem_adjoin_simple_iff F (c : K)).mp c.2
    rw [IntermediateField.algebraMap_apply, hab]
    by_cases hb : aeval t b = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [hb, div_zero, mul_zero]
      exact Subalgebra.zero_mem _
    · refine ⟨b, fun h => hb (by rw [h, map_zero]), ?_⟩
      rw [mul_div_cancel₀ _ hb]
      exact hadj a
  | add x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ + x₂) =
        aeval t b₂ * (aeval t b₁ * x₁) + aeval t b₁ * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hadj b₂) m₁)
      (Subalgebra.mul_mem _ (hadj b₁) m₂)
  | mul x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ * x₂) = (aeval t b₁ * x₁) * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.mul_mem _ m₁ m₂

private theorem valuation_at_differential_point {t : K} (hfin : FiniteDimensional F⟮t⟯ K) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : DifferentialPointConfiguration F K t p O)
    (tan_101 : aeval t p ≠ 0) {π : K} (hπ : is_uniformizer K O π) {e : ℕ} {w : K}
    (hw1 : O.valuation w = 1) (hlo_148 : aeval t p = π ^ e * w) :
    e ≤ Module.finrank F⟮t⟯ K := by
  classical
  obtain ⟨uniformizer_mem_1, uniformizer_ne_zero_1, hiff⟩ := hπ
  have hlt : O.valuation π < 1 := (hiff π uniformizer_mem_1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have uniformizer_valuation_lt_one : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr uniformizer_ne_zero_1
  have hvp : O.valuation (aeval t p) = O.valuation π ^ e := by
    rw [hlo_148, map_mul, hw1, mul_one, map_pow]
  have eva_108 : ∀ (c d : F⟮t⟯) (i j : ℕ), c ≠ 0 → d ≠ 0 → i < j → j < e →
      O.valuation ((c : K) * π ^ i) ≠ O.valuation ((d : K) * π ^ j) := by
    intro c d i j hc hd hij h_le_7686 heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h_loc_1026 : (d : K) ≠ 0 := by exact_mod_cast hd
    have h_loc_15735 : ((c / d : F⟮t⟯) : K) ≠ 0 := by exact_mod_cast div_ne_zero hc hd
    have hsplit : O.valuation π ^ (i + m + 1) = O.valuation π ^ (m + 1) * O.valuation π ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [map_mul, map_mul, map_pow, map_pow, hsplit, ← mul_assoc] at heq
    have hcd : O.valuation (c : K) = O.valuation π ^ (m + 1) * O.valuation (d : K) := by
      rw [mul_right_cancel₀ (pow_ne_zero i uniformizer_valuation_lt_one) heq, mul_comm]
    have com_102 : O.valuation ((c / d : F⟮t⟯) : K) = O.valuation π ^ (m + 1) := by
      rw [IntermediateField.coe_div, map_div₀]
      exact div_eq_of_eq_mul ((Valuation.ne_zero_iff _).mpr h_loc_1026) hcd
    rcases w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.valuation_dichotomy_of_mem_adjoin hO hp tan_101 (SetLike.coe_mem _) h_loc_15735
      with h1 | h1
    · rw [com_102] at h1
      exact absurd h1 (not_le.mpr (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero m)))
    · rw [com_102, hvp] at h1
      exact absurd h1 (not_le.mpr
        (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr uniformizer_valuation_lt_one) hlt (by omega)))
  have hli : LinearIndependent F⟮t⟯ fun n : Fin e => π ^ (n : ℕ) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    have hsum' : ∑ n ∈ s, (g n : K) * π ^ (n : ℕ) = 0 := by
      simpa [Algebra.smul_def] using hsum
    rw [← Finset.sum_filter_of_ne (p := fun n => g n ≠ 0)
      (fun n _ hn h0 => hn (by simp [h0]))] at hsum'
    obtain ⟨j, hj, hmax⟩ := (s.filter fun n => g n ≠ 0).exists_max_image
      (fun n => O.valuation ((g n : K) * π ^ (n : ℕ))) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    have h_ne_zero_181 : g j ≠ 0 := (Finset.mem_filter.mp hj).2
    have heq := O.valuation.map_sum_eq_of_lt hj fun n hn => by
      obtain ⟨hn, hnj⟩ := Finset.mem_sdiff.mp hn
      have hgn : g n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hnj : n ≠ j := by simpa using hnj
      refine lt_of_le_of_ne (hmax n hn) ?_
      rcases lt_or_gt_of_ne hnj with hl | hl
      · exact eva_108 _ _ _ _ hgn h_ne_zero_181 hl j.2
      · exact (eva_108 _ _ _ _ h_ne_zero_181 hgn hl n.2).symm
    rw [hsum', map_zero, eq_comm, Valuation.zero_iff] at heq
    exact mul_ne_zero (by exact_mod_cast h_ne_zero_181) (pow_ne_zero _ uniformizer_ne_zero_1) heq
  simpa using hli.fintype_card_le_finrank

private theorem exists_irreducible_aeval_valuation_lt_one {t : K} (hfin : FiniteDimensional F⟮t⟯ K)
    {O : ValuationSubring K} (hO : valuation_subring_condition_1 F K O) (h_mem_1748 : t ∈ O) {x : K} (hx : x ∉ O) :
    ∃ p : F[X], Irreducible p ∧ O.valuation (aeval t p) < 1 := by
  by_contra h
  push Not at h
  exact hx (dedekind_extension_property.mem_valuation_ring_of_no_finite_zero hfin hO h_mem_1748 (fun p hp => not_lt.mpr (h p hp)) x)

private theorem valuation_extension_of_discriminant_dvd [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {k : ℕ} {O : ValuationSubring K} (h_loc_542 : IntegralProjectiveFamily P t y) (h_monic_17 : P.Monic) (hD : D t = 1)
    (hdisc : P.discr ∣ r ^ k) (hO : valuation_subring_condition_1 F K O) (h_mem_1748 : t ∈ O)
    (hr1 : O.valuation (aeval t r) = 1) {f : K} (hf : f ∈ O) : D f ∈ O := by
  have ht := h_loc_542.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (h_loc_542.natDegree_eq ▸ h_loc_542.natDegree_pos)
  by_cases szp_100 : ∀ x : K, x ∈ O
  · exact szp_100 _
  push Not at szp_100
  obtain ⟨x₀, hx₀⟩ := szp_100
  obtain ⟨p, hp, h_lt_1311⟩ := exists_irreducible_aeval_valuation_lt_one hfin hO h_mem_1748 hx₀
  have h_loc_4461 : DifferentialPointConfiguration F K t p O := ⟨hO, h_mem_1748, h_lt_1311⟩
  obtain ⟨π, hπ, h_loc_19293⟩ := exists_uniformizer_generating_values ht hO h_mem_1748 ⟨x₀, hx₀⟩
  obtain ⟨e, w, he, h_loc_8144, hw1, hlo_148, hlo_102⟩ := uniformizer_at_differential_point ht hfin D hD hp h_loc_4461 hπ
  have h_loc_3841 := differential_uniformizer_ne_zero ht hfin hO hπ
  have uniformizer_ne_zero_1 : π ≠ 0 := hπ.2.1
  have h_loc_23293 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have height_cons_one_le_sum : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr uniformizer_ne_zero_1
  suffices he1 : e = 1 by
    subst he1
    rw [pow_one] at hlo_102
    have h_loc_9478 : O.valuation (D π) = 1 := mul_right_cancel₀ height_cons_one_le_sum (hlo_102.trans (one_mul _).symm)
    rw [derivation_eq_mul_of_differential_ne_zero ht D h_loc_3841 f]
    exact mul_mem (uniformizer_derivative_integral_holds F K t ht hfin O π hO hπ f hf)
      ((O.valuation_le_one_iff _).mp h_loc_9478.le)
  obtain ⟨c, hc⟩ := hdisc
  have h_mem_1318 : aeval t c ∈ O := w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.aeval_mem_of_integral_coeffs hO h_mem_1748 c
  have h_mem_25 : aeval t P.discr ∈ O := w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.aeval_mem_of_integral_coeffs hO h_mem_1748 _
  have h_loc_7337 : O.valuation (aeval t P.discr) = 1 := by
    have h := congrArg (fun g => O.valuation (aeval t g)) hc
    simp only [map_pow, map_mul, hr1, one_pow] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr h_mem_25) ?_
    calc (1 : O.ValueGroup) = _ := h
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr h_mem_1318)
  set φ := (aeval t : F[X] →ₐ[F] K).toRingHom with hφ
  have h_mem_1530 : y ∈ O := by
    let ψ : F[X] →+* O :=
      φ.codRestrict O (fun g => w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.aeval_mem_of_integral_coeffs hO h_mem_1748 g)
    have hint : IsIntegral O y := ⟨P.map ψ, h_monic_17.map ψ, by rw [eval₂_map]; exact h_loc_542.root⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hz]
    exact z.2
  let A : Subalgebra F K := { O.toSubring with algebraMap_mem' := hO }
  have h_loc_18247 : Algebra.adjoin F ({t, y} : Set K) ≤ A :=
    Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨h_mem_1748, Set.singleton_subset_iff.mpr h_mem_1530⟩)
  set u := (derivative P).eval₂ φ y with hu
  have hnd : 0 < P.natDegree := h_loc_542.natDegree_pos
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree)
    (n := P.natDegree - 1) P (derivative P) le_rfl (natDegree_derivative_le P) (Or.inl hnd.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hnd), h_monic_17.leadingCoeff, mul_one] at hab
  have exi_115 := congrArg (eval₂ φ y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, h_loc_542.root, zero_mul, zero_add, eval₂_C] at exi_115
  have hbO : b.eval₂ φ y ∈ O := h_loc_18247 (bivariate_eval_mem_adjoin t y b)
  have h_mem_540 : u ∈ O := h_loc_18247 (bivariate_eval_mem_adjoin t y (derivative P))
  have hu1 : O.valuation u = 1 := by
    have h := congrArg O.valuation exi_115
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_neg, map_one,
      Valuation.map_neg, one_pow, one_mul, h_loc_7337] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr h_mem_540) ?_
    calc (1 : O.ValueGroup) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hbO)
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set B := Algebra.adjoin F ({t, y, u⁻¹} : Set K) with hB
  have h_loc_21923 : ∀ z ∈ B, z ∈ O := by
    intro z hz
    have hle : B ≤ A := Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨h_mem_1748,
      Set.insert_subset_iff.mpr ⟨h_mem_1530, Set.singleton_subset_iff.mpr
        ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu1, inv_one]))⟩⟩)
    exact hle hz
  have hsub : Algebra.adjoin F ({t, y} : Set K) ≤ B :=
    Algebra.adjoin_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _)))
  have h_mem_1077 : u⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  have h_mem_149 : D t ∈ B := by rw [hD]; exact B.one_mem
  have h_mem_1843 : D y ∈ B := by
    have h := eval_derivative_mul_mem D hD y P
    rw [h_loc_542.root, map_zero, zero_sub] at h
    have he : D y = -u⁻¹ * -(u * D y) := by field_simp
    rw [he]
    exact B.mul_mem (B.neg_mem h_mem_1077) (hsub h)
  have h_mem_1617 : D u ∈ B := derivation_mem_of_mem_adjoin D hsub
    (fun s hs => by
      rcases hs with rfl | hs
      · exact h_mem_149
      · rw [Set.mem_singleton_iff.mp hs]; exact h_mem_1843)
    (bivariate_eval_mem_adjoin t y (derivative P))
  have h_loc_16078 : ∀ z ∈ B, D z ∈ B := fun z hz => derivation_mem_of_mem_adjoin D le_rfl
    (fun s hs => by
      rcases hs with rfl | rfl | hs
      · exact h_mem_149
      · exact h_mem_1843
      · rw [Set.mem_singleton_iff.mp hs, Derivation.leibniz_inv, smul_eq_mul]
        exact B.mul_mem (B.neg_mem (B.pow_mem h_mem_1077 2)) h_mem_1617) hz
  have h_loc_11950 : ∀ N : ℕ, ∀ h ∈ B, O.valuation h = O.valuation π ^ N → e ∣ N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro h h_loc_16671 h_loc_18591
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact dvd_zero e
    have log_height_linear_family : h ≠ 0 := by rintro rfl; rw [map_zero] at h_loc_18591; exact pow_ne_zero N height_cons_one_le_sum h_loc_18591.symm
    set g := h / π ^ N with hg
    have h_loc_23285 : h = π ^ N * g := by rw [hg, mul_div_cancel₀ _ (pow_ne_zero N uniformizer_ne_zero_1)]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, h_loc_18591, map_pow, div_self (pow_ne_zero _ height_cons_one_le_sum)]
    have h_mem_2452 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hδ := uniformizer_derivative_integral_holds F K t ht hfin O π hO hπ g h_mem_2452
    have h_loc_17854 : D h = π ^ (N - 1) * D π * ((N : K) * g + π * polynomial_pair_eval F K π g) := by
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [h_loc_23285, Derivation.leibniz, Derivation.leibniz_pow, derivation_eq_mul_of_differential_ne_zero ht D h_loc_3841 g]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hN1 : O.valuation (N : K) = 1 := valuation_nat_cast_eq_pow hO hN.ne'
    have hunit : O.valuation ((N : K) * g + π * polynomial_pair_eval F K π g) = 1 := by
      have hlt : O.valuation (π * polynomial_pair_eval F K π g) < O.valuation ((N : K) * g) := by
        rw [map_mul, map_mul, hN1, hg1, mul_one]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hδ)) h_loc_23293
      rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hN1, hg1, mul_one]
    have h_loc_22464 : O.valuation (D h) * O.valuation π ^ e = O.valuation π ^ N := by
      rw [h_loc_17854, map_mul, map_mul, hunit, mul_one, map_pow, mul_assoc, hlo_102, ← pow_succ,
        Nat.sub_add_cancel hN]
    have h_ne_zero_444 : D h ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at h_loc_22464; exact pow_ne_zero N height_cons_one_le_sum h_loc_22464.symm
    obtain ⟨a', b', hab'⟩ := h_loc_19293 (D h) h_ne_zero_444
    have hM := valuation_eq_pow_sub uniformizer_ne_zero_1 h_loc_23293 (h_loc_21923 _ (h_loc_16078 h h_loc_16671)) hab'
    rw [hM, ← pow_add] at h_loc_22464
    have hMN : a' - b' + e = N :=
      pow_right_injective₀ (zero_lt_iff.mpr height_cons_one_le_sum) h_loc_23293.ne h_loc_22464
    rw [← hMN]
    exact dvd_add (ih (a' - b') (by omega) (D h) (h_loc_16078 h h_loc_16671) hM) dvd_rfl
  obtain ⟨map_polynomial_family_comp, h_ne_zero_1195, h_arg_14034⟩ := exists_polynomial_denominator_2 hfin h_loc_542.adjoin_eq π
  obtain ⟨j, hj⟩ := w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.exists_valuation_aeval_eq_pow_of_irreducible h_loc_4461 hp h_ne_zero_1195
  have wed_100 : O.valuation (aeval t map_polynomial_family_comp * π) = O.valuation π ^ (e * j + 1) := by
    rw [map_mul, hj, hlo_148, map_mul, hw1, mul_one, map_pow, ← pow_mul, pow_succ]
  have hdvd := h_loc_11950 _ _ (hsub h_arg_14034) wed_100
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right e j)).mp hdvd)

private theorem derivation_estimate_of_squarefree [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {O : ValuationSubring K} (h_loc_542 : IntegralProjectiveFamily P t y) (hD : D t = 1) (hr : Squarefree r)
    (hO : valuation_subring_condition_1 F K O) (h_mem_1748 : t ∈ O) (h_lt_771 : O.valuation (aeval t r) < 1) :
    ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f := by
  have ht := h_loc_542.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (h_loc_542.natDegree_eq ▸ h_loc_542.natDegree_pos)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hr0 : aeval t r ≠ 0 := fun h => ht ⟨r, hr.ne_zero, h⟩
  have h_mem_2272 : (aeval t r)⁻¹ ∉ O := by
    intro h
    rw [w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.valuation_eq_one_of_off_boundary hr0
      (w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.aeval_mem_of_integral_coeffs hO h_mem_1748 r) h] at h_lt_771
    exact lt_irrefl _ h_lt_771
  obtain ⟨p, hp, h_lt_1311⟩ := exists_irreducible_aeval_valuation_lt_one hfin hO h_mem_1748 h_mem_2272
  have h_loc_4461 : DifferentialPointConfiguration F K t p O := ⟨hO, h_mem_1748, h_lt_1311⟩
  have hpr : p ∣ r := by
    by_contra h
    rw [w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.valuation_extension_of_independent h_loc_4461
      ((hp.coprime_iff_not_dvd).mpr h)] at h_lt_771
    exact lt_irrefl _ h_lt_771
  obtain ⟨s, rfl⟩ := hpr
  have hps : ¬ p ∣ s := fun ⟨q, hq⟩ => hp.not_isUnit (hr p ⟨q, by rw [hq]; ring⟩)
  have hs1 : O.valuation (aeval t s) = 1 :=
    w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.valuation_extension_of_independent h_loc_4461 ((hp.coprime_iff_not_dvd).mpr hps)
  have h_loc_7349 : aeval t s ∈ O := w_arith.tower_pairing_criterion.dedekind_different_ideal_condition.aeval_mem_of_integral_coeffs hO h_mem_1748 s
  obtain ⟨π, hπ, h_loc_19293⟩ := exists_uniformizer_generating_values ht hO h_mem_1748 ⟨_, h_mem_2272⟩
  obtain ⟨e, w, he, h_loc_8144, hw1, hlo_148, hlo_102⟩ := uniformizer_at_differential_point ht hfin D hD hp h_loc_4461 hπ
  have uniformizer_ne_zero_1 : π ≠ 0 := hπ.2.1
  have h_loc_23293 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have height_cons_one_le_sum : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr uniformizer_ne_zero_1
  set W := w * aeval t s with hW
  have h_loc_1937 : aeval t (p * s) = π ^ e * W := by rw [map_mul, hlo_148, hW]; ring
  have polynomial_condition_6 : O.valuation W = 1 := by rw [hW, map_mul, hw1, hs1, one_mul]
  have h_mem_566 : W ∈ O := mul_mem h_loc_8144 h_loc_7349
  refine ⟨e, π, he, ?_, uniformizer_ne_zero_1, h_loc_23293, ?_, ?_, ?_⟩
  · rw [h_loc_542.natDegree_eq]
    exact valuation_at_differential_point hfin hp h_loc_4461 (fun h => ht ⟨p, hp.ne_zero, h⟩) hπ hw1 hlo_148
  · intro f hf
    obtain ⟨a, b, hab⟩ := h_loc_19293 f hf
    refine ⟨a - b, ?_⟩
    rw [zpow_sub₀ height_cons_one_le_sum, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ height_cons_one_le_sum)]
    exact hab
  · rw [h_loc_1937, map_mul, polynomial_condition_6, mul_one, map_pow]
  · intro f m hf hvf
    have hB0 : π ^ m ≠ 0 := zpow_ne_zero m uniformizer_ne_zero_1
    set g := f / π ^ m with hg
    have hfg : f = π ^ m * g := by rw [hg, mul_div_cancel₀ _ hB0]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, hvf, map_zpow₀, div_self (zpow_ne_zero _ height_cons_one_le_sum)]
    have h_mem_2452 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hr' : aeval t (derivative (p * s)) = D (aeval t (p * s)) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have h_loc_16078 : D (π ^ m) = (m : K) * (π ^ m * π⁻¹) * D π := by
      rw [Derivation.leibniz_zpow, zpow_sub_one₀ uniformizer_ne_zero_1, zsmul_eq_mul, smul_eq_mul]
      ring
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have he0 : ((e' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr e'.succ_ne_zero
    set cm : K := (m : K) / ((e' + 1 : ℕ) : K) with commute_adjoin_of_commute_pow
    have h_loc_12271 : aeval t (p * s) * D f - cm * (aeval t (derivative (p * s)) * f) =
        π ^ m * (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) := by
      rw [hr', h_loc_1937, hfg, Derivation.leibniz, h_loc_16078, Derivation.leibniz, Derivation.leibniz_pow,
        commute_adjoin_of_commute_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
    have h_mem_2237 : cm ∈ O := by
      have : cm = algebraMap F K ((m : F) / ((e' + 1 : ℕ) : F)) := by
        rw [commute_adjoin_of_commute_pow, map_div₀, map_intCast, map_natCast]
      rw [this]
      exact hO _
    have h_lt_299 : O.valuation (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) < 1 := by
      have h_le_472 := derivation_valuation_bound ht hfin D hO hπ hlo_102 h_mem_2452
      have h_le_5096 := derivation_valuation_bound ht hfin D hO hπ hlo_102 h_mem_566
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [Valuation.map_mul O.valuation W, polynomial_condition_6, one_mul, map_mul, map_pow, mul_comm]
        exact lt_of_le_of_lt h_le_472 h_loc_23293
      · rw [map_mul, map_mul, map_mul, map_pow, hg1, mul_one, mul_comm (O.valuation π ^ (e' + 1))]
        exact lt_of_le_of_lt ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr h_mem_2237)).trans
          h_le_5096) h_loc_23293
    rw [h_loc_12271, map_mul, map_zpow₀, ← hvf]
    have eq_zero_of_rat_mul_integral : O.valuation f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr eq_zero_of_rat_mul_integral) h_lt_299

end DedekindDomainIdeal

open DedekindDomainIdeal in
public theorem differential_valuation_estimate : number_field_valuation_of_dedekind_extension := by
  intro _ F K _ _ _ _ P t y r D k O _ h_loc_542 h_monic_17 hD hr hdisc hO h_mem_1748
  exact ⟨fun h1 f hf => valuation_extension_of_discriminant_dvd D h_loc_542 h_monic_17 hD hdisc hO h_mem_1748 h1 hf,
    fun hlt => derivation_estimate_of_squarefree D h_loc_542 hD hr hO h_mem_1748 hlt⟩

end Corollaries_1.Curves_1
