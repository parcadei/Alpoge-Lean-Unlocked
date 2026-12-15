module
public import P.LevelLeOfParameterSubset_M89751
import P.CoefficientHeightMonomialLe_M81379
import P.PolynomialSizeSumLe_M91104

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.polynomial_submodule_integrality_condition w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

namespace valuation_extension_polynomial_height_condition

theorem bounded_of_lift {σ : Type} {e e' : ℕ} (h : e ≤ e') {P : MvPolynomial σ ℤ} (hP : Bounded_1 e P) :
    Bounded_1 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_of_variable_or_constant {σ : Type} (e : ℕ) : Bounded_1 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_one (σ := σ)
  unfold w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height at h
  rw [h]
  exact Nat.one_le_two_pow

theorem mv_polynomial_mul_bounded_add {σ : Type} {e e' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 e P)
    (hQ : Bounded_1 e' Q) : Bounded_1 (e + e') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have h := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_mul_le P Q
  unfold w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height at h
  exact h.trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 e e').symm)

theorem bounded_pow_1 {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 e P) (k : ℕ) :
    Bounded_1 (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  have h := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_pow_le P k
  unfold w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height at h
  refine h.trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)
  rw [← pow_mul, mul_comm]

theorem bounded_nat_smul {σ : Type} {e f m : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 e P) (hm : m ≤ 2 ^ f) :
    Bounded_1 (f + e) (m • P) := by
  classical
  refine ⟨(totalDegree_smul_le _ _).trans (hP.1.trans (Nat.le_add_left _ _)), ?_⟩
  have h₁ : ∑ u ∈ (m • P).support, ((m • P).coeff u).natAbs =
      ∑ u ∈ (m • P).support, m * (P.coeff u).natAbs :=
    Finset.sum_congr rfl fun u _ => by
      rw [coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rw [h₁]
  calc ∑ u ∈ (m • P).support, m * (P.coeff u).natAbs
      ≤ ∑ u ∈ P.support, m * (P.coeff u).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg support_smul fun _ _ _ => Nat.zero_le _
    _ = m * ∑ u ∈ P.support, (P.coeff u).natAbs := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 ^ f * 2 ^ e := Nat.mul_le_mul hm hP.2
    _ = 2 ^ (f + e) := (pow_add 2 f e).symm

theorem bounded_coeff_option_equiv_left {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : Bounded_1 g H) (k : ℕ) : Bounded_1 g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Set.InjOn (Finsupp.optionElim k)
      (((optionEquivLeft ℤ σ H).coeff k).support : Set (σ →₀ ℕ)) := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (H.coeff (Finsupp.optionElim k m)).natAbs :=
        Finset.sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k), (H.coeff n).natAbs :=
        by rw [Finset.sum_image hinj]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

theorem eval_two_option_equiv_left_eq_aeval_1 {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem aeval_ne_zero_of_independent_vars {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem bounded_iterated_derivative_coeff {σ : Type} {h : ℕ} {P : Polynomial (MvPolynomial σ ℤ)}
    (exists_weighted_homogeneous_monic_relation : P.natDegree ≤ h) (hP : ∀ k, Bounded_1 h (P.coeff k)) (j k : ℕ) :
    Bounded_1 (h * h + h) ((Polynomial.derivative^[j] P).coeff k) := by
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hk : k + j ≤ h
  · refine bounded_nat_smul (hP _) ?_
    calc (k + j).descFactorial j ≤ (k + j) ^ j := Nat.descFactorial_le_pow _ _
      _ ≤ (2 ^ h) ^ j := Nat.pow_le_pow_left (hk.trans Nat.lt_two_pow_self.le) _
      _ = 2 ^ (h * j) := (pow_mul 2 h j).symm
      _ ≤ 2 ^ (h * h) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
    exact ⟨by simp, by simp⟩

theorem integral_normalization_derivative_ne_zero {R K : Type} [CommRing R] [Field K] [CharZero K] (f : R →+* K)
    {Q : Polynomial R} (hd : 1 ≤ Q.natDegree) (hl : f Q.leadingCoeff ≠ 0) {x : K}
    (hx : Q.derivative.eval₂ f x ≠ 0) :
    Q.integralNormalization.derivative.eval₂ f (f Q.leadingCoeff * x) ≠ 0 := by
  set c := f Q.leadingCoeff
  have key : (Q.integralNormalization.map f).comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C (c ^ (Q.natDegree - 1)) * Q.map f := by
    apply Polynomial.funext
    intro r
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_map,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
    exact Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd f r
  have has_deriv_at_radial_eval := congrArg (fun p => (Polynomial.derivative p).eval x) key
  simp only [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, zero_mul, zero_add, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.derivative_map, Polynomial.eval_map] at has_deriv_at_radial_eval
  intro h0
  rw [h0, mul_zero] at has_deriv_at_radial_eval
  exact mul_ne_zero (pow_ne_zero _ hl) hx has_deriv_at_radial_eval.symm

theorem alg_hom_ext_on_generators {K A : Type} [Field K] [CharZero K] [Field A] {s : ℕ} {w : Fin s → K}
    (hw : gen w = ⊤) {φ ψ : K →+* A} (h : ∀ l, φ (w l) = ψ (w l)) : φ = ψ := by
  ext x
  have hx : x ∈ gen w := hw ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | algebraMap q => rw [eq_ratCast (algebraMap ℚ K) q, map_ratCast, map_ratCast]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem finrank_bound_of_separating_family {K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) (A : Type) [Field A]
    [Algebra F A] [Fintype (K →ₐ[F] A)] {s : ℕ} {w : Fin s → K} (hw : gen w = ⊤) (g : ℕ)
    (Q : Fin s → Polynomial A) (h_ne_zero_368 : ∀ l, Q l ≠ 0) (h_loc_7783 : ∀ l, (Q l).natDegree ≤ g)
    (scaled_root_bound : ∀ (φ : K →ₐ[F] A) l, (Q l).IsRoot (φ (w l))) : Fintype.card (K →ₐ[F] A) ≤ g ^ s := by
  classical
  have hinj : Set.InjOn (fun φ : K →ₐ[F] A => fun l => φ (w l)) (Finset.univ : Finset (K →ₐ[F] A)) := by
    intro φ _ ψ _ h
    exact AlgHom.coe_ringHom_injective (alg_hom_ext_on_generators hw fun l => congrFun h l)
  have hmaps : ∀ φ ∈ (Finset.univ : Finset (K →ₐ[F] A)),
      (fun l => φ (w l)) ∈ Fintype.piFinset fun l => (Q l).roots.toFinset := by
    intro φ _
    rw [Fintype.mem_piFinset]
    intro l
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (h_ne_zero_368 l)]
    exact scaled_root_bound φ l
  calc Fintype.card (K →ₐ[F] A) = (Finset.univ : Finset (K →ₐ[F] A)).card := rfl
    _ ≤ (Fintype.piFinset fun l => (Q l).roots.toFinset).card :=
        Finset.card_le_card_of_injOn _ (fun φ hφ => hmaps φ hφ) hinj
    _ = ∏ l, (Q l).roots.toFinset.card := Fintype.card_piFinset _
    _ ≤ ∏ _l : Fin s, g := Finset.prod_le_prod' fun l _ =>
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (h_loc_7783 l))
    _ = g ^ s := by simp

theorem exists_primitive_polynomial_presentation {K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) [FiniteDimensional F K]
    {s : ℕ} {w : Fin s → K} (hw : gen w = ⊤) (E : ℕ)
    (hE : Fintype.card (K →ₐ[F] AlgebraicClosure K) ≤ E) :
    ∃ c : ℕ, c ≤ s * E ^ 2 ∧ IntermediateField.adjoin F {∑ l : Fin s, (c : K) ^ (l : ℕ) * w l} = ⊤ := by
  classical
  let H := K →ₐ[F] AlgebraicClosure K
  let R : H × H → Polynomial (AlgebraicClosure K) := fun p =>
    ∑ l : Fin s, Polynomial.C (p.1 (w l) - p.2 (w l)) * Polynomial.X ^ (l : ℕ)
  have hlo_118 : ∀ p : H × H, p.1 ≠ p.2 → R p ≠ 0 := by
    intro p hp h0
    apply hp
    apply AlgHom.coe_ringHom_injective
    refine alg_hom_ext_on_generators hw fun l => ?_
    have h1 := congrArg (fun q => Polynomial.coeff q (l : ℕ)) h0
    simp only [R, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single l (fun b _ hb => if_neg fun h => hb (Fin.ext h.symm)) (by simp)] at h1
    simpa [sub_eq_zero] using h1
  have h_loc_13445 : ∀ p, (R p).natDegree ≤ s := fun p => Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans l.2.le
  have h_loc_24017 : ∀ (p : H × H) (c : ℕ), (R p).eval (c : AlgebraicClosure K) =
      p.1 (∑ l : Fin s, (c : K) ^ (l : ℕ) * w l) - p.2 (∑ l : Fin s, (c : K) ^ (l : ℕ) * w l) := by
    intro p c
    simp only [R, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_sum, map_mul, map_pow, map_natCast, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let encard_bounded_polynomial_pairs_le := (Finset.univ : Finset (H × H)).filter fun p => p.1 ≠ p.2
  let reduction_of_canonical_height_hypotheses : H × H → Finset ℕ := fun p =>
    (Finset.range (s * E ^ 2 + 1)).filter fun c => (R p).eval (c : AlgebraicClosure K) = 0
  have h_loc_9509 : ∀ p ∈ encard_bounded_polynomial_pairs_le, (reduction_of_canonical_height_hypotheses p).card ≤ s := by
    intro p hp
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    calc (reduction_of_canonical_height_hypotheses p).card ≤ (R p).roots.toFinset.card :=
          Finset.card_le_card_of_injOn (fun c : ℕ => (c : AlgebraicClosure K))
            (fun c hc => by
              rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hlo_118 p hp')]
              exact (Finset.mem_filter.1 hc).2)
            (fun a _ b _ h => Nat.cast_injective h)
      _ ≤ (R p).natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
      _ ≤ s := h_loc_13445 p
  have hU : (encard_bounded_polynomial_pairs_le.biUnion reduction_of_canonical_height_hypotheses).card < (Finset.range (s * E ^ 2 + 1)).card := by
    rw [Finset.card_range]
    calc (encard_bounded_polynomial_pairs_le.biUnion reduction_of_canonical_height_hypotheses).card ≤ ∑ p ∈ encard_bounded_polynomial_pairs_le, (reduction_of_canonical_height_hypotheses p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ encard_bounded_polynomial_pairs_le, s := Finset.sum_le_sum h_loc_9509
      _ = encard_bounded_polynomial_pairs_le.card * s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card (H × H) * s := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ ≤ E ^ 2 * s := Nat.mul_le_mul_right _ (by rw [Fintype.card_prod, sq]; exact Nat.mul_le_mul hE hE)
      _ < s * E ^ 2 + 1 := by rw [mul_comm]; exact Nat.lt_succ_self _
  obtain ⟨c, hc, hcU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨c, Nat.lt_succ_iff.1 (Finset.mem_range.1 hc), ?_⟩
  rw [Field.primitive_element_iff_algHom_eq_of_eval' F (AlgebraicClosure K) fun x => IsAlgClosed.splits _]
  intro φ ψ hφψ
  simp only at hφψ
  by_contra eva_108
  apply hcU
  rw [Finset.mem_biUnion]
  refine ⟨(φ, ψ), Finset.mem_filter.2 ⟨Finset.mem_univ _, eva_108⟩, Finset.mem_filter.2 ⟨hc, ?_⟩⟩
  rw [h_loc_24017]
  exact sub_eq_zero.2 hφψ

theorem moment_bound_of_distinct {a g s c : ℕ} (hs : s ≤ a) (hc : c ≤ s * (g ^ s) ^ 2) :
    s * (c + 1) ^ s ≤ 2 ^ (a + g + 2) ^ 16 := by
  generalize hB : a + g + 2 = B
  have submodule_independence : 2 ≤ B := by omega
  have hsB : s ≤ B := by omega
  have hgB : g ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have h1 : c ≤ B ^ (2 * B + 1) := by
    calc c ≤ s * (g ^ s) ^ 2 := hc
      _ ≤ B * (B ^ B) ^ 2 := Nat.mul_le_mul hsB
          (Nat.pow_le_pow_left ((Nat.pow_le_pow_left hgB s).trans (Nat.pow_le_pow_right hB1 hsB)) 2)
      _ = B ^ (2 * B + 1) := by ring
  have h2 : c + 1 ≤ B ^ (2 * B + 2) := by
    have he : B ^ (2 * B + 2) = B * B ^ (2 * B + 1) := by ring
    have hp : 1 ≤ B ^ (2 * B + 1) := Nat.one_le_pow _ _ (by omega)
    rw [he]
    nlinarith
  have h3 : s * (c + 1) ^ s ≤ B ^ (1 + (2 * B + 2) * B) := by
    calc s * (c + 1) ^ s ≤ B * (B ^ (2 * B + 2)) ^ B :=
          Nat.mul_le_mul hsB ((Nat.pow_le_pow_left h2 s).trans
            (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hsB))
      _ = B ^ (1 + (2 * B + 2) * B) := by rw [← pow_mul, ← pow_succ', add_comm]
  have h4 : B ^ (1 + (2 * B + 2) * B) ≤ 2 ^ (B * (1 + (2 * B + 2) * B)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have h5 : B * (1 + (2 * B + 2) * B) ≤ B ^ 16 := by
    have abv_100 : B * (1 + (2 * B + 2) * B) ≤ 5 * B ^ 3 := by
      have hr : B * (1 + (2 * B + 2) * B) = 2 * B ^ 3 + 2 * B ^ 2 + B ^ 1 := by ring
      have hb1 : B ^ 1 ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by norm_num)
      have hb2 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by norm_num)
      omega
    have h7 : 5 ≤ B ^ 13 := le_trans (by norm_num) (Nat.pow_le_pow_left submodule_independence 13)
    have h_loc_9582 : 5 * B ^ 3 ≤ B ^ 16 := by
      calc 5 * B ^ 3 ≤ B ^ 13 * B ^ 3 := Nat.mul_le_mul_right _ h7
        _ = B ^ 16 := by rw [← pow_add]
    exact abv_100.trans h_loc_9582
  exact h3.trans (h4.trans (Nat.pow_le_pow_right (by norm_num) h5))

end valuation_extension_polynomial_height_condition

theorem polynomial_height_condition_holds : valuation_extension_polynomial_height_condition := by
  intro a G G' exists_square_parameter_configuration g K _ _ n z hlo_136
  classical
  have hT := exists_square_parameter_configuration.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := hlo_136
  have hind : AlgebraicIndependent ℚ z := hz.1
  have law := hT.field K n z hz hn
  have am := hT.alg_size_arithmetic ⟨K, Fin n, z, hind⟩
  let F : IntermediateField ℚ K := gen z
  let irreducibility_scalar : Fin n → F := fun i => ⟨z i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let arithmetic_parameter_bound_3 : MvPolynomial (Fin n) ℤ →+* F := (aeval irreducibility_scalar).toRingHom
  let f : MvPolynomial (Fin n) ℤ →+* K := (aeval z).toRingHom
  have hcomp : (algebraMap F K).comp arithmetic_parameter_bound_3 = f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [arithmetic_parameter_bound_3, f]
    · intro i
      simp [arithmetic_parameter_bound_3, irreducibility_scalar, f]
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun q hq => by
    by_contra tan_101
    exact valuation_extension_polynomial_height_condition.aeval_ne_zero_of_independent_vars hind tan_101 hq
  have h_inj_66 : Function.Injective arithmetic_parameter_bound_3 := by
    intro q q' h
    apply hf
    rw [← hcomp, RingHom.comp_apply, RingHom.comp_apply, h]
  have hrel : ∀ l, ∃ P : Polynomial (MvPolynomial (Fin n) ℤ), P ≠ 0 ∧ P.natDegree ≤ g ∧
      P.eval₂ ((algebraMap F K).comp arithmetic_parameter_bound_3) (w l) = 0 := by
    intro l
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_analytic_40⟩ := hw l
    refine ⟨optionEquivLeft ℤ (Fin n) H, (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin n)).injective).2 h_ne_zero_173, ?_, ?_⟩
    · rw [natDegree_optionEquivLeft]
      exact (degreeOf_le_totalDegree H none).trans h_loc_24104.1
    · rw [hcomp, valuation_extension_polynomial_height_condition.eval_two_option_equiv_left_eq_aeval_1]
      exact h_analytic_40
  choose P hP0 h_loc_13041 hPe using hrel
  have hint : ∀ l, IsIntegral F (w l) := fun l =>
    (show IsAlgebraic F (w l) from ⟨(P l).map arithmetic_parameter_bound_3, (Polynomial.map_ne_zero_iff h_inj_66).2 (hP0 l), by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hPe l⟩).isIntegral
  have h_loc_10318 : IntermediateField.adjoin F (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : gen w ≤ (IntermediateField.adjoin F (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin F (Set.range w))
    exact h1 (by rw [hgen]; exact IntermediateField.mem_top)
  haveI : FiniteDimensional F (IntermediateField.adjoin F (Set.range w)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨l, rfl⟩; exact hint l)
  haveI : FiniteDimensional F K :=
    ((IntermediateField.equivOfEq h_loc_10318).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  have hE : Fintype.card (K →ₐ[F] AlgebraicClosure K) ≤ g ^ s := by
    refine valuation_extension_polynomial_height_condition.finrank_bound_of_separating_family F (AlgebraicClosure K) hgen g
      (fun l => (P l).map ((algebraMap F (AlgebraicClosure K)).comp arithmetic_parameter_bound_3))
      (fun l => (Polynomial.map_ne_zero_iff (f := (algebraMap F (AlgebraicClosure K)).comp arithmetic_parameter_bound_3)
        (by rw [RingHom.coe_comp]; exact (RingHom.injective _).comp h_inj_66)).2 (hP0 l))
      (fun l => Polynomial.natDegree_map_le.trans (h_loc_13041 l)) fun φ l => ?_
    have h1 := congrArg (φ : K →+* AlgebraicClosure K) (hPe l)
    rw [Polynomial.hom_eval₂, map_zero, ← RingHom.comp_assoc, AlgHom.comp_algebraMap] at h1
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact h1
  obtain ⟨c, hc, hprim⟩ := valuation_extension_polynomial_height_condition.exists_primitive_polynomial_presentation F hgen (g ^ s) hE
  set y₀ := ∑ l : Fin s, (c : K) ^ (l : ℕ) * w l
  have hg2 : (a + g + 2) ^ 16 ≤ G^[2] g := by
    show _ ≤ G (G g)
    calc (a + g + 2) ^ 16 = ((a + g + 2) ^ 4) ^ 4 := by rw [← pow_mul]
      _ ≤ (a + G g + 2) ^ 4 := Nat.pow_le_pow_left ((hT.scaled_span_pow_mul_mem g).trans (by omega)) 4
      _ ≤ G (G g) := hT.scaled_span_pow_mul_mem (G g)
  have hsum : s * (c + 1) ^ s ≤ 2 ^ G^[2] g :=
    (valuation_extension_polynomial_height_condition.moment_bound_of_distinct hs hc).trans (Nat.pow_le_pow_right (by norm_num) hg2)
  let form : MvPolynomial (Fin s) ℤ := ∑ l : Fin s, monomial (Finsupp.single l 1) ((c : ℤ) ^ (l : ℕ))
  have h_loc_21363 : aeval w form = y₀ := by
    simp [form, y₀, aeval_monomial, Finsupp.prod_single_index]
  have complex_function_pairing : Bounded_1 (G^[2] g) form := by
    refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_), ?_⟩
    · refine (totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_single_index rfl]
      have := hT.add_le_iterate_succ_of_le_iterate_2 2 g
      show 1 ≤ _
      omega
    · have h := Pol_100.alg_size_arithmetic_closure.polynomial_size_sum_le_1 Finset.univ
        (fun l : Fin s => monomial (Finsupp.single l 1) ((c : ℤ) ^ (l : ℕ)))
      simp only [Pol_100.alg_size_arithmetic_closure.polynomial_size_monomial_le] at h
      show Pol_100.alg_size_arithmetic_closure.iterated_polynomial_size form ≤ _
      refine h.trans (le_trans ?_ hsum)
      calc ∑ l : Fin s, ((c : ℤ) ^ (l : ℕ)).natAbs ≤ ∑ _l : Fin s, (c + 1) ^ s :=
            Finset.sum_le_sum fun l _ => by
              rw [Int.natAbs_pow, Int.natAbs_natCast]
              exact (Nat.pow_le_pow_left (Nat.le_succ c) _).trans (Nat.pow_le_pow_right (Nat.succ_pos c) l.2.le)
        _ = s * (c + 1) ^ s := by simp
  have hq : Quo_100 (G^[2] g) w y₀ :=
    ⟨form, 1, complex_function_pairing, valuation_extension_polynomial_height_condition.bounded_of_variable_or_constant _, by simp, by rw [map_one, one_mul, h_loc_21363]⟩
  have hcard : Fintype.card (Fin s) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    exact hs.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))
  have hy₀ : Alg_102 (G^[3] g) z y₀ :=
    law.quot (G^[2] g) (Fin s) w y₀ hcard (fun l => alg_111 (hT.le_iterate_of_growth 2 g) (hw l)) hq
  obtain ⟨H₀, h_loc_107, h_arg_7313, h_arg_246⟩ := hy₀
  set P₀ := optionEquivLeft ℤ (Fin n) H₀ with h_arg_3693
  have hP₀ : P₀ ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin n)).injective).2 h_loc_107
  have h_loc_6242 : P₀.eval₂ f y₀ = 0 := by
    rw [h_arg_3693, valuation_extension_polynomial_height_condition.eval_two_option_equiv_left_eq_aeval_1]
    exact h_arg_246
  have h_le_8331 : P₀.natDegree ≤ G^[3] g := by
    rw [h_arg_3693, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H₀ none).trans h_arg_7313.1
  have h_ne_zero_605 : P₀.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).2 hP₀
  have scaled_root_bound : (P₀.map f).IsRoot y₀ := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact h_loc_6242
  set m := (P₀.map f).rootMultiplicity y₀
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos h_ne_zero_605).2 scaled_root_bound
  set Q := Polynomial.derivative^[m - 1] P₀
  have is_unit_of_matrix_base_change : ∀ j, (Polynomial.derivative^[j] P₀).map f = Polynomial.derivative^[j] (P₀.map f) :=
    fun j => (Polynomial.iterate_derivative_map P₀ f j).symm
  have hei_109 := (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative h_ne_zero_605).1 (by omega : m - 1 < m)
  have hQe : Q.eval₂ f y₀ = 0 := by
    have h1 := hei_109 (m - 1) le_rfl
    rw [← is_unit_of_matrix_base_change, Polynomial.IsRoot, Polynomial.eval_map] at h1
    exact h1
  have h_ne_zero_301 : Q.derivative.eval₂ f y₀ ≠ 0 := by
    intro h0
    have szp_100 : ∀ j ≤ m, (Polynomial.derivative^[j] (P₀.map f)).IsRoot y₀ := by
      intro j hj
      rcases Nat.lt_or_ge j m with hj' | hj'
      · exact hei_109 j (by omega)
      · have hjm : j = m - 1 + 1 := by omega
        rw [hjm, Function.iterate_succ_apply', ← is_unit_of_matrix_base_change, Polynomial.derivative_map, Polynomial.IsRoot,
          Polynomial.eval_map]
        exact h0
    exact lt_irrefl m ((Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative h_ne_zero_605).2 szp_100)
  have h_ne_zero_368 : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.derivative_zero, Polynomial.eval₂_zero] at h_ne_zero_301
    exact h_ne_zero_301 rfl
  have h_le_171 : 1 ≤ Q.natDegree := by
    by_contra hlt
    rw [Polynomial.derivative_of_natDegree_zero (by omega), Polynomial.eval₂_zero] at h_ne_zero_301
    exact h_ne_zero_301 rfl
  have h_loc_7783 : Q.natDegree ≤ G^[3] g := (Polynomial.natDegree_iterate_derivative P₀ (m - 1)).trans (by omega)
  set e := G^[3] g * G^[3] g + G^[3] g with he
  have hQb : ∀ k, Bounded_1 e (Q.coeff k) :=
    valuation_extension_polynomial_height_condition.bounded_iterated_derivative_coeff h_le_8331 (valuation_extension_polynomial_height_condition.bounded_coeff_option_equiv_left h_arg_7313) (m - 1)
  have hl : f Q.leadingCoeff ≠ 0 :=
    valuation_extension_polynomial_height_condition.aeval_ne_zero_of_independent_vars hind (Polynomial.leadingCoeff_ne_zero.2 h_ne_zero_368)
  have hte : G^[3] g ≤ e := by rw [he]; exact Nat.le_add_left _ _
  have h_lt_1240 : e ≤ G^[4] g := by
    have h4 : 4 * (G^[3] g * G^[3] g + G^[3] g + G^[3] g + 1) ≤ G^[4] g :=
      hT.add_mul_le_iterate (i := 3) (b := g) (by omega) (by omega)
    rw [he]
    linarith
  have h_le_2983 : e * e ≤ G^[5] g := by
    have h5 : 4 * (e * e + e + e + 1) ≤ G^[5] g := hT.add_mul_le_iterate (i := 4) (b := g) (by omega) (by omega)
    linarith
  have h3 := hT.add_le_iterate_succ_of_le_iterate_2 3 g
  have h_le_210 : G (G^[5] g) ≤ G' g := (exists_square_parameter_configuration.le (i := 6) (by norm_num) le_rfl : G^[6] g ≤ G' g)
  have h_loc_13771 : e * e ≤ G' g := h_le_2983.trans ((hT.le_iterate_of_growth 1 _).trans h_le_210)
  set W := Q.integralNormalization with h_loc_14994
  have h_loc_23711 : W.Monic := Polynomial.monic_integralNormalization h_ne_zero_368
  have h_le_6269 : height_polynomial_bound (e * e) W := by
    refine ⟨?_, fun k => ?_⟩
    · rw [h_loc_14994, Polynomial.natDegree_integralNormalization]
      exact h_loc_7783.trans (hte.trans (Nat.le_mul_self e))
    · rw [h_loc_14994, Polynomial.integralNormalization_coeff]
      split_ifs
      · exact valuation_extension_polynomial_height_condition.bounded_of_variable_or_constant _
      · have h := valuation_extension_polynomial_height_condition.mv_polynomial_mul_bounded_add (hQb k) (valuation_extension_polynomial_height_condition.bounded_pow_1 (hQb Q.natDegree) (Q.natDegree - 1 - k))
        refine valuation_extension_polynomial_height_condition.bounded_of_lift ?_ h
        have ht : (Q.natDegree - 1 - k) + 1 ≤ e := by omega
        calc e + (Q.natDegree - 1 - k) * e = ((Q.natDegree - 1 - k) + 1) * e := by ring
          _ ≤ e * e := Nat.mul_le_mul_right e ht
  refine ⟨f Q.leadingCoeff * y₀, W, ⟨h_loc_23711, ?_, ?_, ?_⟩,
    ⟨h_le_6269.1.trans h_loc_13771, fun k => valuation_extension_polynomial_height_condition.bounded_of_lift h_loc_13771 (h_le_6269.2 k)⟩, ?_⟩
  · show W.eval₂ f (f Q.leadingCoeff * y₀) = 0
    rw [h_loc_14994, Polynomial.integralNormalization_eval₂_leadingCoeff_mul h_le_171, hQe, mul_zero]
  · show W.derivative.eval₂ f (f Q.leadingCoeff * y₀) ≠ 0
    exact valuation_extension_polynomial_height_condition.integral_normalization_derivative_ne_zero f h_le_171 hl h_ne_zero_301
  · set L := gen fun o : Option (Fin n) => o.elim (f Q.leadingCoeff * y₀) z
    have h_mem_2075 : ∀ i, z i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩
    have hyL : f Q.leadingCoeff * y₀ ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    have local_measure_eq : F ≤ L := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact h_mem_2075 i)
    have h_loc_20849 : f Q.leadingCoeff ∈ F := by
      rw [← hcomp, RingHom.comp_apply]
      exact (arithmetic_parameter_bound_3 Q.leadingCoeff).2
    have h_loc_1665 : y₀ ∈ L := by
      have h1 : y₀ = (f Q.leadingCoeff * y₀) / f Q.leadingCoeff := by field_simp
      rw [h1]
      exact div_mem hyL (local_measure_eq h_loc_20849)
    rw [eq_top_iff]
    intro x h_ne_58
    clear h_ne_58
    have hx : x ∈ IntermediateField.adjoin F {y₀} := by
      rw [hprim]
      exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact h_loc_1665
    | algebraMap r => exact local_measure_eq r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · have hq' : Quo_100 e z (f Q.leadingCoeff) :=
      ⟨Q.leadingCoeff, 1, hQb Q.natDegree, valuation_extension_polynomial_height_condition.bounded_of_variable_or_constant _, by simp, by rw [map_one, one_mul]; rfl⟩
    have hnc : Fintype.card (Fin n) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact hn.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))
    have level_ne_one : Alg_102 (G e) z (f Q.leadingCoeff) :=
      law.quot e (Fin n) z _ hnc
        (fun i => alg_111 (by omega) (Pol_100.alg_size_arithmetic_closure.alg_of_size_coordinate_3 z i)) hq'
    have h_mem_945 : Alg_102 (G^[5] g) z (f Q.leadingCoeff) :=
      alg_111 (hT.apply_le_iterate_succ h_lt_1240 : G e ≤ G^[5] g) level_ne_one
    have h_loc_5651 : Alg_102 (G^[5] g) z y₀ :=
      alg_111 (hT.maj_100 (by norm_num) le_rfl) ⟨H₀, h_loc_107, h_arg_7313, h_arg_246⟩
    exact alg_111 h_le_210 (am (G^[5] g) _ _ h_mem_945 h_loc_5651).2.1

end w_arith.LogarithmicHeights_1
