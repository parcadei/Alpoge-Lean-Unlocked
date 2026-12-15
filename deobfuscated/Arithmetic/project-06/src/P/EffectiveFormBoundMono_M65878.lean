import P.PolynomialLogHeightBound_M33156
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section
namespace w_arith.FieldPointFunctor.local_height_error_bound
open AbcStatement_1 NumberField Height MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open w_arith.V.AffineRatioCover
open Fintype (card)

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

private lemma bounded_rename_of_le {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : Bounded_1 g P) : Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private lemma bounded_pderiv_3 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ)
    (hP : Bounded_1 g P) : Bounded_1 (2 * g) (pderiv i P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P 0).2.2.2.2.2.2.2.2.1 hP i

private lemma quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {e e' : ℕ}
    (h : e ≤ e') (hx : Quo_100 e w x) : Quo_100 e' w x := by
  obtain ⟨p, q, hp, hq, h0, he⟩ := hx
  exact ⟨p, q, effective_form_bound_mono h hp, effective_form_bound_mono h hq, h0, he⟩

private lemma quot_of_size_inv {τ K : Type} [Field K] {w : τ → K} {x : K} {e : ℕ}
    (hx : Quo_100 e w x) (h0 : x ≠ 0) : Quo_100 e w x⁻¹ := by
  obtain ⟨p, q, hp, hq, tan_101, he⟩ := hx
  refine ⟨q, p, hq, hp, ?_, ?_⟩
  · rw [← he]
    exact mul_ne_zero tan_101 h0
  · rw [← he, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private lemma quot_of_size_inv_aeval {τ K : Type} [Field K] (w : τ → K) {e : ℕ}
    {c : MvPolynomial τ ℤ} (hc : Bounded_1 e c) (h0 : aeval w c ≠ 0) :
    Quo_100 e w (aeval w c)⁻¹ :=
  ⟨1, c, bounded_of_variable_or_constant e, hc, h0, by rw [mul_inv_cancel₀ h0, map_one]⟩

private lemma quot_of_size_coordinate_1 (P : Pair) (b : Fin (P.M + 1)) : Quo_100 1 P.x (P.x b) :=
  ⟨X b, 1, degree_coeff_bound_variable b, bounded_of_variable_or_constant 1, by simp, by simp⟩

private lemma val_eq_hom_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {y : K}
    (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [FieldValuedPoint.val, h]

private lemma val_100 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z (one_mem z.A)]
  exact map_one z.φ

private lemma place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem z.A)]
  exact map_zero z.φ

private lemma residue_congr_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z (mul_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_sub_1 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [val_eq_hom_of_mem z (sub_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy]
  exact map_sub z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma map_inv_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {y : K} (hy : y ∈ z.A)
    (hi : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := residue_congr_mul z hy hi
  rw [mul_inv_cancel₀ h0, val_100] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

private lemma place_val_linear_combination {K F ι : Type} [Field K] [Field F] [Fintype ι] (z : FieldValuedPoint K F) (f : ι → K)
    (hf : ∀ i, f i ∈ z.A) : z.val (∑ i, f i) = ∑ i, z.val (f i) := by
  rw [val_eq_hom_of_mem z (sum_mem fun i _ ↦ hf i)]
  have h : (⟨∑ i, f i, sum_mem fun i _ ↦ hf i⟩ : z.A) = ∑ i, ⟨f i, hf i⟩ := Subtype.ext (by simp)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (val_eq_hom_of_mem z (hf i)).symm

private lemma place_aeval {ι K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_loc_9225 : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_loc_9225 P : K) = aeval w P := comp_aeval_apply h_loc_9225 z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_loc_9225 P) = aeval (fun l ↦ z.φ (h_loc_9225 l)) P :=
    comp_aeval_apply h_loc_9225 z.φ.toIntAlgHom P
  refine ⟨h1 ▸ (aeval h_loc_9225 P).2, ?_⟩
  rw [← h1, val_eq_hom_of_mem z (aeval h_loc_9225 P).2]
  exact h2.trans (congrArg (aeval · P) (funext fun l ↦ (val_eq_hom_of_mem z (hw l)).symm))

private lemma det_mem_and_map_1 {K F ι : Type} [Field K] [Field F] [Fintype ι] [DecidableEq ι]
    (z : FieldValuedPoint K F) (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  set tensor_action_measure_and_linearity : Matrix ι ι z.A := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have h1 : (tensor_action_measure_and_linearity.det : K) = M.det :=
    (RingHom.map_det z.A.subtype tensor_action_measure_and_linearity).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ rfl))
  rw [← h1, val_eq_hom_of_mem z tensor_action_measure_and_linearity.det.2]
  refine (RingHom.map_det z.φ tensor_action_measure_and_linearity).trans ?_
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (val_eq_hom_of_mem z (hM i j)).symm)

private lemma specialization_bound_of_alg_size {P : Pair} {e : ℕ} {F : Type} [Field F] {z : FieldValuedPoint P.K F}
    (hz : field_point_condition_2 e P z) {y : P.K} (hy : y ∈ z.A) (h0 : y ≠ 0)
    (hi : Quo_100 e P.x y⁻¹) : z.val y ≠ 0 :=
  (map_inv_of_mem z hy (hz _ hi) h0).1

private lemma derivation_mv_polynomial_aeval {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) =
        aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) =
        Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

private lemma denominator_mul_derivation_quotient {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p q : MvPolynomial ι ℤ) (u : K)
    (h : aeval Y q * u = aeval Y p) :
    aeval Y q * D u = ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) := by
  have e := congrArg D h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_mv_polynomial_aeval, derivation_mv_polynomial_aeval] at e
  have hR : ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) =
      ∑ l, aeval Y (pderiv l p) * D (Y l) - u * ∑ l, aeval Y (pderiv l q) * D (Y l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  linear_combination e - hR

private lemma log_height_ratio_le_1 {P : Pair} {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint P.K F)
    (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight fun i ↦ z.val (P.x i) := by
  have h : ![z.val (P.x b), 1] = (fun i ↦ z.val (P.x i)) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, val_100]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private lemma cubic_error_bound {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (b : ℕ) :
    (b + 2) ^ 4 ≤ G b ∧ G b ≤ G' b := by
  obtain ⟨⟨-, hf⟩, h_loc_102⟩ := h
  have hfb : ∀ c, (c + 2) ^ 4 ≤ G c := fun c ↦ by
    refine le_trans ?_ (hf c)
    unfold power_growth_bound
    have h4 : 4 ≤ (a + 10) ^ 2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc (c + 2) ^ 4 ≤ (a + c + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + c + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4
  have local_valuation_transfer_of_variable_family : id ≤ G := fun c ↦ by
    have h1 : c + 2 ≤ (c + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h2 := hfb c
    change c ≤ G c
    omega
  refine ⟨hfb b, le_trans ?_ (h_loc_102 b)⟩
  exact Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (show 1 ≤ 9 by norm_num) b

end w_arith.FieldPointFunctor.local_height_error_bound

namespace w_arith.FieldPointFunctor
open AbcStatement_1 NumberField Height MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open w_arith.V.AffineRatioCover
open w_arith.FieldPointFunctor.local_height_error_bound
open Fintype (card)

theorem number_field_polynomial_reduction_9 : log_height_number_field_polynomial_condition := by
  classical
  intro E a G G' hS hC hQ g P T B _ u hP hD hB hu blo_104 F _ _ z hz
  obtain ⟨hR, h_loc_14243⟩ := hC g P T hP
  obtain ⟨has_deriv_at_radial_eval, h_loc_2086⟩ := h_loc_14243 hD
  have h_le_422 := cubic_error_bound hS g
  have h2g : 2 * (g + 1) ^ 2 ≤ G' g := by
    have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (g + 1) ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    nlinarith [h_le_422.1, h_le_422.2]
  have h_le_7478 : g ≤ G' g := by nlinarith
  have h_le_5345 : 1 ≤ G' g := by nlinarith
  have h_le_5658 : G g ≤ G' g := h_le_422.2
  have hM : P.M ≤ g := by have := hP.1; omega
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have h_loc_20176 : ∀ {f : P.K} {e : ℕ}, e ≤ G' g → Quo_100 e P.x f → f ∈ z.A :=
    fun he hf ↦ hz _ (quot_of_size_mono he hf)
  have hxA : ∀ b, P.x b ∈ z.A := fun b ↦ h_loc_20176 h_le_5345 (quot_of_size_coordinate_1 P b)
  have hxg : ∀ l, Quo_100 g P.x (P.x l) := fun l ↦ by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have hl : l = 0 := Fin.ext (by rw [Fin.val_zero]; have := l.2; omega)
      subst hl
      rw [P.x_zero]
      exact ⟨1, 1, bounded_of_variable_or_constant g, bounded_of_variable_or_constant g, by simp, by simp⟩
    · exact quot_of_size_mono h0 (quot_of_size_coordinate_1 P l)
  have h_mem_591 : ∀ s l, P.aev_100 s (P.x l) ∈ z.A := fun s l ↦ h_loc_20176 h_le_5658 (has_deriv_at_radial_eval (P.x l) s (hxg l))
  have h_le_5357 : ∀ β i, u β i ∈ z.A := fun β i ↦ h_loc_20176 h_le_7478 (hu β i)
  have h_mem_176 : ∀ s β i, P.aev_100 s (u β i) ∈ z.A := fun s β i ↦ h_loc_20176 h_le_5658 (has_deriv_at_radial_eval _ s (hu β i))
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h ↦ blo_104 β (by
    rw [Pair.der_117]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h])
  have h_mem_431 : ∀ β i, (u β i)⁻¹ ∈ z.A := fun β i ↦ h_loc_20176 h_le_7478 (quot_of_size_inv (hu β i) (hu0 β i))
  have h_lt_451 : ∀ β, z.val (P.der_117 (u β)) ≠ 0 := fun β ↦
    specialization_bound_of_alg_size hz (h_loc_20176 h_le_5658 (h_loc_2086 (u β) (hu β))) (blo_104 β)
      (quot_of_size_mono h_le_5658 (quot_of_size_inv (h_loc_2086 (u β) (hu β)) (blo_104 β)))
  have h_loc_6093 : ∀ F : MvPolynomial (Fin (P.M + 1)) ℤ, aeval P.x F ∈ z.A := fun F ↦
    (place_aeval z P.x hxA F).1
  let Y : Fin P.n ⊕ Fin (P.M + 1) → P.K := Sum.elim (P.x ∘ T) P.x
  have h_mem_956 : ∀ l, Y l ∈ z.A := fun l ↦ by
    cases l with
    | inl t => exact hxA _
    | inr b => exact hxA _
  have h_mem_675 : ∀ s l, P.aev_100 s (Y l) ∈ z.A := fun s l ↦ by
    cases l with
    | inl t => exact h_mem_591 _ _
    | inr b => exact h_mem_591 _ _
  have h_loc_11074 : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ,
      aeval (fun l ↦ z.val (Y l)) F = z.val (aeval Y F) := fun F ↦
    (place_aeval z Y h_mem_956 F).2.symm
  have h_mem_620 : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ, aeval Y F ∈ z.A := fun F ↦
    (place_aeval z Y h_mem_956 F).1
  let ψ : Fin (P.M + 1) → Option (Fin P.n) → Fin P.n ⊕ Fin (P.M + 1) := fun b o ↦
    o.elim (.inr b) .inl
  have hψ : ∀ b, Function.Injective (ψ b) := by
    intro b o o' h
    cases o <;> cases o' <;> simp_all [ψ]
  have h_loc_8893 : ∀ b, Y ∘ ψ b = fun o ↦ o.elim (P.x b) (P.x ∘ T) := fun b ↦
    funext fun o ↦ by cases o <;> rfl
  choose R hRb hlo_118 h_loc_13445 using hR
  let ρ : Fin (P.M + 1) → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun b ↦ rename (ψ b) (R b)
  have h_lt_505 : ∀ b, aeval Y (ρ b) = 0 := fun b ↦ by
    change aeval Y (rename (ψ b) (R b)) = 0
    rw [aeval_rename, h_loc_8893]
    exact hlo_118 b
  have hdR : ∀ b, z.val (aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T))
      (pderiv none (R b))) ≠ 0 := by
    intro b
    have hw : (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) =
        P.x ∘ fun o ↦ o.elim b T := funext fun o ↦ by cases o <;> rfl
    have exi_115 : aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) (pderiv none (R b)) =
        aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) := by
      rw [aeval_rename, hw]
    have eva_108 : aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) ≠ 0 :=
      by rw [← exi_115]; exact h_loc_13445 b
    rw [exi_115]
    refine specialization_bound_of_alg_size hz (h_loc_6093 _) eva_108 (quot_of_size_mono h2g (quot_of_size_inv_aeval P.x ?_ eva_108))
    exact bounded_rename_of_le _ (bounded_pderiv_3 none (hRb b))
  choose num den hnum hden h_loc_14399 hnd using fun β i ↦ hu β i
  let p : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (num k.1 k.2)
  let q : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (den k.1 k.2)
  have prime_measure_eq_2 : ∀ k, aeval Y (p k) = aeval P.x (num k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have h_loc_4191 : ∀ k, aeval Y (q k) = aeval P.x (den k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have hcard : card (Fin P.n ⊕ Fin (P.M + 1)) + card (B × Fin P.n) ≤ 2 * (g + 1) ^ 4 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : card B * P.n ≤ g ^ 3 * (g + 1) := Nat.mul_le_mul hB (by omega)
    have h2 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (g + 1) ^ 4 = (g + 1) ^ 3 * (g + 1) := by ring
    have h4 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hgg : g ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 4 (g + 1) (by omega)]
  have h_loc_21028 : ∀ b, Bounded_1 (2 ^ 2 ^ (2 * (g + 1) ^ 4)) (ρ b) := fun b ↦ by
    refine effective_form_bound_mono ?_ (bounded_rename_of_le _ (hRb b))
    have h1 : (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 2 (g + 1) (by omega)]
    have h2 : 2 * (g + 1) ^ 4 ≤ 2 ^ 2 * (g + 1) ^ 4 := by nlinarith
    have h3 : 2 * (g + 1) ^ 4 < 2 ^ (2 * (g + 1) ^ 4) := Nat.lt_two_pow_self
    have h4 : 2 ^ (2 * (g + 1) ^ 4) < 2 ^ 2 ^ (2 * (g + 1) ^ 4) :=
      Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self
    omega
  have hpq : ∀ k, Bounded_1 (2 * (g + 1) ^ 4) (p k) ∧ Bounded_1 (2 * (g + 1) ^ 4) (q k) := fun k ↦
    ⟨effective_form_bound_mono hgg (bounded_rename_of_le _ (hnum k.1 k.2)),
      effective_form_bound_mono hgg (bounded_rename_of_le _ (hden k.1 k.2))⟩
  have tan_101 : ∀ k : B × Fin P.n, z.val (aeval P.x (den k.1 k.2)) ≠ 0 := fun k ↦
    specialization_bound_of_alg_size hz (h_loc_6093 _) (h_loc_14399 k.1 k.2)
      (quot_of_size_mono h_le_7478 (quot_of_size_inv_aeval P.x (hden k.1 k.2) (h_loc_14399 k.1 k.2)))
  have htan : Tangent_1 ρ (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.aev_100 s (Y l))) := by
    refine ⟨fun i ↦ ?_, ?_, fun s t ↦ ?_, fun s i ↦ ?_⟩
    · rw [h_loc_11074, h_lt_505, place_val_zero]
    · have hdiag : (Matrix.of fun i j ↦ aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (ρ i))) =
          Matrix.diagonal fun i ↦ z.val (aeval (fun o : Option (Fin P.n) ↦
            o.elim (P.x i) (P.x ∘ T)) (pderiv none (R i))) := by
        ext i j
        rw [Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h
        · subst h
          change aeval (fun l ↦ z.val (Y l)) (pderiv (ψ i none) (rename (ψ i) (R i))) = _
          rw [pderiv_rename (hψ i), h_loc_11074, aeval_rename, h_loc_8893]
        · have h' : Sum.inr j ∉ (rename (ψ i) (R i)).vars := fun wed_100 ↦ by
            obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ wed_100)
            cases o with
            | none => exact h (Sum.inr_injective ho)
            | some t => exact Sum.inl_ne_inr ho
          change aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (rename (ψ i) (R i))) = 0
          rw [pderiv_eq_zero_of_notMem_vars h', map_zero]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hdR i
    · change z.val (P.aev_100 s (P.x (T t))) = _
      rw [hD t s]
      by_cases h : s = t
      · subst h
        simp [val_100]
      · simp [h, Ne.symm h, place_val_zero]
    · have hch := derivation_mv_polynomial_aeval (P.aev_100 s) Y (ρ i)
      rw [h_lt_505, map_zero] at hch
      rw [← place_val_zero z, hch, place_val_linear_combination z _ fun l ↦ mul_mem (h_mem_620 _) (h_mem_675 s l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [residue_congr_mul z (h_mem_620 _) (h_mem_675 s l), h_loc_11074]
      exact mul_comm _ _
  have hquot : ∀ k, aeval (fun l ↦ z.val (Y l)) (q k) ≠ 0 ∧
      aeval (fun l ↦ z.val (Y l)) (q k) * z.val (u k.1 k.2) =
        aeval (fun l ↦ z.val (Y l)) (p k) := fun k ↦ by
    rw [h_loc_11074, h_loc_11074, h_loc_4191, prime_measure_eq_2]
    refine ⟨tan_101 k, ?_⟩
    rw [← residue_congr_mul z (h_loc_6093 _) (h_le_5357 _ _), hnd]
  have h_loc_19365 : ∀ s k, aeval (fun l ↦ z.val (Y l)) (q k) * z.val (P.aev_100 s (u k.1 k.2)) =
      ∑ l, z.val (P.aev_100 s (Y l)) * (aeval (fun l ↦ z.val (Y l)) (pderiv l (p k)) -
        aeval (fun l ↦ z.val (Y l)) (pderiv l (q k)) * z.val (u k.1 k.2)) := fun s k ↦ by
    have key := denominator_mul_derivation_quotient (P.aev_100 s) Y (p k) (q k) (u k.1 k.2)
      (by rw [h_loc_4191, prime_measure_eq_2]; exact hnd k.1 k.2)
    simp only [h_loc_11074]
    rw [← residue_congr_mul z (h_mem_620 _) (h_mem_176 _ _ _), key,
      place_val_linear_combination z _ fun l ↦ mul_mem (h_mem_675 s l) (sub_mem (h_mem_620 _) (mul_mem (h_mem_620 _) (h_le_5357 _ _)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [residue_congr_mul z (h_mem_675 s l) (sub_mem (h_mem_620 _) (mul_mem (h_mem_620 _) (h_le_5357 _ _))),
      val_sub_1 z (h_mem_620 _) (mul_mem (h_mem_620 _) (h_le_5357 _ _)), residue_congr_mul z (h_mem_620 _) (h_le_5357 _ _)]
  have h_loc_7272 : ∀ β, coordinate_minor (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
      (fun s k ↦ z.val (P.aev_100 s (u k.1 k.2))) (fun s ↦ (β, s)) = z.val (P.der_117 (u β)) := by
    intro β
    change (Matrix.of fun s t ↦ z.val (P.aev_100 s (u β t)) / z.val (u β t)).det = _
    rw [Pair.der_117, det_mem_and_map_1 z _ fun i j ↦ ?_]
    · conv_rhs => rw [← Matrix.det_transpose]
      congr 1
      ext s t
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, residue_congr_mul z (h_mem_176 s β t) (h_mem_431 β t),
        (map_inv_of_mem z (h_le_5357 β t) (h_mem_431 β t) (hu0 β t)).2]
    · rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (h_mem_176 j β i) (h_mem_431 β i)
  rcases hQ (2 * (g + 1) ^ 4) (Fin P.n) (Fin (P.M + 1)) (B × Fin P.n) ρ p q hcard h_loc_21028 hpq F
    (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.aev_100 s (Y l)))
    (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
    (fun s (k : B × Fin P.n) ↦ z.val (P.aev_100 s (u k.1 k.2))) htan hquot h_loc_19365 with hex | combine_arithmetic_bounds
  · exact Or.inl hex
  · refine Or.inr fun a b ↦ ?_
    have h := combine_arithmetic_bounds (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) (fun w ↦ by rw [h_loc_7272]; exact h_lt_451 _)
      (fun w ↦ by rw [h_loc_7272]; exact h_lt_451 _)
    have pairing_sub_left : adelic_height (coordinate_minor (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
        (fun s k ↦ z.val (P.aev_100 s (u k.1 k.2)))) (fun I s ↦ z.val (u (I s).1 (I s).2))
        (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) =
        adelic_height (fun β ↦ z.val (P.der_117 (u β))) (fun β i ↦ z.val (u β i)) a b := by
      simp only [adelic_height, h_loc_7272]
    rw [← pairing_sub_left]
    refine h.trans (add_le_add ?_ le_rfl)
    set H := logHeight fun i ↦ z.val (P.x i) with h_arg_11003
    have h_ne_zero_173 : 0 ≤ H := logHeight_nonneg _
    have h_le_4025 : ∀ l, logHeight₁ (z.val (Y l)) ≤ H := fun l ↦ by
      cases l with
      | inl t => exact log_height_ratio_le_1 z _
      | inr b => exact log_height_ratio_le_1 z _
    have hsum : ∑ l, logHeight₁ (z.val (Y l)) ≤ ((P.n + (P.M + 1) : ℕ) : ℝ) * H := by
      calc ∑ l, logHeight₁ (z.val (Y l)) ≤ ∑ _l : Fin P.n ⊕ Fin (P.M + 1), H :=
            Finset.sum_le_sum fun l _ ↦ h_le_4025 l
        _ = _ := by simp [Fintype.card_sum]
    have log_height_nat_cast_le_finrank_mul : (P.n + (P.M + 1)) * (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 + 1 := by
      have h1 : P.n + (P.M + 1) ≤ 2 * (g + 1) := by omega
      have h2 : (g + 1) ≤ (g + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (g + 1) ^ 4 = (g + 1) ^ 2 * (g + 1) ^ 2 := by ring
      nlinarith [Nat.mul_le_mul_right ((g + 1) ^ 2) h1]
    have h_loc_17422 : ((P.n + (P.M + 1) : ℕ) : ℝ) * ((g : ℝ) + 1) ^ 2 ≤
        ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by exact_mod_cast log_height_nat_cast_le_finrank_mul
    have hg : (0 : ℝ) < ((g : ℝ) + 1) ^ 2 := by positivity
    have hgs : (0 : ℝ) < ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by positivity
    calc (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * ∑ l, logHeight₁ (z.val (Y l))
        ≤ (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * (((P.n + (P.M + 1) : ℕ) : ℝ) * H) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (1 / ((g : ℝ) + 1) ^ 2) * H := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hgs hg]
          nlinarith [mul_le_mul_of_nonneg_left h_loc_17422 h_ne_zero_173]

end w_arith.FieldPointFunctor
