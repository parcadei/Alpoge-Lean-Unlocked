module
public import P.AlgOfSizeMono_M13364
public import P.ExistsPolynomialCommonDenominator_M56321
public import P.ExistsRingHomOfTranscendence_M96326
public import P.AlgebraicOverAdjoinRange_M50205
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.AddTwoLeMajorant_M25722
public import P.Jump_M35996
public import P.EffectiveFormBoundMono_M50778

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace valuation_tuple_compatibility
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem derivation_coordinate_membership_transfer {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P := (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_rename_2 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : Bounded_1 g P) :
    Bounded_1 g (rename f P) := (bombieri_lang_height_conjecture_holds_1 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ) (hP : Bounded_1 g P) :
    Bounded_1 (2 * g) (pderiv i P) := (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem bounded_sub_succ_2 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (bombieri_lang_height_conjecture_holds_1 σ σ g g P (-Q)).2.2.2.2.2.1 hP ((bombieri_lang_height_conjecture_holds_1 σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem bounded_mul {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) := (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_mv_polynomial_x {σ : Type} (i : σ) : Bounded_1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

private theorem bounded_sum_on_left_ray {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (g + s.card) (∑ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem bounded_polynomial_aeval {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded_1 g' (f i)) : Bounded_1 (g + g * g') (aeval f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem linear_combination_le_growth_iterate {G : ℕ → ℕ} (hG : Num_100 G) (m a : ℕ) (ha : a ≤ G (G m)) :
    2 + 2 * (2 * G (G m) + 1 + a) ≤ G^[50] m := by
  obtain ⟨-, -, -, hmono, nonvanishing_on_closed_ball_of_frequently, h_loc_102, -⟩ := polynomial_presentation_property G hG
  have hβ : G (G m) ≤ G^[3] m := hmono 2 3 m m (by norm_num) le_rfl
  have h7 : 7 ≤ G^[3] m := le_trans (by norm_num) (h_loc_102 m)
  have hmul : 7 * G^[3] m ≤ G^[4] m := (nonvanishing_on_closed_ball_of_frequently 3 m 7 (G^[3] m) h7 le_rfl).2.1
  have h4 : G^[4] m ≤ G^[50] m := hmono 4 50 m m (by norm_num) le_rfl
  have hlo_156 := h_loc_102 m
  have h5 : 2 + 2 * (2 * G (G m) + 1 + a) ≤ 7 * G^[3] m := by omega
  exact h5.trans (hmul.trans h4)

private theorem aeval_map_int {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : σ → A)
    (h : MvPolynomial σ ℤ) : aeval (fun i => f (z i)) h = f (aeval z h) := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_map_int_cast_1 {σ κ Ω : Type} [CommRing κ] [CommRing Ω] [Algebra κ Ω] (W : σ → Ω)
    (h : MvPolynomial σ ℤ) : aeval W (MvPolynomial.map (Int.castRingHom κ) h) = aeval W h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, map_X, aeval_X, aeval_X]

private theorem aeval_partial_specialization_1 {γ k A σ : Type} [Field k] [CommRing A] [Algebra k A] (c : γ → k) (z : σ → A)
    (Q : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval z (aeval (Sum.elim (fun j => C (c j)) X) Q : MvPolynomial σ k) =
      aeval (Sum.elim (fun j => algebraMap k A (c j)) z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem pderiv_aeval_sum_inr_1 {γ k σ : Type} [Field k] [DecidableEq σ] (c : γ → k) (Q : MvPolynomial (γ ⊕ σ) ℤ)
    (j : σ) : pderiv j (aeval (Sum.elim (fun j => C (c j)) X) Q : MvPolynomial σ k) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr j) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl i => simp [hp, Derivation.leibniz, pderiv_X]
    | inr i =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, Pi.single_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GeneratingPointData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem aeval_mem_of_integral_coeffs {O : ValuationSubring K} (hk : ∀ a, algebraMap k K a ∈ O) {x : Fin (r + 1) → K}
    (hx : ∀ l, x l ∈ O) (p : MvPolynomial (Fin (r + 1)) k) : aeval x p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hx i)

private theorem valuation_algebra_map_eq_one_of_ne_zero_1 {O : ValuationSubring K} (hk : ∀ a, algebraMap k K a ∈ O) {a : k} (ha : a ≠ 0) :
    O.valuation (algebraMap k K a) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hk a)
  have h2 := (O.valuation_le_one_iff _).mpr (hk a⁻¹)
  refine le_antisymm h1 ?_
  have : O.valuation (algebraMap k K a) * O.valuation (algebraMap k K a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  calc (1 : _) = O.valuation (algebraMap k K a) * O.valuation (algebraMap k K a⁻¹) := this.symm
    _ ≤ O.valuation (algebraMap k K a) := mul_le_of_le_one_right' h2

private theorem alg_of_size_deriv {G : ℕ → ℕ} (hT : GrowthDualityHypotheses G) (hΦ : Φ.homogeneous_chart_data g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (i : Fin Φ.n) (l : Fin (r + 1)) : Alg_102 (G (g + 2)) (combine_selected_coordinates c U ξ T) (Φ.D i (ξ l / ξ b)) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  let v : Fin (r + 1) ⊕ Fin (r + 1) → K := Sum.elim ξ fun j => Φ.D i (ξ j)
  have wed_100 : ∀ j, Alg_102 (g + 2) (combine_selected_coordinates c U ξ T) (v j) := by
    rintro (j | j)
    · exact alg_111 (by omega) (hΦ.2.2.2.2.2.2 j).1
    · exact alg_111 (by omega) ((hΦ.2.2.2.2.2.2 j).2 i)
  have hnum : Bounded_1 (g + 2) (MvPolynomial.X (Sum.inr l) * MvPolynomial.X (Sum.inl b) -
      MvPolynomial.X (Sum.inl l) * MvPolynomial.X (Sum.inr b) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℤ) :=
    derivation_coordinate_membership_transfer (by omega) (bounded_sub_succ_2 (bounded_mul (bounded_mv_polynomial_x _) (bounded_mv_polynomial_x _)) (bounded_mul (bounded_mv_polynomial_x _) (bounded_mv_polynomial_x _)))
  have hden : Bounded_1 (g + 2) (MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inl b) :
      MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℤ) := derivation_coordinate_membership_transfer (by omega) (bounded_mul (bounded_mv_polynomial_x _) (bounded_mv_polynomial_x _))
  have hq : Quo_100 (g + 2) v (Φ.D i (ξ l / ξ b)) := by
    refine ⟨_, _, hnum, hden, ?_, ?_⟩
    · simpa [v] using mul_ne_zero hb hb
    · have h := Derivation.leibniz_div (Φ.D i) (ξ l) (ξ b)
      simp only [v, map_sub, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [h]
      simp only [smul_eq_mul]
      field_simp
  exact (hT.1.2.1 (chart_indexed_field hΦ) (g + 2) _).1 v _ wed_100 hq

theorem exists_center_of_proper_1 (G G' G'' : ℕ → ℕ) (blo_104 : theta_locus_at 1 G G') (hJ' : theta_locus_at 1 G' G'') (hT : GrowthDualityHypotheses G) (hC : UltrafilterBoxFamily G)
    (hL : growth_duality_valuation_comparison G G') {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.GeneratingPointData o ξ) {U : Finset γ} {T : Finset (Fin (r + 1))}
    (hΦ : Φ.homogeneous_chart_data g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (O : ValuationSubring K) (hk : ∀ a, algebraMap k K a ∈ O) (hx : ∀ l, ξ l / ξ b ∈ O)
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) (h_loc_6168 : Fintype.card ι' ≤ g)
    (h_mem_2368 : ∀ i, Alg_102 (G' g) (combine_selected_coordinates c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i)))
    (hτ : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (X : Fin (r + 1) → L) (N : ℕ)
      (R : Fin N → MvPolynomial (Fin (r + 1)) k),
      (∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p = 0 → aeval X p = 0) ∧
      (∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → O.valuation (aeval (fun l => ξ l / ξ b) p) < 1) ∧
      (∀ i, aeval X (τ i) = 0) ∧
      (∀ l, Alg_102 (G'^[9] g) (combine_selected_coordinates c U ξ T) (aeval (fun j => ξ j / ξ b) (R l)) ∧ aeval X (R l) = 0) ∧
      (∀ V : Fin (r + 1) → L, (∀ l, ∑ j, aeval X (pderiv j (R l)) * V j = 0) →
        ∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → ∑ j, aeval X (pderiv j p) * V j = 0) ∧
      ∀ F : MvPolynomial (Fin N × Fin Φ.n) ℤ, Bounded_1 2 F →
        O.valuation (aeval (fun q => Φ.D q.2 (aeval (fun j => ξ j / ξ b) (R q.1))) F) < 1 →
        aeval (fun q => ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j)) F = 0 := by
  classical
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b with h_arg_1444
  have h_loc_19712 : Num_100 G := blo_104.1
  let w : γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) → K :=
    Sum.elim (fun j => algebraMap k K (c j))
      (Sum.elim x (Sum.elim (fun q => Φ.D q.1 (x q.2)) fun j => aeval x (τ j)))
  have h_loc_8144 : ∀ i, w i ∈ O := by
    rintro (j | l | q | j)
    · exact hk _
    · exact hx l
    · show Φ.D q.1 (x q.2) ∈ O
      rw [show Φ.D q.1 (x q.2) = aeval x (d q.1 q.2) from hd q.1 q.2]
      exact aeval_mem_of_integral_coeffs hk hx _
    · exact aeval_mem_of_integral_coeffs hk hx (τ j)
  let h_mem_248 : _ → O := fun i => ⟨w i, h_loc_8144 i⟩
  let filtration_height_data := fun i => IsLocalRing.residue O (h_mem_248 i)
  have hres : ∀ h : MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ, aeval filtration_height_data h = 0 ↔ O.valuation (aeval w h) < 1 := by
    intro h
    rw [show aeval filtration_height_data h = IsLocalRing.residue O (aeval h_mem_248 h) from aeval_map_int _ _ h,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    rw [show ((aeval h_mem_248 h : O) : K) = aeval w h from (aeval_map_int O.subtype h_mem_248 h).symm]
  haveI : CharZero (IsLocalRing.ResidueField O) := by
    let f : k →+* IsLocalRing.ResidueField O :=
      (IsLocalRing.residue O).comp ((algebraMap k K).codRestrict O.toSubring hk)
    letI := f.toAlgebra
    exact charZero_of_injective_algebraMap f.injective
  have h_le_7143 : g + 2 ≤ G' g := (Nat.le_self_pow (by omega) (g + 2)).trans (hJ'.1.2 g)
  have h_le_1181 : Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ≤ G' g := by
    have hn : Φ.n ≤ ω.g := by simpa using Φ.independent.fintype_card_le_finrank
    have h1 := hΦ.2.1
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := hJ'.1.2 g
    have h4 : Φ.n * (r + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have h5 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have h_le_422 : G g ≤ G' g := le_trans (h_loc_19712.1 ((polynomial_presentation_property G h_loc_19712).1 g).le) (iterate_le_of_theta_locus_1 blo_104 g)
  have differential_eq : G (g + 2) ≤ G' g :=
    (h_loc_19712.1 ((Nat.le_self_pow (by omega) (g + 2)).trans (h_loc_19712.2 g))).trans (iterate_le_of_theta_locus_1 blo_104 g)
  have h_loc_17994 : ∀ i, Alg_102 (G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))))
      (combine_selected_coordinates c U ξ T) (w i) := by
    have hg1 : G' g ≤ G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) :=
      Nat.le_add_right _ _
    rintro (j | l | q | j)
    · exact alg_111 (by omega) (alg_of_size_of_bounded_root hΦ j)
    · exact alg_111 (h_le_422.trans hg1) (alg_of_size_selected_ratio hT hΦ hb l)
    · exact alg_111 (differential_eq.trans hg1) (alg_of_size_deriv hT hΦ hb q.1 q.2)
    · exact alg_111 hg1 (h_mem_2368 j)
  set g' := G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) with hg'
  obtain ⟨m, Ω, _, _, _, W, integer_matrix_family_condition, hgm, h_le_6811, hWx, h_loc_17789, hWs, h_loc_3318⟩ := hL g' _ _ filtration_height_data (by omega)
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (IsLocalRing.ResidueField O) Ω).injective
  have h_loc_23747 : ∀ h : MvPolynomial _ ℤ, aeval W h = 0 → aeval filtration_height_data h = 0 := fun h hh => by
    have := hWx (MvPolynomial.map (Int.castRingHom (IsLocalRing.ResidueField O)) h) (by rwa [aeval_map_int_cast_1])
    rwa [aeval_map_int_cast_1] at this
  have h_loc_13120 : ∀ h : MvPolynomial _ ℤ, Bounded_1 (G^[50] m) h → aeval filtration_height_data h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun eva_108 => h_loc_3318 h hb eva_108 h0
  have h_loc_1408 : ∀ h : MvPolynomial _ ℤ, Bounded_1 (G^[50] m) h → O.valuation (aeval w h) < 1 → aeval W h = 0 :=
    fun h hb wed_100 => h_loc_13120 h hb ((hres h).2 wed_100)
  have h_loc_7434 : Specialises_1 w W := by
    have h_measurable_43 : G g' ≤ G^[50] m := by
      have := (polynomial_presentation_property G h_loc_19712).2.2.2.1 1 50 g' m (by norm_num) hgm
      simpa using this
    refine hC (chart_indexed_field hΦ) g' _ w ⟨?_, by omega, ?_⟩ Ω W fun h hh hw0 =>
      h_loc_1408 h (local_field_condition.effective_form_bound_mono h_measurable_43 hh)
        (by have h_loc_12455 : aeval w h = 0 := hw0; rw [h_loc_12455, map_zero]; exact zero_lt_one)
    · show Fintype.card (U ⊕ T) ≤ g'
      have h1 := hΦ.2.1
      have h2 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h3 : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
      simp only [Fintype.card_sum, Fintype.card_coe]
      omega
    · exact h_loc_17994
  have hc₁ : Specialises_1 c fun j => W (Sum.inl j) := fun h hh => by
    have h1 : aeval w (rename Sum.inl h) = 0 := by
      rw [aeval_rename]
      exact (aeval_map_int (algebraMap k K) c h).trans (by rw [hh, map_zero])
    have := h_loc_7434 _ h1
    rwa [aeval_rename] at this
  have hc₂ : Specialises_1 (fun j => W (Sum.inl j)) c := fun h hh => by
    have h1 : aeval W (rename Sum.inl h) = 0 := by rw [aeval_rename]; exact hh
    have h2 := (hres _).1 (h_loc_23747 _ h1)
    rw [aeval_rename, show w ∘ Sum.inl = fun j => algebraMap k K (c j) from rfl,
      aeval_map_int (algebraMap k K) c h] at h2
    by_contra eva_108
    rw [valuation_algebra_map_eq_one_of_ne_zero_1 hk eva_108] at h2
    exact lt_irrefl _ h2
  obtain ⟨ψ, hψ⟩ := exists_ring_hom_of_transcendence hΦ.1 hc₁ hc₂
  letI : Algebra k Ω := ψ.toAlgebra
  have h_loc_7442 : ∀ a, algebraMap k Ω a = ψ a := fun _ => rfl
  set X : Fin (r + 1) → Ω := fun l => W (Sum.inr (Sum.inl l)) with h_loc_21112
  let h_loc_4443 : γ ⊕ Fin (r + 1) → γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) :=
    Sum.elim Sum.inl fun l => Sum.inr (Sum.inl l)
  have h_loc_9738 : ∀ Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aeval w (rename h_loc_4443 Q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) Q := fun Q => by
    rw [aeval_rename]
    exact congrArg (fun f => aeval f Q) (funext fun v => by cases v <;> rfl)
  have h_loc_12218 : ∀ Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aeval W (rename h_loc_4443 Q) = aeval (Sum.elim (fun j => algebraMap k Ω (c j)) X) Q := fun Q => by
    rw [aeval_rename]
    refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
    cases v with
    | inl j => exact (hψ j).symm
    | inr l => rfl
  have h_loc_20170 : ∀ p : MvPolynomial (Fin (r + 1)) k, ∃ (e : MvPolynomial γ ℤ) (Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ),
      aeval c e ≠ 0 ∧ algebraMap k K (aeval c e) * aeval x p = aeval w (rename h_loc_4443 Q) ∧
        algebraMap k Ω (aeval c e) * aeval X p = aeval W (rename h_loc_4443 Q) := by
    intro p
    obtain ⟨e, Q, he, hQ⟩ := exists_clear_denominators hΦ.1 p
    refine ⟨e, Q, he, ?_, ?_⟩
    · have := congrArg (aeval x) hQ
      rwa [map_mul, aeval_C, aeval_partial_specialization_1, ← h_loc_9738] at this
    · have := congrArg (aeval X) hQ
      rwa [map_mul, aeval_C, aeval_partial_specialization_1, ← h_loc_12218] at this
  have h_loc_24269 : ∀ e : MvPolynomial γ ℤ, aeval W (rename Sum.inl e) = algebraMap k Ω (aeval c e) := fun e => by
    rw [aeval_rename, h_loc_7442, ← aeval_map_int ψ c e]
    exact congrArg (fun f => aeval f e) (funext fun j => (hψ j).symm)
  have h_loc_18161 : ∀ e : MvPolynomial γ ℤ, aeval w (rename Sum.inl e) = algebraMap k K (aeval c e) := fun e => by
    rw [aeval_rename]
    exact aeval_map_int (algebraMap k K) c e
  have hlo_102 : ∀ (p : MvPolynomial (Fin (r + 1)) k) i, w i = aeval x p → W i = aeval X p := by
    intro p i hi
    obtain ⟨e, Q, he, hxQ, h_le_503⟩ := h_loc_20170 p
    have h0 : aeval w (rename Sum.inl e * MvPolynomial.X i - rename h_loc_4443 Q) = 0 := by
      rw [map_sub, map_mul, h_loc_18161, aeval_X, hi, hxQ, sub_self]
    have h1 := h_loc_7434 _ h0
    rw [map_sub, map_mul, h_loc_24269, aeval_X, ← h_le_503, sub_eq_zero] at h1
    exact mul_left_cancel₀ ((map_ne_zero _).mpr he) h1
  have ha : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval x p = 0 → aeval X p = 0 := by
    intro p hp
    obtain ⟨e, Q, he, hxQ, h_le_503⟩ := h_loc_20170 p
    rw [hp, mul_zero] at hxQ
    have := h_loc_7434 _ hxQ.symm
    rw [← h_le_503] at this
    exact (mul_eq_zero.mp this).resolve_left ((map_ne_zero _).mpr he)
  have dedekind_bound_of_eliminant : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → O.valuation (aeval x p) < 1 := by
    intro p hp
    obtain ⟨e, Q, he, hxQ, h_le_503⟩ := h_loc_20170 p
    rw [hp, mul_zero] at h_le_503
    have := (hres _).1 (h_loc_23747 _ h_le_503.symm)
    rwa [← hxQ, map_mul, valuation_algebra_map_eq_one_of_ne_zero_1 hk he, one_mul] at this
  have h_loc_22393 : ∀ j, aeval X (τ j) = 0 := by
    intro j
    rw [← hlo_102 (τ j) (Sum.inr (Sum.inr (Sum.inr j))) rfl]
    have h_loc_10182 : 1 ≤ G^[50] m := by
      obtain ⟨-, -, -, hmono, -, h_loc_102, -⟩ := polynomial_presentation_property G h_loc_19712
      have := hmono 3 50 m m (by norm_num) le_rfl
      have := h_loc_102 m
      omega
    have := h_loc_1408 (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr j))))
      (derivation_coordinate_membership_transfer h_loc_10182 (bounded_mv_polynomial_x _)) (by simpa [w] using hτ j)
    simpa using this
  have h_mem_828 : ∀ i l, W (Sum.inr (Sum.inr (Sum.inl (i, l)))) = aeval X (d i l) :=
    fun i l => hlo_102 (d i l) _ (hd i l)
  have hcU : AlgebraicIndependent ℚ fun j : U => c j := by
    have h := hΦ.2.2.2.2.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap k K).toRatAlgHom h
  set Z : U → Ω := fun j => W (Sum.inl (j : γ)) with h_arg_7554
  have h_loc_13782 : AlgebraicIndependent ℚ Z := by
    have h := hcU.map' (f := ψ.toRatAlgHom) ψ.injective
    convert h using 1
    funext j
    exact (hψ j).symm
  have hZc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Z)) (algebraMap k Ω (c j)) := by
    intro j
    obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := hΦ.2.2.2.2.2.1 j
    have h1 : Alg_102 g Z (algebraMap k Ω (c j)) := by
      refine ⟨H, h_ne_zero_173, h_loc_24104, ?_⟩
      have h_loc_24996 : (fun o : Option U => o.elim (algebraMap k Ω (c j)) Z) =
          fun o => ψ (o.elim (c j) fun j' : U => c j') := funext fun v => by
        cases v with
        | none => rfl
        | some j' => exact (hψ j').symm
      rw [h_loc_24996, aeval_map_int, hH, map_zero]
    exact IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
      (growth_duality_valuation_comparison.is_algebraic_adjoin_of_alg_of_size h_loc_13782 h1)
  obtain ⟨B, hB, hBmax⟩ : ∃ B : Finset (Fin (r + 1)), AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X (t : Fin (r + 1))) ∧
      ∀ l : Fin (r + 1), l ∉ B → ¬ AlgebraicIndependent ℚ fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1))) := by
    classical
    let S := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter
      fun B : Finset (Fin (r + 1)) => AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X (t : Fin (r + 1)))
    have h0 : (∅ : Finset (Fin (r + 1))) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hinj : Function.Injective
          (Sum.elim id fun t : (∅ : Finset (Fin (r + 1))) => absurd t.2 (Finset.notMem_empty _) : U ⊕ _ → U) := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
        · exact congrArg _ h
        · exact absurd hb (Finset.notMem_empty _)
        · exact absurd ha (Finset.notMem_empty _)
        · exact absurd ha (Finset.notMem_empty _)
      convert h_loc_13782.comp _ hinj using 1
      funext v
      rcases v with j | ⟨t, ht⟩
      · rfl
      · exact absurd ht (Finset.notMem_empty _)
    obtain ⟨B, hBS, hBmax⟩ := Finset.exists_max_image S Finset.card ⟨_, h0⟩
    refine ⟨B, (Finset.mem_filter.mp hBS).2, fun l hl hind => ?_⟩
    have h_mem_1598 : insert l B ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let φ : U ⊕ (insert l B : Finset (Fin (r + 1))) → Option (U ⊕ B) := Sum.elim (fun j => some (Sum.inl j))
        fun t => if h : (t : Fin (r + 1)) = l then none
          else some (Sum.inr ⟨t, (Finset.mem_insert.mp t.2).resolve_left h⟩)
      have hφ : Function.Injective φ := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
        · simpa [φ] using h
        · by_cases hb' : b = l <;> simp [φ, hb'] at h
        · by_cases ha' : a = l <;> simp [φ, ha'] at h
        · by_cases ha' : a = l <;> by_cases hb' : b = l
          · subst ha'; subst hb'; rfl
          · simp [φ, ha', hb'] at h
          · simp [φ, ha', hb'] at h
          · simp only [φ, Sum.elim_inr, ha', hb', dite_false, Option.some.injEq, Sum.inr.injEq, Subtype.mk.injEq] at h
            subst h
            rfl
      convert hind.comp φ hφ using 1
      funext v
      rcases v with j | ⟨t, ht⟩
      · rfl
      · by_cases h : t = l
        · subst h
          simp [φ]
        · simp [φ, h]
    have := hBmax _ h_mem_1598
    rw [Finset.card_insert_of_notMem hl] at this
    omega
  haveI : IsScalarTower ℚ (IsLocalRing.ResidueField O) Ω := IsScalarTower.of_algebraMap_eq fun q => by simp
  have h_loc_24395 : AlgebraicIndependent ℚ fun t : integer_matrix_family_condition => W t := h_loc_17789.1.restrictScalars (algebraMap ℚ _).injective
  let E₁ : FinitelyIndexedField := { K := Ω, τ := integer_matrix_family_condition, y := fun t : integer_matrix_family_condition => W t, indep := h_loc_24395 }
  have h_loc_8378 : Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ≤ m := by omega
  have hrel : ∀ l, ∃ P : MvPolynomial (Option (U ⊕ B)) ℤ, Bounded_1 (G (G m)) P ∧
      aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) P = 0 ∧ (l ∉ B →
      aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) (pderiv none P) ≠ 0) := by
    intro l
    by_cases hl : l ∈ B
    · exact ⟨0, (bombieri_lang_height_conjecture_holds_1 (Option (U ⊕ B)) (Option (U ⊕ B)) (G (G m)) 0 0 0).2.1, map_zero _, fun h => absurd hl h⟩
    · have h_le_3059 : Fintype.card E₁.τ ≤ m := by
        show Fintype.card integer_matrix_family_condition ≤ m
        rw [Fintype.card_coe]
        exact (Finset.card_le_univ integer_matrix_family_condition).trans h_loc_8378
      have h_le_5187 : Fintype.card (Option (U ⊕ B)) ≤ m := by
        have h1 := hΦ.2.1
        have h2 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
        have h3 : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
        simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
        omega
      have h_linIndep_45 := hT.1.2.2.1 E₁ m (Option (U ⊕ B)) (fun o => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1))))
        ⟨h_le_3059, h_le_5187, fun o => by
          rcases o with _ | (j | t)
          · exact hWs _
          · exact hWs _
          · exact hWs _⟩ (hBmax l hl)
      let E₂ : FinitelyIndexedField := { K := Ω, τ := U ⊕ B, y := Sum.elim Z fun t : B => X (t : Fin (r + 1)), indep := hB }
      obtain ⟨P, hPb, hP0, hP1⟩ := hT.1.2.2.2.2.2.2.1 E₂ (G m) (X l) h_linIndep_45
      exact ⟨P, hPb, hP0, fun _ => hP1⟩
  choose R' h_arg_8570 h_ne_zero_650 h_le_2760 using hrel
  let f : Fin (r + 1) → Option (U ⊕ B) → γ ⊕ Fin (r + 1) := fun l o =>
    o.elim (Sum.inr l) (Sum.elim (fun j => Sum.inl (j : γ)) fun t => Sum.inr (t : Fin (r + 1)))
  let h_loc_7356 : Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := fun l => rename (f l) (R' l)
  let R : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun l => aeval (Sum.elim (fun j => C (c j)) MvPolynomial.X) (h_loc_7356 l)
  have h_loc_16777 : ∀ l (Q : MvPolynomial (Option (U ⊕ B)) ℤ),
      aeval (Sum.elim (fun j => algebraMap k Ω (c j)) X) (rename (f l) Q) =
        aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) Q := by
    intro l Q
    rw [aeval_rename]
    refine congrArg (fun F => aeval F Q) (funext fun o => ?_)
    rcases o with _ | (j | t)
    · rfl
    · exact hψ j
    · rfl
  have h_le_3251 : ∀ l, aeval X (R l) = 0 := fun l => by
    rw [aeval_partial_specialization_1, h_loc_16777]
    exact h_ne_zero_650 l
  have h_loc_17074 : ∀ l, aeval x (R l) = aeval w (rename h_loc_4443 (h_loc_7356 l)) := fun l => by
    rw [aeval_partial_specialization_1, h_loc_9738]
  have hpd : ∀ l j, pderiv j (R l) = aeval (Sum.elim (fun j => C (c j)) MvPolynomial.X) (pderiv (Sum.inr j) (h_loc_7356 l)) :=
    fun l j => pderiv_aeval_sum_inr_1 c (h_loc_7356 l) j
  have hf_inj : ∀ l, l ∉ B → Function.Injective (f l) := by
    intro l hl
    rintro (_ | (u₁ | ⟨u₁, hu₁⟩)) (_ | (finite_index_system_data | ⟨finite_index_system_data, hu₂⟩)) h
    · rfl
    · simp [f] at h
    · simp only [f, Option.elim_none, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      exact absurd (h ▸ hu₂) hl
    · simp [f] at h
    · simp only [f, Option.elim_some, Sum.elim_inl, Sum.inl.injEq] at h
      rw [Subtype.ext h]
    · simp [f] at h
    · simp only [f, Option.elim_none, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      exact absurd (h ▸ hu₁) hl
    · simp [f] at h
    · simp only [f, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      obtain rfl := h
      rfl
  have h_loc_13445 : ∀ l, l ∉ B → ∀ j, j ∉ insert l B → pderiv j (R l) = 0 := by
    intro l hl j hj
    rw [hpd, pderiv_eq_zero_of_notMem_vars, map_zero]
    intro wed_100
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (R' l) wed_100)
    rcases o with _ | (j' | ⟨t, ht⟩)
    · simp only [f, Option.elim_none, Sum.inr.injEq] at ho
      exact hj (ho ▸ Finset.mem_insert_self _ _)
    · simp [f] at ho
    · simp only [f, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at ho
      exact hj (ho ▸ Finset.mem_insert_of_mem ht)
  have hR₁ : ∀ l, l ∉ B → aeval X (pderiv l (R l)) ≠ 0 := by
    intro l hl
    rw [hpd, aeval_partial_specialization_1, show (Sum.inr l : γ ⊕ Fin (r + 1)) = f l none from rfl,
      pderiv_rename (hf_inj l hl), h_loc_16777]
    exact h_le_2760 l hl
  have h_le_8502 : g' ≤ G (G m) := by
    have h1 := (polynomial_presentation_property G h_loc_19712).1 m
    have h2 := (polynomial_presentation_property G h_loc_19712).1 (G m)
    omega
  have lift_compatibility_1 : G (G (G m)) ≤ G'^[9] g := by
    obtain ⟨-, -, -, hmono, -, -, -⟩ := polynomial_presentation_property G h_loc_19712
    obtain ⟨-, -, -, h_loc_11765, h_loc_19099, -, -⟩ := polynomial_presentation_property G' hJ'.1
    have h1 : G (G (G m)) ≤ G' g' := le_trans (hmono 3 50 m m (by norm_num) le_rfl) h_le_6811
    have h2 : g' ≤ G'^[2] g := by
      rw [hg']
      exact (h_loc_19099 1 g (G' g) _ le_rfl h_le_1181).1
    have h3 : G' g' ≤ G'^[3] g := hJ'.1.1 h2
    have h4 : G'^[3] g ≤ G'^[9] g := h_loc_11765 3 9 g g (by norm_num) le_rfl
    omega
  have h_loc_21684 : ∀ l, Alg_102 (G'^[9] g) (combine_selected_coordinates c U ξ T) (aeval x (R l)) := by
    intro l
    have hRb : Bounded_1 (G (G m)) (rename h_loc_4443 (h_loc_7356 l)) := bounded_rename_2 h_loc_4443 (bounded_rename_2 (f l) (h_arg_8570 l))
    have h1 : Bounded_1 (G (G m)) (1 : MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ) := by
      simpa using (bombieri_lang_height_conjecture_holds_1 (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) Unit (G (G m)) 0 0 0).2.2.2.1 1
        (Nat.one_le_two_pow)
    have hq := ((hT.1.2.1 (chart_indexed_field hΦ) (G (G m)) _).1 w (aeval x (R l))
      (fun i => alg_111 h_le_8502 (h_loc_17994 i)) ⟨rename h_loc_4443 (h_loc_7356 l), 1, hRb, h1, by simp, by rw [map_one]; exact (one_mul (aeval x (R l))).trans (h_loc_17074 l)⟩)
    exact alg_111 lift_compatibility_1 hq
  refine ⟨Ω, inferInstance, inferInstance, X, r + 1, R, ha, dedekind_bound_of_eliminant, h_loc_22393, fun l => ⟨h_loc_21684 l, h_le_3251 l⟩, ?_, ?_⟩
  · intro V hV p hp
    exact algebraic_over_adjoin_range hΦ.1 Z hZc hB R h_loc_13445 (fun l _ => h_le_3251 l) hR₁ V (fun l _ => hV l) p hp
  · intro F hF wed_100
    let s : Fin (r + 1) × Fin Φ.n → MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ :=
      fun q => ∑ j, rename h_loc_4443 (pderiv (Sum.inr j) (h_loc_7356 q.1)) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (q.2, j))))
    have hlo_119 : ∀ q : Fin (r + 1) × Fin Φ.n, aeval w (s q) = Φ.D q.2 (aeval x (R q.1)) := by
      intro q
      have hD := IntegralExtensions_2.derivation_aeval_eq_sum ((Φ.D q.2).restrictScalars ℤ)
        (Sum.elim (fun j => algebraMap k K (c j)) x) (h_loc_7356 q.1)
      rw [Fintype.sum_sum_type] at hD
      simp only [Sum.elim_inl, Sum.elim_inr, Derivation.coe_restrictScalars, Derivation.map_algebraMap, smul_zero,
        Finset.sum_const_zero, zero_add, smul_eq_mul] at hD
      rw [show aeval x (R q.1) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) (h_loc_7356 q.1) from
        aeval_partial_specialization_1 c x (h_loc_7356 q.1)]
      refine Eq.trans ?_ hD.symm
      simp only [s, map_sum, map_mul, aeval_X, h_loc_9738, mul_zero, Finset.sum_const_zero, zero_add]
      rfl
    have h_ne_zero_245 : ∀ q : Fin (r + 1) × Fin Φ.n,
        aeval W (s q) = ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j) := by
      intro q
      simp only [s, map_sum, map_mul, aeval_X, h_loc_12218, hpd, aeval_partial_specialization_1]
      exact Finset.sum_congr rfl fun j _ => by rw [h_mem_828]
    have h_ne_zero_193 : Bounded_1 (G^[50] m) (aeval s F) := by
      have hβ : ∀ q : Fin (r + 1) × Fin Φ.n, Bounded_1 (2 * G (G m) + 1 + (r + 1)) (s q) := fun q => by
        have h := bounded_sum_on_left_ray Finset.univ (fun j : Fin (r + 1) => rename h_loc_4443 (pderiv (Sum.inr j) (h_loc_7356 q.1)) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (q.2, j))))) fun j _ =>
          bounded_mul (bounded_rename_2 h_loc_4443 (bounded_pderiv _ (bounded_rename_2 (f q.1) (h_arg_8570 q.1)))) (bounded_mv_polynomial_x _)
        simpa using h
      refine derivation_coordinate_membership_transfer ?_ (bounded_polynomial_aeval hF s hβ)
      have hr : r + 1 ≤ G (G m) := by
        have h1 := hΦ.2.1
        have h2 := (polynomial_presentation_property G h_loc_19712).1 m
        have h3 := (polynomial_presentation_property G h_loc_19712).1 (G m)
        omega
      exact linear_combination_le_growth_iterate h_loc_19712 m (r + 1) hr
    have hcomp : ∀ (A : Type) [CommRing A] (z : γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) → A),
        aeval z (aeval s F) = aeval (fun q => aeval z (s q)) F := fun A _ z => by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have h1 : O.valuation (aeval w (aeval s F)) < 1 := by
      rw [hcomp, show (fun q => aeval w (s q)) = fun q => Φ.D q.2 (aeval x (R q.1)) from funext hlo_119]
      exact wed_100
    have h2 := h_loc_1408 (aeval s F) h_ne_zero_193 h1
    rwa [hcomp, show (fun q => aeval W (s q)) = fun q => ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j)
      from funext h_ne_zero_245] at h2


end valuation_tuple_compatibility
end Corollaries_1.LogCotangent_1
