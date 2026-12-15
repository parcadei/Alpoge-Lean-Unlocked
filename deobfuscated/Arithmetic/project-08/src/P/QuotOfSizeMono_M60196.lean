module
public import P.WeightedFiltrationOfAbsoluteValue_M16056
public import P.StandardMonomialFamily_M01572
import P.PartialMatrixCoeffEqZero_M60803

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.ArithmeticSpecialization_3
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1 Finset

def polynomial_complexity_bound_3 (I : ℕ) : ℕ := (I + 10) ^ 10

theorem polynomial_boundedness_rules (hB : bombieri_lang_height_conjecture_1) {σ τ : Type} :
    (∀ {g g' : ℕ} {p : MvPolynomial σ ℤ}, g ≤ g' → Bounded_1 g p → Bounded_1 g' p) ∧
    (∀ {g : ℕ}, Bounded_1 g (0 : MvPolynomial σ ℤ)) ∧ (∀ i : σ, Bounded_1 1 (MvPolynomial.X i : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ}, 1 ≤ g → Bounded_1 g (1 : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, Bounded_1 g p → Bounded_1 g (-p)) ∧
    (∀ {g : ℕ} {p q : MvPolynomial σ ℤ}, Bounded_1 g p → Bounded_1 g q → Bounded_1 (g + 1) (p + q)) ∧
    (∀ {g g' : ℕ} {p q : MvPolynomial σ ℤ}, Bounded_1 g p → Bounded_1 g' q → Bounded_1 (g + g') (p * q)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, Bounded_1 g p → ∀ f : σ → τ, Bounded_1 g (MvPolynomial.rename f p)) := by
  refine ⟨fun hg h => (hB σ τ _ _ _ 0).1 hg h, (hB σ τ _ 0 0 0).2.1, (hB σ τ 0 0 0 0).2.2.1,
    fun hg => ?_, fun h => (hB σ τ _ 0 _ 0).2.2.2.2.1 h, fun hp hq => (hB σ τ _ 0 _ _).2.2.2.2.2.1 hp hq,
    fun hp hq => (hB σ τ _ _ _ _).2.2.2.2.2.2.1 hp hq, fun h f => (hB σ τ _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 h f⟩
  rw [← MvPolynomial.C_1]
  exact (hB σ τ _ 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow.trans (Nat.pow_le_pow_right (by norm_num) (Nat.zero_le _)))

theorem rational_eval_of_mul_eq {τ L : Type} [CommRing L] {g : ℕ} (w : τ → L) {u : L}
    (a b : MvPolynomial τ ℤ) (ha : Bounded_1 g a) (hb : Bounded_1 g b) (analytic_polynomial_condition_of_special_linear : MvPolynomial.aeval w b ≠ 0)
    (hab : MvPolynomial.aeval w b * u = MvPolynomial.aeval w a) : Quo_100 g w u :=
  ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩

theorem quotient_size_reindex (hB : bombieri_lang_height_conjecture_1) {τ τ' L : Type} [CommRing L] {g : ℕ} (w : τ → L)
    (w' : τ' → L) (f : τ' → τ) (hf : ∀ p, w' p = w (f p)) {u : L} (h : Quo_100 g w' u) : Quo_100 g w u := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := h
  have hw : w ∘ f = w' := funext fun p => (hf p).symm
  refine ⟨MvPolynomial.rename f a, MvPolynomial.rename f b, (polynomial_boundedness_rules hB (τ := τ)).2.2.2.2.2.2.2 ha f,
    (polynomial_boundedness_rules hB (τ := τ)).2.2.2.2.2.2.2 hb f, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename, hw]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, hw]

theorem quot_of_size_mono (hB : bombieri_lang_height_conjecture_1) {τ L : Type} [CommRing L] {g g' : ℕ} (hg : g ≤ g') (w : τ → L)
    {u : L} (h : Quo_100 g w u) : Quo_100 g' w u := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := h
  exact ⟨a, b, (polynomial_boundedness_rules hB (τ := τ)).1 hg ha, (polynomial_boundedness_rules hB (τ := τ)).1 hg hb, analytic_polynomial_condition_of_special_linear, hab⟩

theorem quot_of_size_pair (hB : bombieri_lang_height_conjecture_1) {τ L : Type} [CommRing L] [Nontrivial L] (w : τ → L)
    (p p' : τ) : Quo_100 2 w (w p) ∧ Quo_100 2 w (w p - w p') ∧ Quo_100 2 w 1 := by
  obtain ⟨hmono, -, hX, h1, hneg, log_height_add_le_of_finrank_le, -, -⟩ := polynomial_boundedness_rules hB (σ := τ) (τ := τ)
  have h12 : Bounded_1 2 (1 : MvPolynomial τ ℤ) := h1 (by norm_num)
  have analytic_polynomial_condition_of_special_linear : MvPolynomial.aeval w (1 : MvPolynomial τ ℤ) ≠ 0 := by simp
  refine ⟨⟨MvPolynomial.X p, 1, hmono (by norm_num) (hX p), h12, analytic_polynomial_condition_of_special_linear, by simp⟩,
    ⟨MvPolynomial.X p + -MvPolynomial.X p', 1, log_height_add_le_of_finrank_le (hX p) (hneg (hX p')), h12, analytic_polynomial_condition_of_special_linear, ?_⟩,
    ⟨1, 1, h12, h12, analytic_polynomial_condition_of_special_linear, by simp⟩⟩
  simp [sub_eq_add_neg]

theorem standard_monomial_bound_of_bombieri_lang (hB : bombieri_lang_height_conjecture_1) {k K : Type} [Field k] [Field K] [Algebra k K]
    {𝓑 : Med_100 k K} {M : Type} [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) (o : M)
    (a₀ a₁ : 𝓑.sta_100) {n : ℕ} (Φ : Fin n → K) (coefficient_ring_hom h_arg_7410 : 𝓑.sta_100 → Fin n) (hs : ∀ b, Φ (coefficient_ring_hom b) = 𝓑.s b)
    (hd : ∀ b, Φ (h_arg_7410 b) = 𝓑.D (𝓑.s b)) (ho : o ∉ Set.range j)
    (dif_105 : (Matrix.of fun b c => exi_110 P (.inr (j c)) b).det ≠ 0)
    (h_loc_17015 : ∀ a, ∀ i ∉ Set.range j, dual_number_eval_1 P j a i ≠ 0) :
    Quo_100 (polynomial_complexity_bound_3 (Fintype.card 𝓑.sta_100)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
        (Matrix.of fun b c => exi_110 P (.inr (j c)) b).det ∧
      (∀ a, ∀ i ∉ Set.range j, Quo_100 (polynomial_complexity_bound_3 (Fintype.card 𝓑.sta_100))
        (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) (dual_number_eval_1 P j a i)) ∧
      ∀ i ∉ insert o (Set.range j),
        Quo_100 (polynomial_complexity_bound_3 (Fintype.card 𝓑.sta_100)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (tangent_minor_cross_identity P j o a₀ a₁ i) ∧
        Quo_100 (polynomial_complexity_bound_3 (Fintype.card 𝓑.sta_100)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (P.pd (.inr i) (tangent_minor_cross_identity P j o a₀ a₁ i)) ∧
        Quo_100 (polynomial_complexity_bound_3 (Fintype.card 𝓑.sta_100)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) := by
  classical
  set w : M × Fin n → P.L := fun p => P.x (.inr p.1) (Φ p.2) with hw
  obtain ⟨hmono, house_zero_2, hX, h1, hneg, log_height_add_le_of_finrank_le, hmul, -⟩ := polynomial_boundedness_rules hB (σ := M × Fin n) (τ := M × Fin n)
  set I := Fintype.card 𝓑.sta_100 with hI
  let MX : Matrix 𝓑.sta_100 𝓑.sta_100 (MvPolynomial (M × Fin n) ℤ) :=
    Matrix.of fun b c => MvPolynomial.X (j c, coefficient_ring_hom b)
  set orbit_approximation : Matrix 𝓑.sta_100 𝓑.sta_100 P.L := Matrix.of fun b c => exi_110 P (.inr (j c)) b with h_loc_24619
  let f : MvPolynomial (M × Fin n) ℤ →+* P.L := (MvPolynomial.aeval w).toRingHom
  have hfe : ∀ q, MvPolynomial.aeval w q = f q := fun q => rfl
  have hfX : ∀ p, f (MvPolynomial.X p) = w p := fun p => by simp [f]
  have hf : f.mapMatrix MX = orbit_approximation := by
    ext b c
    simp [MX, orbit_approximation, hfX, hw, hs, exi_110]
  have h_loc_3551 : f MX.det = orbit_approximation.det := by rw [RingHom.map_det, hf]
  have h_loc_645 : ∀ a b, f (MX.adjugate a b) = orbit_approximation.adjugate a b := fun a b => by
    rw [← hf, ← RingHom.map_adjugate]
    rfl
  set D := orbit_approximation.det with hD
  have h_loc_14607 : IsUnit D := isUnit_iff_ne_zero.2 dif_105
  have hdc : ∀ a b, D * complex_matrix_coefficient P j a b = orbit_approximation.adjugate a b := by
    intro a b
    change D * orbit_approximation⁻¹ a b = _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Ring.mul_inverse_cancel _ h_loc_14607, one_mul]
  let num : 𝓑.sta_100 → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, coefficient_ring_hom b)
  let h_loc_1737 : 𝓑.sta_100 → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, h_arg_7410 b)
  have hnum : ∀ a i, f (num a i) = D * dual_number_eval_1 P j a i := by
    intro a i
    simp only [num, map_sum, map_mul, h_loc_645, hfX, dual_number_eval_1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hs, exi_110]
  have h_loc_18637 : ∀ a, ∀ i ∉ Set.range j, f (h_loc_1737 a i) = D * P.pd (.inr i) (dual_number_eval_1 P j a i) := by
    intro a i hi
    rw [w_arith.tower_pairing_criterion.finite_feature_condition.FiniteMatrixSums_4.dual_eval_eq_sum_coordinates P j hi]
    simp only [h_loc_1737, map_sum, map_mul, h_loc_645, hfX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hd]
  set A := I * (1 + I) with hA
  have hentry : ∀ b c, Bounded_1 1 (MX b c) := fun b c => hX _
  have h_loc_6354 : Bounded_1 A MX.det := by
    have := (hB (M × Fin n) 𝓑.sta_100 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 MX hentry
    simpa [hA, hI, add_comm] using this
  have h_le_6499 : ∀ a b, Bounded_1 A (MX.adjugate a b) := by
    intro a b
    rw [Matrix.adjugate_apply]
    have h_loc_576 : ∀ r c, Bounded_1 1 ((MX.updateRow b (Pi.single a 1)) r c) := by
      intro r c
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact h1 le_rfl
        · exact house_zero_2
      · exact hentry r c
    have := (hB (M × Fin n) 𝓑.sta_100 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h_loc_576
    simpa [hA, hI, add_comm] using this
  set B := A + 1 + I with h_arg_4920
  have h_loc_16756 : ∀ (t : 𝓑.sta_100 → MvPolynomial (M × Fin n) ℤ), (∀ b, Bounded_1 (A + 1) (t b)) →
      Bounded_1 B (∑ b, t b) := by
    intro t ht
    have := ((hB (M × Fin n) 𝓑.sta_100 (A + 1) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ t
      fun b _ => ht b).1
    simpa [h_arg_4920, hI] using this
  have h_loc_16654 : ∀ a i, Bounded_1 B (num a i) := fun a i => h_loc_16756 _ fun b => hmul (h_le_6499 a b) (hX _)
  have h_loc_1204 : ∀ a i, Bounded_1 B (h_loc_1737 a i) := fun a i => h_loc_16756 _ fun b => hmul (h_le_6499 a b) (hX _)
  have h_loc_20303 : Bounded_1 B MX.det := hmono (by omega) h_loc_6354
  have hQ : 4 * B + 1 ≤ polynomial_complexity_bound_3 I := by
    have h3 : 4 * B + 1 ≤ (I + 10) ^ 3 := by
      simp only [h_arg_4920, hA]
      ring_nf
      nlinarith [Nat.zero_le I]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have height_linear_forms_le : ∀ {g : ℕ} {q : MvPolynomial (M × Fin n) ℤ}, g ≤ 4 * B + 1 → Bounded_1 g q →
      Bounded_1 (polynomial_complexity_bound_3 I) q := fun hg hq => hmono (hg.trans hQ) hq
  have h_loc_11625 : ∀ a, ∀ i ∉ Set.range j, f (num a i) ≠ 0 := fun a i hi => by
    rw [hnum]; exact mul_ne_zero dif_105 (h_loc_17015 a i hi)
  refine ⟨rational_eval_of_mul_eq w MX.det 1 (height_linear_forms_le (by omega) h_loc_20303) (height_linear_forms_le (g := 1) (by omega) (h1 le_rfl))
      (by simp) (by simp only [hfe]; rw [h_loc_3551, map_one, one_mul]), fun a i hi => ?_, fun i hi => ?_⟩
  · exact rational_eval_of_mul_eq w (num a i) MX.det (height_linear_forms_le (by omega) (h_loc_16654 a i)) (height_linear_forms_le (by omega) h_loc_20303)
      (by rw [hfe, h_loc_3551]; exact dif_105) (by simp only [hfe]; rw [h_loc_3551, hnum])
  have hij : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
  have h_loc_3846 : o ≠ i := fun h => hi (h ▸ Set.mem_insert _ _)
  have h_loc_11741 := h_loc_17015 a₀ i hij
  have h_loc_5150 := h_loc_17015 a₁ i hij
  have h_loc_10671 := h_loc_17015 a₀ o ho
  have h_loc_17959 := h_loc_17015 a₁ o ho
  have exists_bounded_automorphy_factor_1 := w_arith.tower_pairing_criterion.finite_feature_condition.FiniteMatrixSums_4.fiber_sum_eq_coordinate P j a₀ a₁ hij h_loc_3846 h_loc_11741 h_loc_10671 h_loc_17959
  have h_loc_20413 : P.pd (.inr i) (tangent_minor_cross_identity P j o a₀ a₁ i) = finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i * dual_number_eval_1 P j a₀ i := by
    unfold Corollaries_1.Curves_1.finsum_over_fiber_eq_base_add_ite
    rw [div_mul_cancel₀ _ h_loc_11741]
  set W := num a₀ i * h_loc_1737 a₁ i + -(num a₁ i * h_loc_1737 a₀ i) with hW
  have h_loc_4403 : Bounded_1 (B + B + 1) W := log_height_add_le_of_finrank_le (hmul (h_loc_16654 _ _) (h_loc_1204 _ _)) (hneg (hmul (h_loc_16654 _ _) (h_loc_1204 _ _)))
  have h_loc_18103 : f W = D ^ 2 * (dual_number_eval_1 P j a₀ i * P.pd (.inr i) (dual_number_eval_1 P j a₁ i) -
      dual_number_eval_1 P j a₁ i * P.pd (.inr i) (dual_number_eval_1 P j a₀ i)) := by
    rw [hW, map_add, map_neg, map_mul, map_mul, hnum, hnum, h_loc_18637 _ _ hij, h_loc_18637 _ _ hij]
    ring
  have h_loc_1374 := h_loc_11625 a₀ i hij
  have h_loc_15659 := h_loc_11625 a₁ o ho
  have h_loc_1988 := h_loc_11625 a₁ i hij
  refine ⟨?_, ?_, ?_⟩
  · refine rational_eval_of_mul_eq w (num a₁ i * num a₀ o) (num a₁ o * num a₀ i)
      (height_linear_forms_le (by omega) (hmul (h_loc_16654 _ _) (h_loc_16654 _ _))) (height_linear_forms_le (by omega) (hmul (h_loc_16654 _ _) (h_loc_16654 _ _)))
      (by rw [hfe, map_mul]; exact mul_ne_zero h_loc_15659 h_loc_1374) ?_
    simp only [hfe, map_mul, hnum]
    unfold tangent_minor_cross_identity
    field_simp
  · refine rational_eval_of_mul_eq w (num a₀ o * W) (num a₁ o * (num a₀ i * num a₀ i))
      (height_linear_forms_le (by omega) (hmul (h_loc_16654 _ _) h_loc_4403))
      (height_linear_forms_le (by omega) (hmul (h_loc_16654 _ _) (hmul (h_loc_16654 _ _) (h_loc_16654 _ _))))
      (by rw [hfe, map_mul, map_mul]; exact mul_ne_zero h_loc_15659 (mul_ne_zero h_loc_1374 h_loc_1374)) ?_
    simp only [hfe, map_mul, hnum, h_loc_18103]
    rw [h_loc_20413, exists_bounded_automorphy_factor_1]
    field_simp
  · refine rational_eval_of_mul_eq w (num a₀ o * W * MX.det) (num a₁ o * (num a₀ i * num a₀ i * num a₀ i))
      (height_linear_forms_le (by omega) (hmul (hmul (h_loc_16654 _ _) h_loc_4403) h_loc_20303))
      (height_linear_forms_le (by omega) (hmul (h_loc_16654 _ _) (hmul (hmul (h_loc_16654 _ _) (h_loc_16654 _ _)) (h_loc_16654 _ _))))
      (by rw [hfe, map_mul, map_mul, map_mul]; exact mul_ne_zero h_loc_15659 (mul_ne_zero (mul_ne_zero h_loc_1374 h_loc_1374) h_loc_1374)) ?_
    simp only [hfe, map_mul, hnum, h_loc_18103, h_loc_3551]
    rw [exists_bounded_automorphy_factor_1]
    field_simp


theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem ht_zero {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  change Height.logHeight₁ (0 : F) / _ = 0
  rw [Height.logHeight₁_zero, zero_div]

theorem ht_one_eq_zero {F : Type} [Field F] [NumberField F] : ht (1 : F) = 0 := by
  change Height.logHeight₁ (1 : F) / _ = 0
  rw [Height.logHeight₁_one, zero_div]

theorem bivariate_height_nonneg_2 {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _

theorem value_zero {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : poi_100 F K) : value_1 O (0 : K) = 0 := by
  have h0 : (0 : K) ∈ O.1 := O.1.zero_mem
  unfold value_1
  split_ifs
  have hspec := (O.2.2 0 h0).choose_spec
  set c := (O.2.2 0 h0).choose
  by_contra eva_108
  rw [zero_sub, Valuation.map_neg] at hspec
  have h1 : O.1.valuation (algebraMap F K c⁻¹) ≤ 1 := (O.1.valuation_le_one_iff _).2 (O.2.1 c⁻¹)
  have height_bound_prod : O.1.valuation (algebraMap F K c) * O.1.valuation (algebraMap F K c⁻¹) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, mul_inv_cancel₀ eva_108, map_one, Valuation.map_one]
  have := mul_le_of_le_one_right' (a := O.1.valuation (algebraMap F K c)) h1
  rw [height_bound_prod] at this
  exact absurd (lt_of_le_of_lt this hspec) (lt_irrefl _)

theorem iterate_growth_bounds_2 (hbl : iterate_and_jump_growth_laws) {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (g k : ℕ) :
    (∀ i ≤ 105, ∀ b ≤ g + k, G^[i] b ≤ G^[110] (g + k)) ∧ (∀ i ≤ 105, ∀ b ≤ g, G^[i] b ≤ G^[110] g) ∧
      G^[110] g ≤ G^[110] (g + k) ∧ g + k + 1 ≤ G^[110] g + k ∧ g + k + 1 ≤ G^[110] (g + k) ∧
      10 ^ 6 * 2 ^ g ≤ G^[110] g ∧ 1000 * G^[110] (g + k) ^ 10 ≤ G' (g + k) ∧ 1000 * G^[110] g ^ 10 ≤ G' g := by
  obtain ⟨hlo_168, hJ'⟩ := blo_104
  obtain ⟨hlt, -, -, hmono, h_arg_3746, h_loc_102, -, -, h_loc_18270, -, -⟩ := hbl G hlo_168
  have bounded_field_representation_one : ∀ b, G b ≤ G^[110] b := fun b => by
    simpa using hmono 1 110 b b (by norm_num) le_rfl
  have key : ∀ b, 1000 * G^[110] b ^ 10 ≤ G' b := fun b => by
    set T := G^[110] b with hT
    have h2 : T * T ≤ G^[111] b := (h_arg_3746 110 b _ _ le_rfl le_rfl).2.1
    have h4 : T * T * (T * T) ≤ G^[112] b := (h_arg_3746 111 b _ _ h2 h2).2.1
    have h2' : T * T ≤ G^[112] b := h2.trans (hmono 111 112 b b (by norm_num) le_rfl)
    have h_loc_9582 : T * T * (T * T) * (T * T * (T * T)) ≤ G^[113] b := (h_arg_3746 112 b _ _ h4 h4).2.1
    have h_le_1353 : T * T ≤ G^[113] b := h2'.trans (hmono 112 113 b b (by norm_num) le_rfl)
    have hlo_156 : T * T * (T * T) * (T * T * (T * T)) * (T * T) ≤ G^[114] b :=
      (h_arg_3746 113 b _ _ h_loc_9582 h_le_1353).2.1
    have hk : 1000 ≤ G^[114] b :=
      le_trans (by norm_num) ((h_loc_102 b).trans (hmono 3 114 b b (by norm_num) le_rfl))
    have h5 : 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) ≤ G^[115] b :=
      (h_arg_3746 114 b _ _ hk hlo_156).2.1
    have abv_100 : G^[115] b ≤ G^[99 ^ 2] b := hmono 115 (99 ^ 2) b b (by norm_num) le_rfl
    have h7 : jump_1 G b ≤ G' b := by simpa using hJ' b
    calc 1000 * T ^ 10 = 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) := by ring
      _ ≤ G' b := h5.trans (abv_100.trans ((h_loc_18270 2 (by norm_num) b).trans h7))
  refine ⟨fun i hi b hb => hmono i 110 b (g + k) (by omega) hb,
    fun i hi b hb => hmono i 110 b g (by omega) hb,
    hmono 110 110 g (g + k) le_rfl (by omega), ?_, ?_, ?_, key _, key _⟩
  · have := (hlt g).trans_le (bounded_field_representation_one g)
    omega
  · have := (hlt (g + k)).trans_le (bounded_field_representation_one (g + k))
    omega
  · have h2g : 2 ^ g ≤ G^[1] g := (h_arg_3746 0 g g g le_rfl le_rfl).2.2.2.1
    have h_le_7161 : 2 ^ g ≤ G^[3] g := h2g.trans (hmono 1 3 g g (by norm_num) le_rfl)
    have abv_100 : 10 ^ 6 ≤ G^[3] g := le_trans (by norm_num) (h_loc_102 g)
    exact ((h_arg_3746 3 g _ _ abv_100 h_le_7161).2.1).trans (hmono 4 110 g g (by norm_num) le_rfl)

theorem submodule_limit_model_mono_1 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_13737, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_13737 i j).trans hH,
    fun j => (hBc j).trans hH, he⟩

theorem enlarge_size_bound {G : ℕ → ℕ} (hrep : chart_representation_and_extension_laws G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {𝓑 : Med_100 F K} {P₀ : F[X][X]} {y : K} {g g' : ℕ} {H₀ H' : ℝ} (log_height_le_of_size_bound : Sized_1 𝓑 P₀ y g H₀)
    (hg : g ≤ g') (hH : H₀ ≤ H') {f : K} (hf : SubmoduleLimitModel F 𝓑.t y g' H' f) :
    SubmoduleLimitModel F 𝓑.t y (G g') (G g' * (1 + H')) (𝓑.D f) ∧ ∃ B : Set (poi_100 F K), B.encard ≤ G g' ∧
      ∀ O ∉ B, ht (value_1 O f) ≤ G g' * (1 + H' + ht (value_1 O 𝓑.t) + ht (value_1 O y)) := by
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g' H' log_height_le_of_size_bound.model 𝓑.derivation_eq
    ⟨log_height_le_of_size_bound.degree.1.trans hg, fun i => (log_height_le_of_size_bound.degree.2 i).trans hg⟩ (log_height_le_of_size_bound.height_le.trans hH)
  obtain ⟨h_arg_3746, house_zero_2, -⟩ := hab f f hf hf
  refine ⟨h_arg_3746 _ (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
  by_cases eq_zero_of_rat_mul_integral : f = 0
  · refine ⟨∅, by simp, fun O _ => ?_⟩
    rw [eq_zero_of_rat_mul_integral, value_zero O, ht_zero]
    have h_le_7456 : 0 ≤ H' := (bivariate_height_nonneg_2 P₀).trans (log_height_le_of_size_bound.height_le.trans hH)
    have := ht_nonneg (value_1 O 𝓑.t)
    have := ht_nonneg (value_1 O y)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · refine ⟨_, house_zero_2 eq_zero_of_rat_mul_integral, fun O hO => ?_⟩
    simp only [Set.mem_ofPred_eq, not_or, not_lt] at hO
    exact hO.2

theorem submodule_limit_model_pow_1 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g : ℕ}
    {H₀ : ℝ} (h_loc_107 : 0 ≤ H₀) {j : ℕ} (hj : j ≤ g) : SubmoduleLimitModel F t y g H₀ (t ^ j) := by
  refine ⟨Polynomial.C (Polynomial.X ^ j), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp,
    fun i l => ?_,
    fun l => ?_, by rw [Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    · simpa using hj
    · simp
  · rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]
      split_ifs
      · rw [ht_one_eq_zero]; exact h_loc_107
      · rw [ht_zero]; exact h_loc_107
    · rw [Polynomial.coeff_zero, ht_zero]; exact h_loc_107
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [ht_one_eq_zero]; exact h_loc_107
    · rw [ht_zero]; exact h_loc_107

theorem standard_monomial_model_bound {G : ℕ → ℕ} (hrep : chart_representation_and_extension_laws G) (hG : ∀ b, b < G b) {F K : Type} [Field F]
    [NumberField F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ : ℝ}
    (log_height_le_of_size_bound : Sized_1 𝓑 P₀ y g H₀) (hg : 2 ≤ g) :
    SubmoduleLimitModel F 𝓑.t y g H₀ 𝓑.t ∧ ∀ a, SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) ∧
      SubmoduleLimitModel F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s a)) := by
  have h_loc_107 : 0 ≤ H₀ := (bivariate_height_nonneg_2 P₀).trans log_height_le_of_size_bound.height_le
  have h_le_422 : g ≤ G g := (hG g).le
  refine ⟨by simpa using submodule_limit_model_pow_1 (t := 𝓑.t) (y := y) (F := F) h_loc_107 (j := 1) (by omega),
    fun a => ?_⟩
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g H₀ log_height_le_of_size_bound.model 𝓑.derivation_eq log_height_le_of_size_bound.degree log_height_le_of_size_bound.height_le
  have hj : (a.2 : ℕ) ≤ g := by
    have h1 := a.2.isLt
    have h2 := log_height_le_of_size_bound.degree_le_card_standard_monomials a.1
    omega
  have hs : SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) :=
    (hab _ _ (submodule_limit_model_pow_1 h_loc_107 hj) (log_height_le_of_size_bound.basis a.1).2).1 _ (Or.inr (Or.inl rfl))
  refine ⟨hs, ?_⟩
  have continuous_matrix_eq : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hG g; omega)
  have h_le_121 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  obtain ⟨-, hab'⟩ := hrep F K P₀ 𝓑.t y 𝓑.D (G g) (G g * (1 + H₀)) log_height_le_of_size_bound.model 𝓑.derivation_eq
    ⟨log_height_le_of_size_bound.degree.1.trans h_le_422, fun i => (log_height_le_of_size_bound.degree.2 i).trans h_le_422⟩ (log_height_le_of_size_bound.height_le.trans h_le_121)
  exact (hab' _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))

open Height in
theorem ht_add_le_add_log_two {E : Type} [Field E] [NumberField E] (x y : E) :
    ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have exists_ring_maps_with_nilpotent_images : ((totalWeight E : ℕ) : ℝ) = finrank ℚ E := by
    exact_mod_cast totalWeight_eq_finrank E
  have h := logHeight₁_add_le x y
  rw [exists_ring_maps_with_nilpotent_images] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

theorem height_nat_cast_1 {E : Type} [Field E] [NumberField E] (c : ℕ) : ht (c : E) ≤ c := by
  induction c with
  | zero => rw [Nat.cast_zero, ht_zero, Nat.cast_zero]
  | succ c ih =>
    have h := ht_add_le_add_log_two (c : E) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [ht_one_eq_zero] at h
    push_cast
    linarith

theorem nested_product_mono {X Y T H₀ H : ℝ} (hX : 0 ≤ X) (h_loc_732 : X ≤ T) (hY : 0 ≤ Y) (h_loc_12477 : Y ≤ T)
    (h_loc_107 : 0 ≤ H₀) (h_loc_20275 : H₀ ≤ H) : X * (1 + Y * (1 + H₀)) ≤ T * (1 + T * (1 + H)) := by
  have h1 : Y * (1 + H₀) ≤ T * (1 + H) := mul_le_mul h_loc_12477 (by linarith) (by linarith) (hY.trans h_loc_12477)
  have h2 : 0 ≤ Y * (1 + H₀) := mul_nonneg hY (by linarith)
  exact mul_le_mul h_loc_732 (by linarith) (by linarith) (hX.trans h_loc_732)

theorem mul_one_add_height_le {X T H₀ H : ℝ} (hX : 0 ≤ X) (h_loc_732 : X ≤ T) (hT : 1 ≤ T) (h_loc_107 : 0 ≤ H₀)
    (h_loc_20275 : H₀ ≤ H) : X * (1 + H₀) ≤ T * (1 + T * (1 + H)) := by
  refine le_trans ?_ (nested_product_mono hX h_loc_732 zero_le_one hT h_loc_107 h_loc_20275)
  nlinarith

theorem submodule_limit_of_bounds {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {a T G' : ℕ} {b H : ℝ} (h : SubmoduleLimitModel F t y a b f) (ha : a ≤ T) (hb : b ≤ T * (1 + T * (1 + H)))
    (hT : 2 * T ^ 2 ≤ G') (hH : 0 ≤ H) : SubmoduleLimitModel F t y G' (G' * (1 + H)) f := by
  have h_loc_10516 : T ≤ T ^ 2 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0]
    · exact Nat.le_self_pow (by norm_num) T
  refine submodule_limit_model_mono_1 h (by omega) (hb.trans ?_)
  have h1 : (T : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast h_loc_10516
  have h2 : 2 * (T : ℝ) ^ 2 ≤ G' := by exact_mod_cast hT
  have h3 : 0 ≤ (T : ℝ) ^ 2 * H := by positivity
  have h4 : 2 * (T : ℝ) ^ 2 * (1 + H) ≤ G' * (1 + H) := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

end Corollaries_1.Curves_1.ArithmeticSpecialization_3
