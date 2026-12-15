module
public import P.ExistsBoundedCounterexampleCondition_M51891

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Finset Corollaries_1.Curves_1.NumberFieldPolynomialEvaluation

section CommonModulusApproximation_1
variable {G : ℕ → ℕ}

private def genus_factorial_bound (g : ℕ) : ℕ := 3 * (g.factorial * (g * (g + 3) + 3) + 1)

private def genus_height_bound (g : ℕ) : ℕ := g * (g + 5) + 4

private def distinguished_coordinate_monomial (g : ℕ) : ℕ := (g + 1) ^ 2 * (genus_factorial_bound g + 6)

private def genus_degree_factorial_bound (g D : ℕ) : ℕ :=
  2 * ((2 * D).factorial + 1) + (distinguished_coordinate_monomial g * genus_height_bound g) ^ (4 ^ (2 * D))

private def factorial_genus_degree_bound (g D : ℕ) : ℕ :=
  D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (genus_degree_factorial_bound g D + 3)) ^ D + 1) + 1

private lemma witt_level_representation_bound (g X : ℕ) (hX : distinguished_coordinate_monomial g ≤ X) (h1 : 1 ≤ X) :
    (g + 1) * ((g + 1) * (genus_factorial_bound g + 2 * X ^ 3 + 1) + 1 + 1) + 1 ≤ X ^ 4 := by
  have hY : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ h1
  unfold distinguished_coordinate_monomial at hX
  generalize hS : genus_factorial_bound g = S at hX ⊢
  have ha : 1 ≤ g + 1 := by omega
  generalize g + 1 = a at ha hX ⊢
  generalize hY' : X ^ 3 = Y at hY
  have h_loc_7209 : X ^ 4 = X * Y := by rw [← hY']; ring
  rw [h_loc_7209]
  have e1 : S + 2 * Y + 4 ≤ (S + 6) * Y := by nlinarith
  have e2 : a * (a * (S + 2 * Y + 1) + 1 + 1) + 1 ≤ a ^ 2 * (S + 2 * Y + 4) := by nlinarith
  have spe_100 : a ^ 2 * (S + 2 * Y + 4) ≤ a ^ 2 * ((S + 6) * Y) := Nat.mul_le_mul_left _ e1
  have finite_prime_condition_of_max_valuation_diff : a ^ 2 * ((S + 6) * Y) ≤ X * Y := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hX
  omega

private lemma le_prime_power_window_8 (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private lemma monotone_iterate_window_2 (hG : Num_100 G) (b : ℕ) : Monotone fun i => G^[i] b :=
  monotone_nat_of_le_succ fun i => by
    simp only [Function.iterate_succ_apply']
    exact le_prime_power_window_8 hG _

private lemma le_iterate_of_prime_power_window (hG : Num_100 G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (monotone_iterate_window_2 hG b hij)

private lemma pow_le_prime_power_window (hG : Num_100 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x ^ y ≤ G B :=
  calc x ^ y ≤ (B + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma mul_le_window (hG : Num_100 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x * y ≤ G B :=
  calc x * y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma add_le_window (hG : Num_100 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x + y ≤ G B :=
  calc x + y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma add_le_next_iterate (hG : Num_100 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact add_le_window hG hx hy

private lemma mul_le_succ_iterate (hG : Num_100 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact mul_le_window hG hx hy

private lemma pow_le_next_window (hG : Num_100 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact pow_le_prime_power_window hG hx hy

private lemma factorial_le_next_iterate (hG : Num_100 G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.factorial_le_pow x).trans (pow_le_prime_power_window hG hx hx)

private lemma le_iterate_prime_power_window (hG : Num_100 G) {c : ℕ} (hc : c ≤ 4) (i b : ℕ) :
    c ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h : 2 ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := hG.2 (G^[i] b)
  omega

private lemma factorial_growth_le_iterate (hG : Num_100 G) (g D : ℕ) :
    factorial_genus_degree_bound g D * (G (g + 2 * D) + (2 * D).factorial + 1) ≤ G^[99] (g + D) := by
  set b := g + D
  have hg : g ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hD : D ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] b := le_iterate_prime_power_window hG (by norm_num) 0 b
  have h2 : 2 ≤ G^[1] b := le_iterate_prime_power_window hG (by norm_num) 0 b
  have h3 : 3 ≤ G^[1] b := le_iterate_prime_power_window hG (by norm_num) 0 b
  have h4 : 4 ≤ G^[1] b := le_iterate_prime_power_window hG (by norm_num) 0 b
  have h5 : 5 ≤ G^[2] b := by simpa using add_le_next_iterate hG h4 h1
  have abv_100 : 6 ≤ G^[2] b := by simpa using add_le_next_iterate hG h3 h3
  have hg1 : g + 1 ≤ G^[2] b := add_le_next_iterate hG (le_iterate_of_prime_power_window hG hg (by norm_num)) h1
  have hg3 : g + 3 ≤ G^[2] b := add_le_next_iterate hG (le_iterate_of_prime_power_window hG hg (by norm_num)) h3
  have h_le_2846 : g * (g + 3) ≤ G^[3] b := mul_le_succ_iterate hG (le_iterate_of_prime_power_window hG hg (by norm_num)) hg3
  have hA : g * (g + 3) + 3 ≤ G^[4] b := add_le_next_iterate hG h_le_2846 (le_iterate_of_prime_power_window hG h3 (by norm_num))
  have hf : g.factorial ≤ G^[1] b := factorial_le_next_iterate hG hg
  have hB : g.factorial * (g * (g + 3) + 3) ≤ G^[5] b :=
      mul_le_succ_iterate hG (le_iterate_of_prime_power_window hG hf (by norm_num)) hA
  have hC : g.factorial * (g * (g + 3) + 3) + 1 ≤ G^[6] b :=
    add_le_next_iterate hG hB (le_iterate_of_prime_power_window hG h1 (by norm_num))
  have hInv : genus_factorial_bound g ≤ G^[7] b := mul_le_succ_iterate hG (le_iterate_of_prime_power_window hG h3 (by norm_num)) hC
  have h_le_3518 : genus_factorial_bound g + 6 ≤ G^[8] b := add_le_next_iterate hG hInv (le_iterate_of_prime_power_window hG abv_100 (by norm_num))
  have hsq : (g + 1) ^ 2 ≤ G^[3] b := pow_le_next_window hG hg1 (le_iterate_of_prime_power_window hG h2 (by norm_num))
  have h_mem_130 : distinguished_coordinate_monomial g ≤ G^[9] b := mul_le_succ_iterate hG (le_iterate_of_prime_power_window hG hsq (by norm_num)) h_le_3518
  have h_loc_5091 : g + 5 ≤ G^[3] b := add_le_next_iterate hG (le_iterate_of_prime_power_window hG hg (by norm_num)) h5
  have h_le_5817 : g * (g + 5) ≤ G^[4] b := mul_le_succ_iterate hG (le_iterate_of_prime_power_window hG hg (by norm_num)) h_loc_5091
  have h_loc_10562 : genus_height_bound g ≤ G^[5] b := add_le_next_iterate hG h_le_5817 (le_iterate_of_prime_power_window hG h4 (by norm_num))
  have h_loc_15176 : distinguished_coordinate_monomial g * genus_height_bound g ≤ G^[10] b :=
      mul_le_succ_iterate hG h_mem_130 (le_iterate_of_prime_power_window hG h_loc_10562 (by norm_num))
  have h2D : 2 * D ≤ G^[1] b := by rw [two_mul]; exact add_le_next_iterate hG hD hD
  have h_le_6974 : 4 ^ (2 * D) ≤ G^[2] b := pow_le_next_window hG h4 h2D
  have hX : (distinguished_coordinate_monomial g * genus_height_bound g) ^ (4 ^ (2 * D)) ≤ G^[11] b :=
    pow_le_next_window hG h_loc_15176 (le_iterate_of_prime_power_window hG h_le_6974 (by norm_num))
  have h_loc_4093 : (2 * D).factorial ≤ G^[2] b := factorial_le_next_iterate hG h2D
  have h_le_7930 : (2 * D).factorial + 1 ≤ G^[3] b := add_le_next_iterate hG h_loc_4093 (le_iterate_of_prime_power_window hG h1 (by norm_num))
  have h2f : 2 * ((2 * D).factorial + 1) ≤ G^[4] b :=
      mul_le_succ_iterate hG (le_iterate_of_prime_power_window hG h2 (by norm_num)) h_le_7930
  have hE : genus_degree_factorial_bound g D ≤ G^[12] b := add_le_next_iterate hG (le_iterate_of_prime_power_window hG h2f (by norm_num)) hX
  have hS : (g + 1) ^ (2 * D) ≤ G^[3] b := pow_le_next_window hG hg1 (le_iterate_of_prime_power_window hG h2D (by norm_num))
  have hS1 : (g + 1) ^ (2 * D) + 1 ≤ G^[4] b := add_le_next_iterate hG hS (le_iterate_of_prime_power_window hG h1 (by norm_num))
  have specialize_rename_eq_aeval : genus_degree_factorial_bound g D + 3 ≤ G^[13] b := add_le_next_iterate hG hE (le_iterate_of_prime_power_window hG h3 (by norm_num))
  have hM : ((g + 1) ^ (2 * D) + 1) * (genus_degree_factorial_bound g D + 3) ≤ G^[14] b :=
    mul_le_succ_iterate hG (le_iterate_of_prime_power_window hG hS1 (by norm_num)) specialize_rename_eq_aeval
  have h_loc_17268 : (((g + 1) ^ (2 * D) + 1) * (genus_degree_factorial_bound g D + 3)) ^ D ≤ G^[15] b :=
    pow_le_next_window hG hM (le_iterate_of_prime_power_window hG hD (by norm_num))
  have h_ne_209 : 2 * (((g + 1) ^ (2 * D) + 1) * (genus_degree_factorial_bound g D + 3)) ^ D ≤ G^[16] b :=
    mul_le_succ_iterate hG (le_iterate_of_prime_power_window hG h2 (by norm_num)) h_loc_17268
  have h_le_6156 : 2 * (((g + 1) ^ (2 * D) + 1) * (genus_degree_factorial_bound g D + 3)) ^ D + 1 ≤ G^[17] b :=
    add_le_next_iterate hG h_ne_209 (le_iterate_of_prime_power_window hG h1 (by norm_num))
  have hDf : D.factorial ≤ G^[1] b := factorial_le_next_iterate hG hD
  have hH : D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (genus_degree_factorial_bound g D + 3)) ^ D + 1) ≤
      G^[18] b := mul_le_succ_iterate hG (le_iterate_of_prime_power_window hG hDf (by norm_num)) h_le_6156
  have h_loc_23420 : factorial_genus_degree_bound g D ≤ G^[19] b := add_le_next_iterate hG hH (le_iterate_of_prime_power_window hG h1 (by norm_num))
  have h_mem_12 : g + 2 * D ≤ G^[2] b := add_le_next_iterate hG (le_iterate_of_prime_power_window hG hg (by norm_num)) h2D
  have h_le_422 : G (g + 2 * D) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply']; exact hG.1 h_mem_12
  have pol_110 : G (g + 2 * D) + (2 * D).factorial ≤ G^[4] b :=
    add_le_next_iterate hG h_le_422 (le_iterate_of_prime_power_window hG h_loc_4093 (by norm_num))
  have hT : G (g + 2 * D) + (2 * D).factorial + 1 ≤ G^[5] b :=
    add_le_next_iterate hG pol_110 (le_iterate_of_prime_power_window hG h1 (by norm_num))
  exact le_iterate_of_prime_power_window hG (mul_le_succ_iterate hG h_loc_23420 (le_iterate_of_prime_power_window hG hT (by norm_num))) (by norm_num)

end CommonModulusApproximation_1

section Main
variable {F L : Type} [Field F] [Field L]

private lemma det_mem_and_map_1 (z : FieldValuedPoint L F) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L)
    (h : ∀ i j, A i j ∈ z.A) : z.val A.det = (A.map z.val).det := by
  let A' : Matrix ι ι z.A := fun i j => ⟨A i j, h i j⟩
  have hA : A = A'.map z.A.subtype := by ext i j; rfl
  have dif_105 : A.det = z.A.subtype A'.det := by rw [hA, RingHom.map_det]; rfl
  rw [dif_105]
  change z.val ((A'.det : z.A) : L) = _
  rw [val_eq_hom_of_mem (A'.det).2, Subtype.coe_eta, RingHom.map_det]
  congr 1
  ext i j
  change z.φ (A' i j) = z.val (A i j)
  rw [val_eq_hom_of_mem (h i j)]



end Main

public theorem number_field_polynomial_bound_43 : arithmetic_specialization_condition := by
  intro _ G G' hL _ hT F K _ _ _ _ 𝓑 P₀ y g H q P z hS hq hN hE e he D β
  classical
  have hG : Num_100 G := hL.1
  have hcard : Fintype.card 𝓑.sta_100 ≤ g := hS.card_le
  have hH : 0 ≤ H := (abc_height_nonneg _).trans (hS.table 0 0 0 0)
  have hme_103 : ∀ j l r, 𝓑.D^[r] (𝓑.dual l) ∈ (q j).1 := by
    intro j l r
    induction r with
    | zero => exact ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact (hq j).1 _ ih
  have h_mem_1748 : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hq j).2.2 _ (Or.inl rfl)).1
  have h_loc_7349 : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => by
    unfold Med_100.s
    exact mul_mem (pow_mem (h_mem_1748 j) _) (hme_103 j b.1 0)
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = value_1 (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  let gen : ℕ → Set P.L := fun k => {a | ∃ j, a = P.x (.inl j) 𝓑.t} ∪
    {a | ∃ j l r, r ≤ k ∧ a = P.x (.inl j) (𝓑.D^[r] (𝓑.dual l))}
  let c : ℝ := G (g + 2 * D) * (1 + H) + (2 * D).factorial + 1
  have continuous_matrix_eq : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 b)
  have hc : 1 ≤ c := by
    have : 0 ≤ (G (g + 2 * D) : ℝ) * (1 + H) := by positivity
    simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
  have h_loc_23224 : ∀ k ≤ 2 * D, ∀ a ∈ gen k, a ∈ z.A ∧ ht (z.val a) ≤ c := by
    intro k hk a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · obtain ⟨h1, h2⟩ := hmem j _ (h_mem_1748 j)
      refine ⟨h1, ?_⟩
      rw [h2]
      have wed_100 := ((hq j).2.2 _ (Or.inl rfl)).2
      have : H ≤ G (g + 2 * D) * (1 + H) := by
        have : (1 : ℝ) ≤ G (g + 2 * D) := by exact_mod_cast continuous_matrix_eq _
        nlinarith
      simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
    · obtain ⟨h1, h2⟩ := hmem j _ (hme_103 j l r)
      refine ⟨h1, ?_⟩
      rw [h2]
      set v := value_1 (q j) (𝓑.D^[r] (𝓑.dual l))
      have hT' := hT F K 𝓑 P₀ y g H (q j) hS (hq j) l r
      have hfac : (r.factorial : F) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have wed_100 : v = v / r.factorial * r.factorial := by field_simp
      have h3 : ht v ≤ G (g + r) * (1 + H) + r.factorial := by
        rw [wed_100]
        exact (height_mul_le _ _).trans (add_le_add hT' (ht_nat_cast_le_log _))
      have h_measurable_43 : (G (g + r) : ℝ) ≤ G (g + 2 * D) := by
        exact_mod_cast hG.1 (by omega)
      have hfm : (r.factorial : ℝ) ≤ (2 * D).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have : (G (g + r) : ℝ) * (1 + H) ≤ G (g + 2 * D) * (1 + H) :=
        mul_le_mul_of_nonneg_right h_measurable_43 (by linarith)
      simp only [c]; linarith
  have hd : ∀ j' k, ∀ a ∈ gen k, NormalizedValuedFrame z gen (k + 1) 2 (P.pd (.inl j') a) := by
    intro j' k a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · rw [P.partial_coordinate]
      split_ifs
      · rw [𝓑.derivation_eq, map_one]; exact normalized_frame_one le_rfl
      · exact normalized_frame_zero (by omega)
    · rw [P.partial_coordinate]
      split_ifs with hj
      · have : P.x (.inl j') (𝓑.D (𝓑.D^[r] (𝓑.dual l))) ∈ gen (k + 1) := by
          refine Or.inr ⟨j', l, r + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply']
        exact (NormalizedValuedFrame.gen this).mono le_rfl (by omega)
      · exact normalized_frame_zero (by omega)
  let M : Matrix 𝓑.sta_100 𝓑.sta_100 P.L := Matrix.of fun j b => exi_110 P (.inl j) b
  have h_le_2281 : ∀ j b, M j b = P.x (.inl j) 𝓑.t ^ (b.2 : ℕ) * P.x (.inl j) (𝓑.dual b.1) := by
    intro j b
    simp [M, exi_110, Med_100.s, map_mul, map_pow]
  have h_loc_5518 : ∀ j, NormalizedValuedFrame z gen 0 1 (P.x (.inl j) 𝓑.t) :=
    fun j => NormalizedValuedFrame.gen (Or.inl ⟨j, rfl⟩)
  have h_loc_16443 : ∀ j l, NormalizedValuedFrame z gen 0 1 (P.x (.inl j) (𝓑.dual l)) :=
    fun j l => NormalizedValuedFrame.gen (Or.inr ⟨j, l, 0, le_rfl, rfl⟩)
  have hb2 : ∀ b : 𝓑.sta_100, (b.2 : ℕ) ≤ g := fun b => by
    have := b.2.2
    have := hS.degree_le_card_standard_monomials b.1
    omega
  have adm_100 : ∀ j b, NormalizedValuedFrame z gen 0 (g + 3) (M j b) := by
    intro j b
    rw [h_le_2281]
    exact (NormalizedValuedFrame.mul (normalized_frame_pow (h_loc_5518 j) (hb2 b)) (h_loc_16443 j b.1)).mono le_rfl (by omega)
  have h_loc_6354 : NormalizedValuedFrame z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) M.det := normalized_valued_frame_det M adm_100 hcard
  have h_mem_252 : ∀ j b, M j b ∈ z.A := fun j b => (hmem j _ (h_loc_7349 j b)).1
  have h_ne_zero_704 : z.val M.det ≠ 0 := by
    rw [det_mem_and_map_1 z M h_mem_252]
    have : M.map z.val = Matrix.of fun j b => value_1 (q j) (𝓑.s b) := by
      ext j b
      exact (hmem j _ (h_loc_7349 j b)).2
    rw [this]
    exact hN.2.2
  have h_le_6499 : ∀ a j, NormalizedValuedFrame z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) (M.adjugate a j) := by
    intro a j
    rw [Matrix.adjugate_apply]
    refine normalized_valued_frame_det _ (fun i b => ?_) hcard
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact normalized_frame_one (by omega)
      · exact normalized_frame_zero (by omega)
    · exact adm_100 i b
  have h_loc_23349 : ∀ a j, NormalizedValuedFrame z gen 0 (genus_factorial_bound g) (M⁻¹ a j) := by
    intro a j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (NormalizedValuedFrame.mul (NormalizedValuedFrame.inv h_loc_6354 h_ne_zero_704) (h_le_6499 a j)).mono le_rfl
      (le_of_eq (by unfold genus_factorial_bound; ring))
  have h_loc_456 : 1 ≤ genus_factorial_bound g := by unfold genus_factorial_bound; omega
  have h_mem_781 : ∀ a k n x, NormalizedValuedFrame z gen k n x →
      NormalizedValuedFrame z gen (k + 1) ((g + 1) * (genus_factorial_bound g + 2 * n ^ 3 + 1) + 1) (exists_integral_curve_on_compact P a x) := by
    intro a k n x hx
    have happ : exists_integral_curve_on_compact P a x = ∑ j, M⁻¹ a j * P.pd (.inl j) x := by
      simp [exists_integral_curve_on_compact, M]
    rw [happ]
    refine normalized_frame_sum _ _ (fun j _ => ?_) (by rw [Finset.card_univ]; omega)
    exact NormalizedValuedFrame.mul ((h_loc_23349 a j).mono (by omega) le_rfl) (NormalizedValuedFrame.derivation_complexity_bound (P.pd (.inl j)) (hd j) hx)
  have exists_square_parameter_configuration : ∀ k n s (p : MvPolynomial 𝓑.sta_100 P.L), point_polynomial_condition z gen k n s p →
      point_polynomial_condition z gen (k + 1) ((g + 1) * ((g + 1) * (genus_factorial_bound g + 2 * n ^ 3 + 1) + 1 + 1) + 1)
        ((g + 1) * s) (standard_monomial_polynomial P p) := by
    intro k n s p hp
    unfold standard_monomial_polynomial
    refine point_polynomial_condition_sum _ _ (fun a _ => ?_) (by rw [Finset.card_univ]; omega)
    exact (hp.point_condition_map_coefficients (exists_integral_curve_on_compact P a) (map_zero _) (fun x hx => h_mem_781 a k n x hx)).filtered_taylor_x_mul a
  let f := exists_local_derivation P e / exists_local_derivation P 0
  have hxv : ∀ j, z.val (P.x (.inl j) 𝓑.t) ≠ 0 := fun j => by
    rw [(hmem j _ (h_mem_1748 j)).2]
    have := hN.2.1 j 0 (Nat.zero_le _)
    simpa using this
  have hfB : NormalizedValuedFrame z gen 0 (genus_height_bound g) f := by
    have h1 : exists_local_derivation P e = ∏ j, ((e : P.L) + -P.x (.inl j) 𝓑.t) := by
      simp [exists_local_derivation, sub_eq_add_neg]
    have h2 : (exists_local_derivation P 0)⁻¹ = ∏ j, -(P.x (.inl j) 𝓑.t)⁻¹ := by
      rw [exists_local_derivation]
      simp only [Nat.cast_zero, zero_sub, ← Finset.prod_inv_distrib, inv_neg]
    have hA := normalized_frame_prod (N := g) Finset.univ _ (fun j _ =>
      (NormalizedValuedFrame.add (NormalizedValuedFrame.nat 0 e) (NormalizedValuedFrame.neg (h_loc_5518 j))).mono le_rfl
        (show e + 1 + 1 + 1 ≤ g + 3 by omega)) (by rw [Finset.card_univ]; exact hcard)
    have hB := normalized_frame_prod (N := g) Finset.univ _ (fun j _ =>
      NormalizedValuedFrame.neg (NormalizedValuedFrame.inv (h_loc_5518 j) (hxv j))) (by rw [Finset.card_univ]; exact hcard)
    have := NormalizedValuedFrame.mul hA hB
    change NormalizedValuedFrame z gen 0 (genus_height_bound g) (exists_local_derivation P e / exists_local_derivation P 0)
    rw [div_eq_mul_inv, h1, h2]
    exact this.mono le_rfl (le_of_eq (by unfold genus_height_bound; ring))
  have hΛ : 0 < distinguished_coordinate_monomial g * genus_height_bound g := by unfold distinguished_coordinate_monomial genus_height_bound; positivity
  have h_le_4055 : distinguished_coordinate_monomial g ≤ distinguished_coordinate_monomial g * genus_height_bound g :=
    Nat.le_mul_of_pos_right _ (by unfold genus_height_bound; omega)
  have hTm : ∀ m, point_polynomial_condition z gen m ((distinguished_coordinate_monomial g * genus_height_bound g) ^ (4 ^ m)) ((g + 1) ^ m)
      ((standard_monomial_polynomial P)^[m] (MvPolynomial.C f)) := by
    intro m
    induction m with
    | zero =>
      change point_polynomial_condition z gen 0 ((distinguished_coordinate_monomial g * genus_height_bound g) ^ (4 ^ 0)) ((g + 1) ^ 0)
        (MvPolynomial.C f)
      rw [pow_zero, pow_one, pow_zero]
      exact (point_polynomial_condition_const hfB).mono le_rfl
        (Nat.le_mul_of_pos_left _ (by unfold distinguished_coordinate_monomial; positivity)) le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hX : distinguished_coordinate_monomial g ≤ (distinguished_coordinate_monomial g * genus_height_bound g) ^ (4 ^ m) :=
        h_le_4055.trans (Nat.le_self_pow (by positivity) _)
      have hX1 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero (4 ^ m) hΛ.ne')
      refine (exists_square_parameter_configuration _ _ _ _ ih).mono le_rfl ((witt_level_representation_bound g _ hX hX1).trans
        (le_of_eq (by rw [← pow_mul, ← pow_succ]))) (le_of_eq (by ring))
  have h_loc_3338 : ∀ m : ℕ, z.val ((m.factorial : ℕ) : P.L) ≠ 0 := by
    intro m
    have h := hE.const (m.factorial : F)
    rw [map_natCast] at h
    rw [h.2]
    exact_mod_cast m.factorial_ne_zero
  have h_loc_576 : ∀ m ≤ 2 * D, point_polynomial_condition z gen (2 * D) (genus_degree_factorial_bound g D) ((g + 1) ^ (2 * D))
      (transform_polynomial_atlas P f m) := by
    intro m hm
    unfold transform_polynomial_atlas
    have := point_polynomial_condition.smul (NormalizedValuedFrame.inv (NormalizedValuedFrame.nat m m.factorial) (h_loc_3338 m)) (hTm m)
    refine this.mono hm ?_ (Nat.pow_le_pow_right (by omega) hm)
    unfold genus_degree_factorial_bound
    have h1 : m.factorial ≤ (2 * D).factorial := Nat.factorial_le hm
    have h2 : (distinguished_coordinate_monomial g * genus_height_bound g) ^ (4 ^ m) ≤
        (distinguished_coordinate_monomial g * genus_height_bound g) ^ (4 ^ (2 * D)) :=
      Nat.pow_le_pow_right hΛ (Nat.pow_le_pow_right (by omega) hm)
    omega
  have h_le_2196 : point_polynomial_condition z gen (2 * D) (factorial_genus_degree_bound g D)
      (D.factorial * ((g + 1) ^ (2 * D) + 1) ^ D) (standard_monomial_polynomial_1 P e D) := by
    unfold standard_monomial_polynomial_1 sequence_truncation_value
    refine point_polynomial_det _ (fun i j => h_loc_576 _ ?_) (by unfold genus_degree_factorial_bound; omega) (by simp)
    have := i.isLt
    have := j.isLt
    omega
  rw [coeff_projective_functional_1]
  have hc0 := (h_le_2196.2 β).height_1 h_loc_23224 hE.inv hc le_rfl
  refine hc0.2.trans ?_
  have hcast : ((factorial_genus_degree_bound g D : ℕ) : ℝ) * (G (g + 2 * D) + (2 * D).factorial + 1) ≤
      G' (g + D) := by
    exact_mod_cast (factorial_growth_le_iterate hG g D).trans (hL.2 _)
  have eq_zero_of_rat_mul_integral : (0 : ℝ) ≤ (2 * D).factorial := Nat.cast_nonneg _
  calc (factorial_genus_degree_bound g D : ℝ) * c
      ≤ (factorial_genus_degree_bound g D : ℝ) * ((G (g + 2 * D) + (2 * D).factorial + 1) * (1 + H)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        simp only [c]
        nlinarith
    _ ≤ G' (g + D) * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcast (by linarith)

end Corollaries_1.Curves_1
