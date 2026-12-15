module
public import P.ValuationTransferProduct_M71635
public import P.ModularMatrixDetComparison_M13325
public import P.ModularInversionTwice_M03099

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {h_mem_248 h_loc_8077 : ℕ → ℝ} {q : ℚ}

private structure DeterminantPairingSymmetry (κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop where
  det : ∀ X, (κ X).det = X.det
  pair : ∀ X Y, zmod_two_by_two_matrix_pairing (κ X) (κ Y) = zmod_two_by_two_matrix_pairing X Y
  smul : ∀ (k : ZMod p) X, κ (k • X) = k • κ X

private theorem DeterminantPairingSymmetry.trans {σ κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : DeterminantPairingSymmetry σ) (hκ : DeterminantPairingSymmetry κ) : DeterminantPairingSymmetry (σ.trans κ) :=
  ⟨fun X => by simp [hκ.det, hσ.det], fun X Y => by simp [hκ.pair, hσ.pair],
    fun k X => by simp [hκ.smul, hσ.smul]⟩

private theorem DeterminantPairingSymmetry.symm {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : DeterminantPairingSymmetry σ) : DeterminantPairingSymmetry σ.symm :=
  ⟨fun X => by rw [← hσ.det, Equiv.apply_symm_apply],
    fun X Y => by rw [← hσ.pair, Equiv.apply_symm_apply, Equiv.apply_symm_apply],
    fun k X => σ.injective (by rw [hσ.smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])⟩

private theorem DeterminantPairingSymmetry.pairing_symmetry_eq_zero_iff {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : DeterminantPairingSymmetry κ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : κ X = 0 ↔ X = 0 := by
  have h0 : κ 0 = 0 := by simpa using hκ.smul 0 0
  exact ⟨fun h => κ.injective (h.trans h0.symm), fun h => h ▸ h0⟩

private theorem DeterminantPairingSymmetry.residue_matrix_pair_weight_invariant {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : DeterminantPairingSymmetry κ) (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    residue_matrix_pair_weight h_mem_248 h_loc_8077 (κ ψ) (κ X) m = residue_matrix_pair_weight h_mem_248 h_loc_8077 ψ X m := by
  simp only [residue_matrix_pair_weight, hκ.pair, ← hκ.smul, κ.injective.eq_iff]

private theorem DeterminantPairingSymmetry.character_sum_pairing_symmetry {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : DeterminantPairingSymmetry κ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (zmod_two_by_two_matrix_pairing (κ X) Y) * f Y =
      ∑ Y, ZMod.stdAddChar (zmod_two_by_two_matrix_pairing X Y) * f (κ Y) := by
  rw [← Equiv.sum_comp κ]
  simp only [hκ.pair]

private theorem exists_det_pairing_symmetry {a b : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hab : a.det * b.det = 1) :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), DeterminantPairingSymmetry σ ∧ ∀ X, σ X = a * X * b := by
  have ha : IsUnit a.det := IsUnit.of_mul_eq_one _ hab
  have hb : IsUnit b.det := IsUnit.of_mul_eq_one_right _ hab
  refine ⟨⟨fun X => a * X * b, fun X => a⁻¹ * X * b⁻¹, fun X => ?_, fun X => ?_⟩,
    ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp only [mul_assoc, mul_nonsing_inv _ hb, mul_one, nonsing_inv_mul_cancel_left _ _ ha]
  · simp only [mul_assoc, nonsing_inv_mul _ hb, mul_one, mul_nonsing_inv_cancel_left _ _ ha]
  · change (a * X * b).det = X.det
    rw [det_mul, det_mul]
    linear_combination X.det * hab
  · change zmod_two_by_two_matrix_pairing (a * X * b) (a * Y * b) = zmod_two_by_two_matrix_pairing X Y
    rw [← one_mul (zmod_two_by_two_matrix_pairing X Y), ← hab]
    simp only [zmod_two_by_two_matrix_pairing, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp

private theorem exists_adjugate_symmetry :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), DeterminantPairingSymmetry σ ∧ ∀ X, σ X = X.adjugate := by
  have hinv : Function.Involutive fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  refine ⟨hinv.toPerm _, ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp [det_adjugate]
  · change zmod_two_by_two_matrix_pairing X.adjugate Y.adjugate = zmod_two_by_two_matrix_pairing X Y
    simp only [zmod_two_by_two_matrix_pairing, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp [adjugate_smul]

open Classical in
private noncomputable def matrix_permutation_family (h_loc_16503 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset (Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) :=
  Finset.univ.filter fun κ => DeterminantPairingSymmetry κ ∧ κ ψ = h_loc_16503

private theorem pairing_family_iff_symmetry {h_loc_16503 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} :
    κ ∈ matrix_permutation_family h_loc_16503 ψ ↔ DeterminantPairingSymmetry κ ∧ κ ψ = h_loc_16503 := by
  simp [matrix_permutation_family]

private theorem sum_matrix_family_reindex {R : Type*} [AddCommMonoid R]
    {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} (hσ : DeterminantPairingSymmetry σ)
    (h_loc_16503 ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → R) :
    ∑ κ ∈ matrix_permutation_family h_loc_16503 (σ ψ), f (κ (σ X)) = ∑ κ ∈ matrix_permutation_family h_loc_16503 ψ, f (κ X) := by
  refine Finset.sum_nbij' (fun κ => σ.trans κ) (fun κ => σ.symm.trans κ) (fun κ hκ => ?_)
    (fun κ hκ => ?_) (fun κ _ => ?_) (fun κ _ => ?_) (fun κ _ => rfl)
  · rw [pairing_family_iff_symmetry] at hκ ⊢
    exact ⟨hσ.trans hκ.1, hκ.2⟩
  · rw [pairing_family_iff_symmetry] at hκ ⊢
    exact ⟨hσ.symm.trans hκ.1, by simpa using hκ.2⟩
  · ext1 X
    simp
  · ext1 X
    simp

private theorem card_matrix_family_eq {h_loc_16503 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (h₀ : h_loc_16503.det ≠ 0)
    (h : ψ.det = h_loc_16503.det) : (matrix_permutation_family h_loc_16503 ψ).card = (matrix_permutation_family h_loc_16503 h_loc_16503).card := by
  have hu : IsUnit h_loc_16503.det := isUnit_iff_ne_zero.2 h₀
  obtain ⟨σ, hσ, h_loc_23703⟩ := exists_det_pairing_symmetry (a := ψ * h_loc_16503⁻¹) (b := 1) (by
    rw [det_one, mul_one, det_mul, h, ← det_mul, mul_nonsing_inv _ hu, det_one])
  have e : σ h_loc_16503 = ψ := by rw [h_loc_23703, mul_one, nonsing_inv_mul_cancel_right _ _ hu]
  have := sum_matrix_family_reindex hσ h_loc_16503 h_loc_16503 0 fun _ => (1 : ℕ)
  rw [e] at this
  simpa using this

private theorem card_matrix_permutations_pos (h_loc_16503 : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    0 < (matrix_permutation_family h_loc_16503 h_loc_16503).card :=
  Finset.card_pos.2 ⟨Equiv.refl _, pairing_family_iff_symmetry.2
    ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩

private theorem has_sum_shift_exponent_iff {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

private theorem has_matrix_fourier_expansion.matrix_fourier_expansion_of_vanishing {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A M : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : has_matrix_fourier_expansion F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : has_matrix_fourier_expansion F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, hei_109, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (has_sum_shift_exponent_iff (a := fun m => c m X) hq M hei_109).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (has_sum_shift_exponent_iff (a := fun m => c m X) hq A fun m => hM m X).1 h1

open Classical in
private theorem residue_indicator_apply (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ) :
    modular_matrix_relation ψ i (m, X) = if residue_index_3 i = m ∧ matrix_residue_condition ψ i X then 1 else 0 := by
  simp only [modular_matrix_relation, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : residue_index_3 i = m <;> simp [h]

private theorem matrix_zero_indicator_sum (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    residue_matrix_coefficients q ψ (m, X) = if m = 0 then
      (if X.det = 0 ∧ zmod_two_by_two_matrix_pairing X ψ = 0 then 1 else 0) + (if X = 0 then q else 0) else 0 := by
  simp only [residue_matrix_coefficients, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Prod.mk.injEq, Finsupp.smul_apply, smul_eq_mul]
  rcases eq_or_ne m 0 with rfl | h
  · simp [eq_comm (a := (0 : Matrix (Fin 2) (Fin 2) (ZMod p)))]
  · simp [h, h.symm]

open Classical in
private theorem residue_weight_eq_sum (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w : ℕ → ℚ) (m : ℕ) :
    matrix_weight_vector q ψ n w (m, X) = residue_matrix_coefficients q ψ (m, X) +
      ∑ i ∈ Finset.range n, if residue_index_3 i = m ∧ matrix_residue_condition ψ i X then w i else 0 := by
  simp [matrix_weight_vector, residue_indicator_apply]

open Classical in
private theorem residue_weight_sum_formula (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (hm : 0 < m)
    (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    residue_matrix_pair_weight h_mem_248 h_loc_8077 ψ X m = ∑ i ∈ Finset.range (3 * M),
      if residue_index_3 i = m ∧ matrix_residue_condition ψ i X then combined_sequence_term h_mem_248 h_loc_8077 i else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← Finset.sum_subset (s₁ := {3 * k, 3 * k + 1, 3 * k + 2})]
  · have e0 : residue_index_3 (3 * k) = k + 1 := by unfold residue_index_3; omega
    have e1 : residue_index_3 (3 * k + 1) = k + 1 := by unfold residue_index_3; omega
    have e2 : residue_index_3 (3 * k + 2) = k + 1 := by unfold residue_index_3; omega
    have m0 : 3 * k % 3 = 0 := by omega
    have m1 : (3 * k + 1) % 3 = 1 := by omega
    have dot_product_singleton_words : (3 * k + 2) % 3 = 2 := by omega
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [matrix_residue_condition, combined_sequence_term, residue_matrix_pair_weight, e0, e1, e2, m0, m1, dot_product_singleton_words, hX]
    by_cases h0 : X = 0
    · subst h0
      have : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • ψ := ⟨0, by simp⟩
      simp [this, zmod_two_by_two_matrix_pairing]
    · simp [h0]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [ite_eq_right]
    unfold residue_index_3
    omega

private theorem half_residue_weight_le {ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)} {M m : ℕ} {w : ℕ → ℚ}
    (hw : ∀ i < 3 * M, 9999 / 10000 * combined_sequence_term h_mem_248 h_loc_8077 i ≤ (w i : ℝ) ∧
      (w i : ℝ) ≤ 10001 / 10000 * combined_sequence_term h_mem_248 h_loc_8077 i)
    (hm : 0 < m) (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    9999 / 10000 * residue_matrix_pair_weight h_mem_248 h_loc_8077 ψ X m ≤ (matrix_weight_vector q ψ (3 * M) w (m, X) : ℝ) ∧
      (matrix_weight_vector q ψ (3 * M) w (m, X) : ℝ) ≤ 10001 / 10000 * residue_matrix_pair_weight h_mem_248 h_loc_8077 ψ X m := by
  rw [residue_weight_sum_formula ψ X hm hM hX, residue_weight_eq_sum, matrix_zero_indicator_sum, ite_eq_right hm.ne', zero_add,
    Finset.mul_sum, Finset.mul_sum]
  push_cast
  constructor <;> refine Finset.sum_le_sum fun i hi => ?_ <;> split_ifs
  · exact (hw i (Finset.mem_range.1 hi)).1
  · simp
  · exact (hw i (Finset.mem_range.1 hi)).2
  · simp

private theorem weight_vector_eq_zero_of_lt (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (w : ℕ → ℚ)
    (hM : M < m) : matrix_weight_vector q ψ (3 * M) w (m, X) = 0 := by
  rw [residue_weight_eq_sum, matrix_zero_indicator_sum, ite_eq_right (by omega), zero_add]
  refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
  have := Finset.mem_range.1 hi
  unfold residue_index_3
  omega

private theorem weight_vector_zero (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (n : ℕ) (w : ℕ → ℚ) (hX : X.det = 0) :
    matrix_weight_vector q ψ n w (0, X) = (if zmod_two_by_two_matrix_pairing X ψ = 0 then 1 else 0) + (if X = 0 then q else 0) := by
  simp [residue_weight_eq_sum, matrix_zero_indicator_sum, hX, residue_index_3]

theorem modular_weight_estimate_1 {t : ZMod p} (ht : t ≠ 0)
    (hp : 37 ≤ p) {M₀ : ℕ} (hM : p ^ 2 ≤ M₀) {w' : ℕ → ℚ}
    (hw' : ∀ i < 3 * M₀, 9999 / 10000 * combined_sequence_term h_mem_248 h_loc_8077 i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * combined_sequence_term h_mem_248 h_loc_8077 i)
    (hO : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ h_mem_248 n ∧ h_mem_248 n ≤ 39 * exp (-(n : ℝ) / √p))
    (hL : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ h_loc_8077 n ∧ h_loc_8077 n ≤ 39 * exp (-(n : ℝ) / (p * √p)))
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : modular_family_condition_3 F)
    (hP : modular_relation F (matrix_weight_vector q (valuation_transfer_product t) (3 * M₀) w')) :
    ∃ N₀ c F', modular_expansion_condition_1 t N₀ M₀ c F' ∧ matrix_weight_condition h_mem_248 h_loc_8077 t N₀ M₀ c := by
  obtain ⟨⟨-, hS⟩, A, d₀, c, hd₀, hc, hq₀⟩ := hF
  obtain ⟨d, h_loc_15004, hq⟩ : ∃ d : ℕ, 10 ^ 7 ≤ d ∧ ∀ m X, ∃ z : ℤ, c m X = z / d := by
    refine ⟨10 ^ 7 * d₀, Nat.le_mul_of_pos_right _ hd₀, fun m X => ?_⟩
    obtain ⟨z, hz⟩ := hq₀ m X
    refine ⟨10 ^ 7 * z, ?_⟩
    rw [hz, Int.cast_mul, Nat.cast_mul, Int.cast_pow, Nat.cast_pow, Int.cast_ofNat, Nat.cast_ofNat,
      mul_div_mul_left _ _ (by norm_num)]
  have hd : 0 < d := by omega
  obtain ⟨A', c', hc', h_loc_21733⟩ := hP
  obtain rfl := hc.lift_differential_sum_eq hc'
  choose z hz using hq
  have h_loc_9808 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have bounded_integral_weighted_coeff : ∀ m X, (z m X : ℂ) = d * c m X := fun m X => by rw [hz]; field_simp
  have h_loc_3506 : ∀ (m : ℕ) X, (z (-(m : ℤ)) X : ℚ) = d * matrix_weight_vector q (valuation_transfer_product t) (3 * M₀) w' (m, X) :=
    fun m X => by
      have := bounded_integral_weighted_coeff (-(m : ℤ)) X
      rw [h_loc_21733] at this
      exact_mod_cast this
  have h_loc_8439 : ∀ m X, c m X = 0 → z m X = 0 := fun m X h => by
    have := bounded_integral_weighted_coeff m X
    rw [h, mul_zero] at this
    exact_mod_cast this
  have hcM : has_matrix_fourier_expansion F M₀ c := hc.matrix_fourier_expansion_of_vanishing fun m X hm => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [h_loc_21733, weight_vector_eq_zero_of_lt _ _ _ (by omega), Rat.cast_zero]
  have dif_105 : (valuation_transfer_product t).det = t := by simp [valuation_transfer_product, det_fin_two]
  have hinv : ∀ {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}, DeterminantPairingSymmetry σ → ∀ ψ m X,
      (2 * p : ℤ) * ∑ κ ∈ matrix_permutation_family (valuation_transfer_product t) (σ ψ), z m (κ (σ X)) =
        (2 * p : ℤ) * ∑ κ ∈ matrix_permutation_family (valuation_transfer_product t) ψ, z m (κ X) := fun hσ ψ m X => by
    rw [sum_matrix_family_reindex hσ]
  have h_loc_8553 : matrix_weight_condition h_mem_248 h_loc_8077 t (2 * p * d * (matrix_permutation_family (valuation_transfer_product t) (valuation_transfer_product t)).card) M₀
      fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ matrix_permutation_family (valuation_transfer_product t) ψ, z m (κ X) := by
    intro ψ hψ m X hm hmM hX
    rw [← card_matrix_family_eq (ψ := ψ) (by rwa [dif_105]) (by rw [dif_105, hψ])]
    have e : ∀ κ ∈ matrix_permutation_family (valuation_transfer_product t) ψ,
        d * (9999 / 10000 * residue_matrix_pair_weight h_mem_248 h_loc_8077 ψ X m) ≤ (z (-(m : ℤ)) (κ X) : ℝ) ∧
        (z (-(m : ℤ)) (κ X) : ℝ) ≤ d * (10001 / 10000 * residue_matrix_pair_weight h_mem_248 h_loc_8077 ψ X m) := fun κ hκ => by
      obtain ⟨hκ, h_arg_3152⟩ := pairing_family_iff_symmetry.1 hκ
      have h1 : (z (-(m : ℤ)) (κ X) : ℝ) = d * (matrix_weight_vector q (valuation_transfer_product t) (3 * M₀) w' (m, κ X) : ℝ) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (h_loc_3506 m (κ X))
      have h2 := half_residue_weight_le (q := q) (ψ := valuation_transfer_product t) (X := κ X) hw' hm hmM (by rwa [hκ.det])
      rw [← hκ.residue_matrix_pair_weight_invariant, h_arg_3152, h1]
      exact ⟨by gcongr; exact h2.1, by gcongr; exact h2.2⟩
    have l1 := Finset.card_nsmul_le_sum _ _ _ fun κ hκ => (e κ hκ).1
    have exists_square_decomposition_of_quartic := Finset.sum_le_card_nsmul _ _ _ fun κ hκ => (e κ hκ).2
    rw [nsmul_eq_mul] at l1 exists_square_decomposition_of_quartic
    have hp0 : (0 : ℝ) ≤ 2 * p := by positivity
    push_cast
    exact ⟨by linarith [mul_le_mul_of_nonneg_left l1 hp0],
      by linarith [mul_le_mul_of_nonneg_left exists_square_decomposition_of_quartic hp0]⟩
  refine ⟨2 * p * d * (matrix_permutation_family (valuation_transfer_product t) (valuation_transfer_product t)).card,
    fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ matrix_permutation_family (valuation_transfer_product t) ψ, z m (κ X),
    fun ψ X τ => 2 * p * d * ∑ κ ∈ matrix_permutation_family (valuation_transfer_product t) ψ, F (κ X) τ,
    ⟨h_loc_15004.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (card_matrix_permutations_pos _))), hM, fun ψ hψ => ?_⟩, h_loc_8553⟩
  rw [← card_matrix_family_eq (ψ := ψ) (by rwa [dif_105]) (by rw [dif_105, hψ])]
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX h_loc_24386 => ?_, fun m X hm hmM hX => ?_,
    fun g h m X => ?_, fun m X => ?_, fun u m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := matrix_permutation_family (valuation_transfer_product t) ψ) fun κ _ => (hcM (κ X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := matrix_permutation_family (valuation_transfer_product t) ψ) fun κ _ => (hcM (κ X)).1.2 τ).mul_left
      (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [bounded_integral_weighted_coeff, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ ∈ matrix_permutation_family (valuation_transfer_product t) ψ, F (κ X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (zmod_two_by_two_matrix_pairing X Y) * F (κ Y) τ) := fun κ hκ => by
      rw [hS, matrix_transform, (pairing_family_iff_symmetry.1 hκ).1.character_sum_pairing_symmetry, Finset.mul_sum]
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ _ => h_loc_8439 _ _ ((hcM (κ X)).2.1 m hm), mul_zero]
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ hκ => h_loc_8439 _ _
      ((hcM (κ X)).2.2 m (by rwa [(pairing_family_iff_symmetry.1 hκ).1.det])), mul_zero]
  · have e : ∀ κ ∈ matrix_permutation_family (valuation_transfer_product t) ψ, z 0 (κ X) =
        d * (if zmod_two_by_two_matrix_pairing X ψ = 0 then 1 else 0) := fun κ hκ => by
      obtain ⟨hκ, h_arg_3152⟩ := pairing_family_iff_symmetry.1 hκ
      have := h_loc_3506 0 (κ X)
      rw [weight_vector_zero _ _ _ (by rwa [hκ.det]), ← h_arg_3152, hκ.pair] at this
      simp only [hκ.pairing_symmetry_eq_zero_iff, h_loc_24386, ↓reduceIte, add_zero] at this
      apply Int.cast_injective (α := ℚ)
      simpa using this
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · have h := h_loc_8553 ψ hψ m X hm hmM hX
    rw [← card_matrix_family_eq (ψ := ψ) (by rwa [dif_105]) (by rw [dif_105, hψ])] at h
    have h1 : matrix_residue_weight ψ X m / 1000 ≤ residue_matrix_pair_weight h_mem_248 h_loc_8077 ψ X m ∧ 0 ≤ matrix_residue_weight ψ X m ∧
        residue_matrix_pair_weight h_mem_248 h_loc_8077 ψ X m ≤ 39 * matrix_residue_weight_2 ψ X m ∧ 0 ≤ matrix_residue_weight_2 ψ X m := by
      unfold matrix_residue_weight residue_matrix_pair_weight matrix_residue_weight_2
      refine ⟨?_, by positivity, ?_, by positivity⟩ <;> split_ifs <;>
        linarith [(hO m hm).1, (hO m hm).2, (hL m hm).1, (hL m hm).2]
    generalize (2 * p * d * (matrix_permutation_family (valuation_transfer_product t) ψ).card : ℕ) = N at h ⊢
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    exact ⟨by linarith [h.1, mul_le_mul_of_nonneg_left h1.1 hN, mul_nonneg hN h1.2.1],
      by linarith [h.2, mul_le_mul_of_nonneg_left h1.2.2.1 hN, mul_nonneg hN h1.2.2.2]⟩
  · obtain ⟨σ, hσ, e⟩ := exists_det_pairing_symmetry (a := g.1) (b := h.1) (by simp)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := exists_adjugate_symmetry (p := p)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := exists_det_pairing_symmetry (a := (u : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (b := (u⁻¹ : GL (Fin 2) (ZMod p))) (by rw [← det_mul, Units.mul_inv, det_one])
    simpa only [e] using hinv hσ ψ m X

end Corollaries_1
