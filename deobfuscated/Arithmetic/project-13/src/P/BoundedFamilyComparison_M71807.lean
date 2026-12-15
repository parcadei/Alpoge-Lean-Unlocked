import P.DistLeOfApproxMinimizers_M41287

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace local_index_bound_transfer

section Witt
variable {p : ℕ} [Fact p.Prime]

theorem coeff_zero_eq_of_pow_dvd_sub {x y : witt_vector_ring p} {n : ℕ} (hn : 0 < n) (h : (p : witt_vector_ring p) ^ n ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg WittVector.constantCoeff hz
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn.ne', zero_mul,
      sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at e
  exact e

theorem lifted_field_basis_of_congruent {A σ : Type} {w w' : Matrix σ A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) {n : ℕ}
    (hn : 0 < n)
    (h : ∀ α l, (p : witt_vector_ring p) ^ n ∣ w α l - w' α l) : IntegralDifferentialBasis w' := by
  have e : (fun α l => (w α l).coeff 0) = fun α l => (w' α l).coeff 0 := by
    funext α l
    exact coeff_zero_eq_of_pow_dvd_sub hn (h α l)
  unfold IntegralDifferentialBasis
  rw [← e]
  exact hw

theorem lifted_field_basis_row {A : Type} {r : A → witt_vector_ring p} (a : A) (ha : r a = 1) :
    IntegralDifferentialBasis (witt_row_matrix r) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h a
  simp [witt_row_matrix, ha] at this

theorem exists_witt_approximation (h_loc_10909 : exists_teichmuller_expansion_mod_pow) {A : Type} [Fintype A] [DecidableEq A] (n : ℕ)
    (r : A → witt_vector_ring p) :
    ∃ (L : ℕ) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → padic_matrix_set_transform p),
      (∀ a, (p : witt_vector_ring p) ^ n ∣ r a - indexed_witt_coefficients k c t a) ∧ ∀ f : A → ℝ, ∑ q, f (k q) = n * ∑ a,
          f a := by
  choose T hT using fun a => h_loc_10909 p n (r a)
  let e := Fintype.equivFin (A × Fin n)
  refine ⟨Fintype.card (A × Fin n), fun q => (e.symm q).1, fun q => (e.symm q).2,
    fun q => T (e.symm q).1 (e.symm q).2, fun a => ?_, fun f => ?_⟩
  · have hs : indexed_witt_coefficients (fun q => (e.symm q).1) (fun q => ((e.symm q).2 : ℕ))
        (fun q => T (e.symm q).1 (e.symm q).2) a =
        ∑ c ∈ Finset.range n, (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (T a c) := by
      simp only [indexed_witt_coefficients, Finset.sum_apply]
      rw [Equiv.sum_comp e.symm (fun q : A × Fin n =>
        (Pi.single q.1 ((p : witt_vector_ring p) ^ (q.2 : ℕ) * WittVector.teichmuller p (T q.1 q.2)) : A →
            witt_vector_ring p) a),
        Fintype.sum_prod_type, Finset.sum_eq_single a, ← Fin.sum_univ_eq_sum_range]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hs]
    exact hT a
  · rw [Equiv.sum_comp e.symm (fun q : A × Fin n => f q.1), Fintype.sum_prod_type]
    simp [Finset.mul_sum]

end Witt

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem bounded_family_comparison {σ : Type} (s : Finset σ) (u v : σ → X) :
    dist (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum s u) (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList s fun i => dist (u i) (v i)]
  generalize s.toList = m
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem midpoint_preserving_map_estimate {N : ℕ} (x y : Fin (N + 1) → X) {D : ℝ} (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • x i)
      (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • y i) ≤ D := by
  refine (bounded_family_comparison _ _ _).trans ?_
  simp only [MetricCone.dist_smul_smul]
  calc ∑ i, (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * dist (x i) (y i)
      ≤ ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * D :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        field_simp

end Cone

theorem le_of_vanishing_errors {d D B : ℝ}
    (h : ∀ N : ℕ, ∃ a b : ℝ, d ≤ a + D + b ∧ a ^ 2 * ((N : ℝ) + 1) ≤ B ∧ b ^ 2 * ((N : ℝ) + 1) ≤
        B) : d ≤ D := by
  by_contra hlt
  rw [not_le] at hlt
  have he : 0 < d - D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / (d - D) ^ 2)
  obtain ⟨a, b, hd, ha, hb⟩ := h N
  have h0 : (d - D) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ he.le (by linarith) 2
  have h1 : (d - D) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hs : (0 : ℝ) < N + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hs.le
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

section Rule
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n}
  {ξ : local_measure_index W n}

theorem uniformization_sum_lift (hT : SumUniformizationConditions ζ ξ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (V : B → characteristic_locus → ZMod (p ^ n)) (h_loc_6571 : siegel_uniformization_1 fun ω α => Sum.elim Z V α ω)
    (g : B → witt_vector_ring p) (hg : IntegralDifferentialBasis (witt_row_matrix g)) (a : Unit × Fin n → ℝ≥0) :
    ξ (Sum.elim Z V) (witt_row_matrix (Sum.elim 0 g)) a = ξ V (witt_row_matrix g) a := by
  have hV : siegel_uniformization_1 fun ω b => V b ω := h_loc_6571.exists_integral_reindexing (i := Sum.inr) Sum.inr_injective
  let M : Matrix B (A ⊕ B) ℤ := Matrix.of fun b γ => if γ = Sum.inr b then 1 else 0
  have polynomial_eval_at_point : ∀ b ω, ∑ γ, (M b γ : ZMod (p ^ n)) * Sum.elim Z V γ ω = V b ω := by
    intro b ω
    simp [M]
  have weighted_idempotent_presentation : witt_row_matrix g * M.map (Int.cast : ℤ → witt_vector_ring p) = witt_row_matrix (Sum.elim 0 g) := by
    refine Matrix.ext fun u γ => ?_
    rcases γ with γ | γ <;> simp [M, witt_row_matrix, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have h := hT.pull (Sum.elim Z V) M (witt_row_matrix g) a h_loc_6571 (by simp only [polynomial_eval_at_point]; exact hV) hg
  simp only [polynomial_eval_at_point, weighted_idempotent_presentation] at h
  exact h.symm

omit [NeZero p] in
theorem witt_row_single {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : padic_matrix_set_transform p) :
    witt_row_matrix (Sum.elim (Pi.single k ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t))
        (Pi.single b 1)) =
      witt_coordinate_row_1 b k c t := by
  refine Matrix.ext fun u x => ?_
  rcases x with x | x <;> simp [witt_row_matrix, witt_coordinate_row_1, Pi.single_apply]

theorem uniformization_character_relation (hT : SumUniformizationConditions ζ ξ) {A : Type} [Fintype A] [DecidableEq A]
    (Z Z' : A → characteristic_locus → ZMod (p ^ n))
    {N L : ℕ} (V : Fin (N + 1) × Fin L → characteristic_locus → ZMod (p ^ n)) (h_loc_6571 : siegel_uniformization_1 fun ω α => Sum.elim Z V α ω)
    (h_arg_8021 : siegel_uniformization_1 fun ω α => Sum.elim Z' V α ω) (hL : 0 < L) (k : Fin L → A) (c : Fin L → ℕ)
    (t : Fin L → padic_matrix_set_transform p)
    (j : Fin n) (i : Fin (N + 1)) {D : Fin L → ℝ}
    (hD : ∀ q, dist (ξ (Sum.elim Z V) (witt_coordinate_row_1 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1))
      (ξ (Sum.elim Z' V) (witt_coordinate_row_1 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1)) ≤ D q) :
    dist (local_residue_sum ξ Z V k c t j i) (local_residue_sum ξ Z' V k c t j i) ≤ ∑ q, D q := by
  have hg := lifted_field_basis_row
    (r := fun q : Fin (N + 1) × Fin L => if q.1 = i then (1 : witt_vector_ring p) else 0) (i, ⟨0, hL⟩) (by simp)
  unfold local_residue_sum
  beta_reduce
  rw [uniformization_sum_lift hT Z V h_loc_6571 _ hg, uniformization_sum_lift hT Z' V h_arg_8021 _ hg]
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (bounded_family_comparison _ _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [witt_row_single]
  exact hD q

end Rule

end local_index_bound_transfer

theorem existence_condition_holds_2 : local_index_bound_transfer := by
  intro hlim h_loc_10909 h_loc_21451 h_loc_17243 p _ _ W n ζ ξ κ hn hp hex hT hfr κ₁ l hz A _ _ Z Z' v j int_109 hZ' wed_100
  beta_reduce at hfr hz ⊢
  obtain ⟨L, k, c, t, prime_condition_of_integral_matrix, hsum⟩ := local_index_bound_transfer.exists_witt_approximation h_loc_10909 n (v ())
  have hcong : ∀ α q, (p : witt_vector_ring p) ^ n ∣ v α q - witt_row_matrix (indexed_witt_coefficients k c t) α q := fun _ q => prime_condition_of_integral_matrix q
  have hv' : IntegralDifferentialBasis (witt_row_matrix (indexed_witt_coefficients k c t)) := local_index_bound_transfer.lifted_field_basis_of_congruent wed_100 hn hcong
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (funext fun q => by simp [witt_row_matrix, indexed_witt_coefficients]) (hv'.ne_zero ())
    · exact h
  rw [hT.congr Z v _ _ int_109 wed_100 hcong, hT.congr Z' v _ _ hZ' wed_100 hcong]
  have e : 4 * ((l : ℝ) * n) * ∑ α, √(PrimeLocalAnalysis.H fun ω => Z α ω - Z' α ω) =
      ∑ q, 4 * (l : ℝ) * √(PrimeLocalAnalysis.H fun ω => Z (k q) ω - Z' (k q) ω) := by
    rw [hsum fun α => 4 * (l : ℝ) * √(PrimeLocalAnalysis.H fun ω => Z α ω - Z' α ω), ← Finset.mul_sum]
    ring
  rw [e]
  refine local_index_bound_transfer.le_of_vanishing_errors (B := L * ((j : ℝ) + 1) * κ) fun N => ?_
  obtain ⟨V, h_loc_6571, h_arg_8021, h_loc_20120⟩ := hT.scaled_box_comparison (B := Fin (N + 1) × Fin L) Z Z' int_109 hZ'
  have h1 := h_loc_21451 p W n ζ ξ κ hfr Z N L V k c t j h_loc_6571 hv'
  have h2 := h_loc_21451 p W n ζ ξ κ hfr Z' N L V k c t j h_arg_8021 hv'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [le_div_iff₀ hN] at h1 h2
  have hmid := local_index_bound_transfer.midpoint_preserving_map_estimate (local_residue_sum ξ Z V k c t j)
      (local_residue_sum ξ Z' V k c t j) fun i =>
    local_index_bound_transfer.uniformization_character_relation hT Z Z' V h_loc_6571 h_arg_8021 hL k c t j i
      (D := fun q => 4 * (l : ℝ) * √(PrimeLocalAnalysis.H fun ω => Z (k q) ω - Z' (k q) ω)) fun q =>
        h_loc_17243 hlim p W n ζ ξ κ hn hp hex hT hfr κ₁ l hz Z Z' V h_loc_6571 h_arg_8021 h_loc_20120 (i, q) (k q)
            (c q) (t q) j
  refine ⟨_, _, ?_, h1, h2⟩
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl hmid)
      (le_of_eq (dist_comm _ _)))

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
