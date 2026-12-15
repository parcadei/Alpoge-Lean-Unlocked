module
public import P.AbsoluteValueExtensionLaws_M72557

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.local_valuation_condition_7
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety

theorem exceptional_mono_1 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F} (ht : Exceptional_1 e t) :
    Exceptional_1 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, wed_100⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, wed_100⟩

theorem alg_111 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : Alg_102 g y x) : Alg_102 g' y x :=
  exceptional_mono_1 h hx

theorem point_complexity_bound_antitone {e e' : ℕ} (h : e ≤ e') {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : FieldValuedPoint K F}
    (hz : point_complexity_bound e' y z) : point_complexity_bound e y z :=
  fun f hf => hz f (alg_111 h hf)

theorem polynomial_size_bounds_mono_2 {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ} {𝒜 : V.PolynomialReconstructionConditions q s} {g g' : ℕ}
    (h : g ≤ g') (h𝒜 : 𝒜.Pol_100 g) : 𝒜.Pol_100 g' :=
  ⟨h𝒜.1.trans h, fun i j => alg_111 h (h𝒜.2 i j)⟩

theorem derivation_coordinate_change {K ι : Type} [Field K] [CharZero K] {n : ℕ} {g g' : ℕ} (h : g ≤ g') {τ : Fin n → K}
    {aev_100 : Fin n → Derivation ℚ K K} {t : ι → K} {b : K} (hb : rational_derivation_coordinate_condition_1 g τ aev_100 t b) : rational_derivation_coordinate_condition_1 g' τ aev_100 t b := by
  intro O hO
  obtain ⟨u, hu, wed_100⟩ := hb O hO
  exact ⟨u, fun i => alg_111 h (hu i), wed_100⟩

theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 1 ≤ G b :=
  ((by omega : b + 1 ≤ b + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem transfer_of_surjective_reindexing {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem residue_congr_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [transfer_of_surjective_reindexing z ha, transfer_of_surjective_reindexing z hb, transfer_of_surjective_reindexing z (mul_mem ha hb), ← map_mul]
  rfl

theorem specialization_bound_of_alg_size {G : ℕ → ℕ} (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) {n : ℕ} {K F : Type} [Field K] [CharZero K]
    [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {z : FieldValuedPoint K F} {g : ℕ} (hz : point_complexity_bound (G g) y z)
    {c : K} (hc : Alg_102 g y c) (h0 : c ≠ 0) :
    c ∈ z.A ∧ c⁻¹ ∈ z.A ∧ z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 := by
  have hci : Alg_102 (G g) y c⁻¹ :=
    ((hS.1 ⟨K, Fin n, y, hy⟩ g c c hc hc).2.2.2.1 :)
  have commute_adjoin_of_commute_pow : c ∈ z.A := hz c (alg_111 ((Nat.le_succ g).trans (prime_power_window_bounds_1 hG g)) hc)
  have h_mem_613 : c⁻¹ ∈ z.A := hz _ hci
  have h1 : z.val c * z.val c⁻¹ = 1 := by
    rw [← residue_congr_mul z commute_adjoin_of_commute_pow h_mem_613, mul_inv_cancel₀ h0]
    rw [transfer_of_surjective_reindexing z (one_mem _)]
    exact map_one z.φ
  exact ⟨commute_adjoin_of_commute_pow, h_mem_613, (inv_eq_of_mul_eq_one_right h1).symm, left_ne_zero_of_mul_eq_one h1⟩

theorem alg_of_size_combination_bound {G : ℕ → ℕ} (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {κ φ h : K} (hκ : Alg_102 g y κ)
    (hφ : Alg_102 g y φ) (hh : Alg_102 g y h) :
    Alg_102 (G (G g)) y (κ / φ) ∧ Alg_102 (G (G (G g))) y (κ / φ * h) := by
  let E : FinitelyIndexedField := ⟨K, Fin n, y, hy⟩
  have hg : g ≤ G g := (Nat.le_succ g).trans (prime_power_window_bounds_1 hG g)
  have h_le_422 : G g ≤ G (G g) := (Nat.le_succ _).trans (prime_power_window_bounds_1 hG _)
  have h_loc_2392 : Alg_102 (G g) y φ⁻¹ := ((hS.1 E g φ φ hφ hφ).2.2.2.1 :)
  have height_ratio_le : Alg_102 (G (G g)) y (κ / φ) := by
    rw [div_eq_mul_inv]
    exact ((hS.1 E (G g) κ φ⁻¹ (alg_111 hg hκ) h_loc_2392).2.1 :)
  exact ⟨height_ratio_le, ((hS.1 E (G (G g)) (κ / φ) h height_ratio_le (alg_111 (hg.trans h_le_422) hh)).2.1 :)⟩

end w_arith.MonotoneChainCompleteness.local_valuation_condition_7
